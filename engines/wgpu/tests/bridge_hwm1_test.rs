//! Integration & unit tests for canonical `hwm1_oracle` and the loopback-only 4K `wgpu` bridge.

use denserender_wgpu::bridge::{
    is_loopback_host_header, is_loopback_origin_header, parse_loopback_bind_addr,
    BridgeCapabilities, BridgeError, BridgeOpticalEngine, BridgeServer, RenderRequest,
    RenderResponse, ValidatedRenderRequest, BRIDGE_MAX_HEIGHT, BRIDGE_MAX_WIDTH,
    DENSERENDER_BRIDGE_SCHEMA,
};
use denserender_wgpu::hwm1_oracle::{
    compute_optics_pulse_hash128, dk_chain_advance, hex_decode, hex_encode,
    seal_daat20, seal_hwm1_oracle160, seal_optics_hwm1_frame, sha256, siphash24_128,
    verify_daat20, verify_hwm1_oracle160, verify_optics_hwm1_frame, OpticsHwm1SealInput,
    OpticsHwm1VerifyOptions, VerifyStatus, DAAT20_BYTES, DEFAULT_K0, DEFAULT_K1,
    DEFAULT_OPTICS_COMMIT_KEY, DEFAULT_OPTICS_HOP_KEY, HWM1_ORACLE160_BYTES,
};
use denserender_wgpu::r6_kernels;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::process::{Command, Stdio};
use std::time::Duration;

// Cross-runtime ground-truth hex vectors verified with 0-byte diff across:
// C11 (softspace_highwayman_tunnel.c), WASM (softspace_core.wasm),
// TypeScript (highwayman.ts & webgpuOpticsCavity.ts), and Python (hwm1_frame_codec.py).
const VEC_SIP0: &str = "a3817f04ba25a8e66df67214c7550293";
const VEC_SIP1: &str = "da87c1d86b99af44347659119b22fc45";
const VEC_SIP_STR: &str = "b0f550e620609b5f81df3662a5f02245";
const VEC_DAAT_V1: &str = "02da020178563412070000000900000033b421fa";
const VEC_DAAT_V2: &str = "02da5201090000000c00000042feca0074e1aa79";
const VEC_ORACLE_V1: &str = concat!(
    "48574d4f030000002a00000000000000",
    "89781a1f1b16a6afd9ff50613586d91ec288acc670ce0e8877cf85f955478aa5",
    "160bd09d45fecad3682a96840791807143e8b946b8808a659f6901a2a95d530f",
    "df136241c44b6c500ed9cd71cc4ada15f38454c99f0ec50a039e619a95927d5b",
    "21859ec87fc0aadcb4e8f7d70b6d046d1ede0cd49b555bdcd8b0a52af3b900d1",
    "c320359451113eca026a4f0cd6b81f55"
);
const VEC_ORACLE_V2: &str = concat!(
    "48574d4fb10000000004000000000000",
    "89781a1f1b16a6afd9ff50613586d91ec288acc670ce0e8877cf85f955478aa5",
    "160bd09d45fecad3682a96840791807143e8b946b8808a659f6901a2a95d530f",
    "df136241c44b6c500ed9cd71cc4ada15f38454c99f0ec50a039e619a95927d5b",
    "21859ec87fc0aadcb4e8f7d70b6d046d1ede0cd49b555bdcd8b0a52af3b900d1",
    "496a6ce8e1fdfc5a6c004e5e3d11ddbe"
);
const VEC_OPTICS_MERKLE: &str =
    "26c1ed0afbbacad50a4b11a845b0c1feaa79af716b468957dd24ddbbf695cd24";
const VEC_OPTICS_FRAME: &str = concat!(
    "48574d31b10001000700000000000100000f700811030000",
    "26c1ed0afbbacad50a4b11a845b0c1feaa79af716b468957dd24ddbbf695cd24",
    "071a2d405366798c9fb2c5d8ebfe1124ffff000000000000",
    "0c2f15d978e60cefa21bee2a830b4e5b1db17458829e9311284c47e9a6537afd",
    "1d7e586347e603e70f79e9ba75b87711",
    "bb9c685d6a9ae4a78db4ea787497f998",
    "a217efdcb5eb94ba298850f07f0c453d"
);

fn send_raw_http(addr: SocketAddr, request: &str) -> (u16, String, String) {
    let mut stream = TcpStream::connect_timeout(&addr, Duration::from_secs(3))
        .expect("connect to loopback bridge");
    stream
        .set_read_timeout(Some(Duration::from_secs(15)))
        .expect("set read timeout");
    stream
        .write_all(request.as_bytes())
        .expect("write http request");
    stream.flush().expect("flush http request");
    let mut raw = Vec::new();
    stream.read_to_end(&mut raw).expect("read http response");
    let text = String::from_utf8(raw).expect("utf8 http response");
    let (head, body) = text
        .split_once("\r\n\r\n")
        .expect("http header/body separator");
    let status_line = head.lines().next().expect("status line");
    let status_code: u16 = status_line
        .split_whitespace()
        .nth(1)
        .expect("status code token")
        .parse()
        .expect("parse status code");
    (status_code, head.to_string(), body.to_string())
}

#[test]
fn test_five_runtime_byte_exact_vectors_and_single_bit_altered_rejection() {
    let sip_key: [u8; 16] = core::array::from_fn(|i| i as u8);
    let k0: u64 = 0x0706_0504_0302_0100;
    let k1: u64 = 0x0f0e_0d0c_0b0a_0908;

    // 1. SipHash-2-4-128 exact cross-runtime parity
    assert_eq!(hex_encode(&siphash24_128(&sip_key, b"")), VEC_SIP0);
    assert_eq!(hex_encode(&siphash24_128(&sip_key, &[0u8])), VEC_SIP1);
    assert_eq!(
        hex_encode(&siphash24_128(
            &DEFAULT_OPTICS_HOP_KEY,
            b"denserender.hwm1.oracle.v1"
        )),
        VEC_SIP_STR
    );

    // 2. 20 B Da'at-20 exact cross-runtime parity + 160/160 single-bit altered refusal
    let daat1 = seal_daat20(2, 1, 0x1234_5678, 7, 9, k0, k1);
    assert_eq!(daat1.len(), DAAT20_BYTES);
    assert_eq!(hex_encode(&daat1), VEC_DAAT_V1);
    assert_eq!(verify_daat20(&daat1, k0, k1).status, VerifyStatus::Verified);

    let daat2 = seal_daat20(0x52, 1, 9, 12, 0x00ca_fe42, DEFAULT_K0, DEFAULT_K1);
    assert_eq!(hex_encode(&daat2), VEC_DAAT_V2);
    assert_eq!(
        verify_daat20(&daat2, DEFAULT_K0, DEFAULT_K1).status,
        VerifyStatus::Verified
    );

    let mut daat_caught = 0usize;
    for bit in 0..(DAAT20_BYTES * 8) {
        let mut alt = daat1;
        alt[bit >> 3] ^= 1u8 << (bit & 7);
        let res = verify_daat20(&alt, k0, k1);
        if !res.ok && res.status == VerifyStatus::Altered {
            daat_caught += 1;
        }
    }
    assert_eq!(daat_caught, 160, "Da'at-20 must reject 160/160 altered bits");

    // negative_control: truncated Da'at-20 is nonconforming_peer
    let trunc_daat = verify_daat20(&daat1[..19], k0, k1);
    assert!(!trunc_daat.ok);
    assert_eq!(trunc_daat.status, VerifyStatus::NonconformingPeer);

    // 3. 160 B Canonical Quartet SsHwm1Oracle160 exact 5-runtime parity + 1280/1280 altered refusal
    let mut plate = [0u8; 256];
    for (i, slot) in plate.iter_mut().enumerate() {
        *slot = ((i * 37 + 11) & 0xff) as u8;
    }
    let dk = sha256(b"dk_seed_v1");
    let prev = dk_chain_advance(&dk);
    let world = sha256(b"aquarius.highwayman.sl2.v1");

    let orc1 = seal_hwm1_oracle160(3, 42, &dk, &prev, &world, &plate, &sip_key);
    assert_eq!(orc1.len(), HWM1_ORACLE160_BYTES);
    assert_eq!(hex_encode(&orc1), VEC_ORACLE_V1);
    assert_eq!(
        verify_hwm1_oracle160(&orc1, &plate, &sip_key).status,
        VerifyStatus::Verified
    );

    let orc2 = seal_hwm1_oracle160(
        0x00b1,
        1024,
        &dk,
        &prev,
        &world,
        &plate,
        &DEFAULT_OPTICS_HOP_KEY,
    );
    assert_eq!(hex_encode(&orc2), VEC_ORACLE_V2);
    assert_eq!(
        verify_hwm1_oracle160(&orc2, &plate, &DEFAULT_OPTICS_HOP_KEY).status,
        VerifyStatus::Verified
    );

    // negative_control: altered payload rejected
    let mut alt_plate = plate;
    alt_plate[129] ^= 0x80;
    let bad_pay = verify_hwm1_oracle160(&orc1, &alt_plate, &sip_key);
    assert!(!bad_pay.ok);
    assert_eq!(bad_pay.status, VerifyStatus::Altered);

    // negative_control: 1280/1280 single-bit flips on HWM1-ORACLE rejected as altered
    let mut orc_caught = 0usize;
    for bit in 0..(HWM1_ORACLE160_BYTES * 8) {
        let mut alt = orc1;
        alt[bit >> 3] ^= 1u8 << (bit & 7);
        let res = verify_hwm1_oracle160(&alt, &plate, &sip_key);
        if !res.ok && res.status == VerifyStatus::Altered {
            orc_caught += 1;
        }
    }
    assert_eq!(
        orc_caught, 1280,
        "SsHwm1Oracle160 must reject 1280/1280 altered bits"
    );

    // 4. 160 B Optics Cavity HWM1-ORACLE exact parity with webgpuOpticsCavity.ts
    let shards: [u32; 16] = core::array::from_fn(|i| ((i as u32) + 1).wrapping_mul(0x1122_3344));
    let prev_pulse: [u8; 16] = core::array::from_fn(|i| ((i * 19 + 7) & 0xff) as u8);
    let commit = seal_optics_hwm1_frame(&OpticsHwm1SealInput {
        frame_tick: 7,
        width: 3840,
        height: 2160,
        mode: 1,
        stage: 1,
        scene_gen: 3,
        dirty_shard_mask: 0xffff,
        shard_digests: shards,
        prev_pulse_hash128: prev_pulse,
        delta_input_bytes: None,
        chain_id: 1,
        hop_key: DEFAULT_OPTICS_HOP_KEY,
        commit_key: DEFAULT_OPTICS_COMMIT_KEY,
    });
    assert_eq!(commit.merkle_root_hex, VEC_OPTICS_MERKLE);
    assert_eq!(hex_encode(&commit.frame_bytes), VEC_OPTICS_FRAME);

    let v_ok = verify_optics_hwm1_frame(
        &commit.frame_bytes,
        &OpticsHwm1VerifyOptions {
            expected_prev_pulse_hash128: Some(&prev_pulse),
            expected_merkle_root: Some(&commit.merkle_root),
            ..Default::default()
        },
    );
    assert!(v_ok.ok);
    assert_eq!(v_ok.status, VerifyStatus::Verified);

    // negative_control: 1280/1280 single-bit flips on optical HWM1-ORACLE rejected as altered
    let mut opt_caught = 0usize;
    for bit in 0..(HWM1_ORACLE160_BYTES * 8) {
        let mut alt = commit.frame_bytes;
        alt[bit >> 3] ^= 1u8 << (bit & 7);
        let res = verify_optics_hwm1_frame(&alt, &OpticsHwm1VerifyOptions::default());
        if !res.ok && res.status == VerifyStatus::Altered {
            opt_caught += 1;
        }
    }
    assert_eq!(
        opt_caught, 1280,
        "Optics HWM1-ORACLE must reject 1280/1280 altered bits"
    );

    // negative_control: state_mismatch when prev_pulse_hash128 diverges
    let mut wrong_prev = prev_pulse;
    wrong_prev[0] ^= 0x01;
    let v_chain = verify_optics_hwm1_frame(
        &commit.frame_bytes,
        &OpticsHwm1VerifyOptions {
            expected_prev_pulse_hash128: Some(&wrong_prev),
            ..Default::default()
        },
    );
    assert!(!v_chain.ok);
    assert_eq!(v_chain.status, VerifyStatus::StateMismatch);
}

#[test]
fn test_negative_control_non_loopback_bind_and_header_refusals() {
    // Non-loopback bind addresses must be refused fail-closed
    for bad_addr in [
        "0.0.0.0:0",
        "0.0.0.0:7440",
        "[::]:0",
        "192.168.1.5:7440",
        "10.0.0.1:7440",
        "127.0.0.2:0",
        "example.com:7440",
    ] {
        let res = parse_loopback_bind_addr(bad_addr);
        assert!(
            matches!(res, Err(BridgeError::NonLoopbackBind(_))),
            "expected NonLoopbackBind for {}",
            bad_addr
        );
        assert!(BridgeServer::bind(bad_addr).is_err());
    }

    // Valid loopback bind addresses pass
    assert!(parse_loopback_bind_addr("127.0.0.1:0").is_ok());
    assert!(parse_loopback_bind_addr("[::1]:0").is_ok());

    // Header validator unit checks
    assert!(is_loopback_host_header("127.0.0.1:7440"));
    assert!(is_loopback_host_header("localhost:4173"));
    assert!(is_loopback_host_header("[::1]:7440"));
    assert!(!is_loopback_host_header("127.0.0.1.evil.example"));
    assert!(!is_loopback_host_header("localhost.evil.example:7440"));
    assert!(!is_loopback_host_header("0.0.0.0:7440"));

    assert!(is_loopback_origin_header("http://127.0.0.1:4173"));
    assert!(is_loopback_origin_header("https://localhost:4173"));
    assert!(is_loopback_origin_header("http://[::1]:7440"));
    assert!(!is_loopback_origin_header("https://computer.aquariuslab.org"));
    assert!(!is_loopback_origin_header("https://127.0.0.1.evil.example"));
    assert!(!is_loopback_origin_header("http://user@127.0.0.1:4173"));
    assert!(!is_loopback_origin_header("null"));
}

#[test]
fn test_live_loopback_bridge_4k_capabilities_render_and_negative_controls() {
    let server = BridgeServer::bind("127.0.0.1:0").expect("bind ephemeral loopback port");
    let addr = server.local_addr();
    let expected_render_ep = format!("http://127.0.0.1:{}/v1/render", addr.port());
    let handle = server.spawn();

    // 1. GET /v1/capabilities with valid loopback Host + Origin
    let req_cap = format!(
        "GET /v1/capabilities HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nOrigin: http://127.0.0.1:4173\r\nAccept: application/json\r\n\r\n",
        addr.port()
    );
    let (status, head, body) = send_raw_http(addr, &req_cap);
    assert_eq!(status, 200);
    assert!(head.contains("Access-Control-Allow-Origin: http://127.0.0.1:4173"));
    let caps: BridgeCapabilities = serde_json::from_str(&body).expect("parse capabilities JSON");
    assert_eq!(caps.schema, DENSERENDER_BRIDGE_SCHEMA);
    assert_eq!(caps.engine, "denserender");
    assert!(matches!(
        caps.backend.as_str(),
        "wgpu" | "vulkan" | "metal" | "dx12"
    ));
    assert!(!caps.adapter_name.is_empty());
    assert_eq!(caps.max_width, BRIDGE_MAX_WIDTH);
    assert_eq!(caps.max_height, BRIDGE_MAX_HEIGHT);
    assert!(caps.supports4k);
    assert_eq!(caps.formats, vec!["rgba8".to_string(), "bgra8".to_string()]);
    assert!(caps.hwm1_oracle);
    assert_eq!(caps.render_endpoint, expected_render_ep);

    // 2. POST /v1/render at 4K (3840x2160) across chained ticks (Modes 1 & Mode 3) & verify 160 B HWM1-ORACLE
    let mut prev_pulse = [0u8; 16];
    let mut first_4k_sha = String::new();
    let mut second_4k_sha = String::new();
    for tick in 1u64..=3u64 {
        let mode_val: i64 = if tick == 3 { 3 } else { 1 };
        let mut uniforms = vec![0.0f64; 64];
        uniforms[0] = mode_val as f64;
        uniforms[1] = 3840.0;
        uniforms[2] = 2160.0;
        uniforms[3] = tick as f64 * 0.25;
        uniforms[4] = 0.22;
        uniforms[5] = 0.54;
        let payload = serde_json::json!({
            "schema": DENSERENDER_BRIDGE_SCHEMA,
            "width": 3840,
            "height": 2160,
            "mode": mode_val,
            "frameTick": tick,
            "sceneGen": 1,
            "format": if tick == 2 { "bgra8" } else { "rgba8" },
            "uniforms": uniforms,
        })
        .to_string();
        let req_render = format!(
            "POST /v1/render HTTP/1.1\r\nHost: localhost:{}\r\nOrigin: http://localhost:4173\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
            addr.port(),
            payload.len(),
            payload
        );
        let (st, _, resp_body) = send_raw_http(addr, &req_render);
        assert_eq!(st, 200, "4K render tick {} (mode {}) failed: {}", tick, mode_val, resp_body);
        let rr: RenderResponse = serde_json::from_str(&resp_body).expect("parse render response");
        assert!(rr.ok);
        assert_eq!(rr.status, "rendered");
        assert_eq!(rr.reason, "ok");
        assert_eq!(rr.width, 3840);
        assert_eq!(rr.height, 2160);
        assert_eq!(rr.frame_sha256.len(), 64);
        assert_eq!(rr.hwm1_frame_hex.len(), HWM1_ORACLE160_BYTES * 2);
        assert!(rr.render_ms >= 0.0);

        let frame_bytes = hex_decode(&rr.hwm1_frame_hex).expect("decode hwm1FrameHex");
        assert_eq!(frame_bytes.len(), HWM1_ORACLE160_BYTES);
        let v = verify_optics_hwm1_frame(
            &frame_bytes,
            &OpticsHwm1VerifyOptions {
                expected_prev_pulse_hash128: Some(&prev_pulse),
                ..Default::default()
            },
        );
        assert!(v.ok, "HWM1-ORACLE verify failed: {:?}", v);
        assert_eq!(v.status, VerifyStatus::Verified);
        assert_eq!(v.frame_tick, tick);

        // Verify 1280/1280 single-bit altered rejection on live rendered 4K frames (Mode 1 & Mode 3)
        if tick == 1 || tick == 3 {
            let mut caught = 0usize;
            for bit in 0..(HWM1_ORACLE160_BYTES * 8) {
                let mut alt = frame_bytes.clone();
                alt[bit >> 3] ^= 1u8 << (bit & 7);
                let vr = verify_optics_hwm1_frame(&alt, &OpticsHwm1VerifyOptions::default());
                if !vr.ok && vr.status == VerifyStatus::Altered {
                    caught += 1;
                }
            }
            assert_eq!(caught, 1280);
        }
        if tick == 1 {
            first_4k_sha = rr.frame_sha256.clone();
        } else if tick == 2 {
            assert_ne!(rr.frame_sha256, first_4k_sha);
            second_4k_sha = rr.frame_sha256.clone();
        } else {
            assert_ne!(rr.frame_sha256, first_4k_sha);
            assert_ne!(rr.frame_sha256, second_4k_sha);
            eprintln!(
                "[denserender-4k-mode3] backend={} adapter={} render_ms={:.3} sha256={}",
                caps.backend, caps.adapter_name, rr.render_ms, rr.frame_sha256
            );
        }

        let mut frame160 = [0u8; HWM1_ORACLE160_BYTES];
        frame160.copy_from_slice(&frame_bytes);
        prev_pulse = compute_optics_pulse_hash128(&frame160);
    }

    // 3. negative_control: 403 on non-loopback Host and Origin
    let bad_host_req =
        "GET /v1/capabilities HTTP/1.1\r\nHost: 127.0.0.1.evil.example\r\n\r\n".to_string();
    let (st_host, _, body_host) = send_raw_http(addr, &bad_host_req);
    assert_eq!(st_host, 403);
    assert!(body_host.contains("non_loopback_host_refused"));

    let bad_origin_req = format!(
        "GET /v1/capabilities HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nOrigin: https://computer.aquariuslab.org\r\n\r\n",
        addr.port()
    );
    let (st_orig, _, body_orig) = send_raw_http(addr, &bad_origin_req);
    assert_eq!(st_orig, 403);
    assert!(body_orig.contains("non_loopback_origin_refused"));

    // 4. negative_control: 400 on malformed render requests (including mode: 4 and mode: -1)
    let bad_bodies = [
        "{not json".to_string(),
        serde_json::json!({"width": 0, "height": 100, "mode": 1, "frameTick": 1, "sceneGen": 1, "uniforms": [0.0]}).to_string(),
        serde_json::json!({"width": 4096, "height": 2160, "mode": 1, "frameTick": 1, "sceneGen": 1, "uniforms": [0.0]}).to_string(),
        serde_json::json!({"width": 640, "height": 360, "mode": -1, "frameTick": 1, "sceneGen": 1, "uniforms": [0.0]}).to_string(),
        serde_json::json!({"width": 640, "height": 360, "mode": 4, "frameTick": 1, "sceneGen": 1, "uniforms": [0.0]}).to_string(),
        serde_json::json!({"width": 640, "height": 360, "mode": 9, "frameTick": 1, "sceneGen": 1, "uniforms": [0.0]}).to_string(),
        serde_json::json!({"width": 640, "height": 360, "mode": 1, "frameTick": 1, "sceneGen": 1, "format": "rgb24", "uniforms": [0.0]}).to_string(),
        serde_json::json!({"width": 640, "height": 360, "mode": 1, "frameTick": 1, "sceneGen": 1, "uniforms": []}).to_string(),
        serde_json::json!({"width": 640, "height": 360, "mode": 1, "frameTick": -1, "sceneGen": 1, "uniforms": [0.0]}).to_string(),
    ];
    for bad in &bad_bodies {
        let req = format!(
            "POST /v1/render HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
            addr.port(),
            bad.len(),
            bad
        );
        let (st_bad, _, body_bad) = send_raw_http(addr, &req);
        assert_eq!(st_bad, 400, "expected 400 for malformed payload: {}", bad);
        if bad.contains("\"mode\":4") || bad.contains("\"mode\":-1") {
            assert!(
                body_bad.contains("invalid_mode"),
                "expected invalid_mode reason for {}, got {}",
                bad,
                body_bad
            );
        }
    }

    // Direct RenderRequest::validate checks for mode 0..=3 accepted and -1 / 4 refused fail-closed
    for m in 0..=3i64 {
        let req = RenderRequest {
            schema: Some(DENSERENDER_BRIDGE_SCHEMA.to_string()),
            width: 3840,
            height: 2160,
            mode: m,
            frame_tick: 1,
            scene_gen: 1,
            format: Some("rgba8".to_string()),
            uniforms: vec![m as f64, 3840.0, 2160.0, 0.5],
        };
        assert!(req.validate(BRIDGE_MAX_WIDTH, BRIDGE_MAX_HEIGHT).is_ok());
    }
    for bad_m in [-1i64, 4i64] {
        let req = RenderRequest {
            schema: Some(DENSERENDER_BRIDGE_SCHEMA.to_string()),
            width: 3840,
            height: 2160,
            mode: bad_m,
            frame_tick: 1,
            scene_gen: 1,
            format: Some("rgba8".to_string()),
            uniforms: vec![bad_m as f64, 3840.0, 2160.0, 0.5],
        };
        assert_eq!(
            req.validate(BRIDGE_MAX_WIDTH, BRIDGE_MAX_HEIGHT).unwrap_err(),
            "invalid_mode"
        );
    }

    handle.stop();
}

#[test]
fn test_hardware_wgpu_optics_r6_kernels_and_zero_hot_disk_io() {
    let report = r6_kernels::verify_r6_kernels().expect("c11 r6 kernels must verify");
    assert!(report.dft_max_err < 1e-12);
    assert!(report.dft_real_muls > 0);
    assert!(report.entropy_scale_gain >= 0.0 && report.entropy_scale_gain <= 1.0);
    assert!(report.nebulabrot_var_gain > 2.0);

    let mut engine = BridgeOpticalEngine::auto_detect().expect("hardware wgpu adapter required");
    assert!(engine.is_hardware_wgpu());
    assert!(matches!(
        engine.backend_name(),
        "wgpu" | "vulkan" | "metal" | "dx12"
    ));

    // Read per-thread Linux /proc/thread-self/io write_bytes & syscw before & after a
    // multi-frame 4K render loop (isolated from parallel test threads initializing Vulkan).
    let read_thread_io = || -> Option<(u64, u64)> {
        let txt = std::fs::read_to_string("/proc/thread-self/io").ok()?;
        let mut write_bytes = 0u64;
        let mut syscw = 0u64;
        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("write_bytes:") {
                write_bytes = rest.trim().parse::<u64>().ok()?;
            } else if let Some(rest) = line.strip_prefix("syscw:") {
                syscw = rest.trim().parse::<u64>().ok()?;
            }
        }
        Some((write_bytes, syscw))
    };

    let mut req = ValidatedRenderRequest {
        width: 3840,
        height: 2160,
        mode: 0,
        frame_tick: 1,
        scene_gen: 1,
        format_code: 0,
        uniforms: [0.0f32; 64],
    };
    req.uniforms[3] = 0.5;
    req.uniforms[4] = 0.22;
    req.uniforms[5] = 0.54;

    let before_io = read_thread_io();
    let r1 = engine.render_and_seal(&req).expect("4K hardware render #1");
    req.frame_tick = 2;
    req.mode = 2;
    let r2 = engine.render_and_seal(&req).expect("4K hardware render #2");
    req.frame_tick = 3;
    req.mode = 3;
    let r3 = engine.render_and_seal(&req).expect("4K hardware render #3 (Mode 3)");
    assert!(engine.last_r6_entropy_gain() >= 0.0 && engine.last_r6_entropy_gain() <= 1.0);
    let after_io = read_thread_io();

    if let (Some((b_wb, b_sc)), Some((a_wb, a_sc))) = (before_io, after_io) {
        assert_eq!(
            a_wb.saturating_sub(b_wb),
            0,
            "hot render loop must perform 0 B disk writes"
        );
        assert_eq!(
            a_sc.saturating_sub(b_sc),
            0,
            "hot render loop must perform 0 write syscalls"
        );
    }

    assert!(r1.ok && r2.ok && r3.ok);
    assert_eq!(r1.frame_sha256.len(), 64);
    assert_eq!(r2.frame_sha256.len(), 64);
    assert_eq!(r3.frame_sha256.len(), 64);
    assert_ne!(r1.frame_sha256, r2.frame_sha256);
    assert_ne!(r2.frame_sha256, r3.frame_sha256);
    assert_ne!(r1.frame_sha256, r3.frame_sha256);

    let f1 = hex_decode(&r1.hwm1_frame_hex).unwrap();
    let f2 = hex_decode(&r2.hwm1_frame_hex).unwrap();
    let f3 = hex_decode(&r3.hwm1_frame_hex).unwrap();
    let v1 = verify_optics_hwm1_frame(&f1, &OpticsHwm1VerifyOptions::default());
    assert!(v1.ok);
    let mut f1_arr = [0u8; HWM1_ORACLE160_BYTES];
    f1_arr.copy_from_slice(&f1);
    let p1 = compute_optics_pulse_hash128(&f1_arr);
    let v2 = verify_optics_hwm1_frame(
        &f2,
        &OpticsHwm1VerifyOptions {
            expected_prev_pulse_hash128: Some(&p1),
            ..Default::default()
        },
    );
    assert!(v2.ok);
    let mut f2_arr = [0u8; HWM1_ORACLE160_BYTES];
    f2_arr.copy_from_slice(&f2);
    let p2 = compute_optics_pulse_hash128(&f2_arr);
    let v3 = verify_optics_hwm1_frame(
        &f3,
        &OpticsHwm1VerifyOptions {
            expected_prev_pulse_hash128: Some(&p2),
            ..Default::default()
        },
    );
    assert!(v3.ok);
    eprintln!(
        "[denserender-4k-mode3-hw] render_ms={:.3} sha256={}",
        r3.render_ms, r3.frame_sha256
    );

    // Also verify hardware bridge server end-to-end over loopback
    let hw_server =
        BridgeServer::bind_with_engine("127.0.0.1:0", BridgeOpticalEngine::auto_detect().expect("hardware gpu"))
            .expect("bind hardware bridge");
    let hw_addr = hw_server.local_addr();
    let hw_handle = hw_server.spawn();
    let req_cap = format!(
        "GET /v1/capabilities HTTP/1.1\r\nHost: 127.0.0.1:{}\r\n\r\n",
        hw_addr.port()
    );
    let (st, _, body) = send_raw_http(hw_addr, &req_cap);
    assert_eq!(st, 200);
    let caps: BridgeCapabilities = serde_json::from_str(&body).unwrap();
    assert!(caps.supports4k);
    assert!(caps.hwm1_oracle);
    hw_handle.stop();
}

#[test]
fn test_cli_bridge_listen_flag_and_non_loopback_refusal() {
    let bin = env!("CARGO_BIN_EXE_denserender_wgpu");

    // 1. negative_control: non-loopback CLI flag refuses fail-closed with non-zero exit
    let bad_out = Command::new(bin)
        .args(["--bridge-listen", "0.0.0.0:0"])
        .output()
        .expect("spawn denserender_wgpu for negative_control");
    assert!(!bad_out.status.success());
    let stderr_txt = String::from_utf8_lossy(&bad_out.stderr);
    assert!(
        stderr_txt.contains("non_loopback_bind_refused"),
        "expected non_loopback_bind_refused in stderr, got: {}",
        stderr_txt
    );

    // 2. Live ephemeral --bridge-listen 127.0.0.1:0 prints DENSERENDER_BRIDGE_URL and serves
    let mut child = Command::new(bin)
        .args(["--bridge-listen", "127.0.0.1:0"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn denserender_wgpu bridge");

    let stdout = child.stdout.take().expect("child stdout");
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    reader.read_line(&mut line).expect("read bridge URL line");
    let trimmed = line.trim();
    let url = trimmed
        .strip_prefix("DENSERENDER_BRIDGE_URL=")
        .expect("stdout must print DENSERENDER_BRIDGE_URL=...");
    let host_port = url
        .strip_prefix("http://")
        .expect("bridge URL must start with http://");
    let addr: SocketAddr = host_port.parse().expect("parse emitted loopback SocketAddr");
    assert_eq!(addr.ip().to_string(), "127.0.0.1");

    let req_cap = format!(
        "GET /v1/capabilities HTTP/1.1\r\nHost: 127.0.0.1:{}\r\n\r\n",
        addr.port()
    );
    let (st, _, body) = send_raw_http(addr, &req_cap);
    assert_eq!(st, 200);
    let caps: BridgeCapabilities = serde_json::from_str(&body).expect("parse CLI capabilities");
    assert_eq!(caps.schema, DENSERENDER_BRIDGE_SCHEMA);
    assert!(caps.supports4k);
    assert!(caps.hwm1_oracle);

    let _ = child.kill();
    let _ = child.wait();
}

#[test]
fn test_negative_control_http_header_smuggling_bounds_and_frame_tick_range() {
    let hw_server =
        BridgeServer::bind("127.0.0.1:0").expect("bind hardware loopback bridge");
    let addr = hw_server.local_addr();
    let handle = hw_server.spawn();

    // 1. Missing Host header refused fail-closed (403)
    let (st_no_host, _, body_no_host) = send_raw_http(addr, "GET /v1/capabilities HTTP/1.1\r\n\r\n");
    assert_eq!(st_no_host, 403, "missing Host must be refused: {}", body_no_host);

    // 2. Duplicate Host header (evil + loopback) refused fail-closed (403)
    let req_dup_host = format!(
        "GET /v1/capabilities HTTP/1.1\r\nHost: evil.example\r\nHost: 127.0.0.1:{}\r\n\r\n",
        addr.port()
    );
    let (st_dup_host, _, body_dup_host) = send_raw_http(addr, &req_dup_host);
    assert_eq!(st_dup_host, 403, "duplicate Host must be refused: {}", body_dup_host);

    // 3. Duplicate Origin header (evil + loopback) refused fail-closed (403)
    let req_dup_origin = format!(
        "GET /v1/capabilities HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nOrigin: https://evil.example\r\nOrigin: http://127.0.0.1:4173\r\n\r\n",
        addr.port()
    );
    let (st_dup_orig, _, body_dup_orig) = send_raw_http(addr, &req_dup_origin);
    assert_eq!(st_dup_orig, 403, "duplicate Origin must be refused: {}", body_dup_orig);

    // 4. Duplicate Content-Length and Transfer-Encoding refused fail-closed (400)
    let req_dup_cl = format!(
        "POST /v1/render HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\n{{}}",
        addr.port()
    );
    let (st_dup_cl, _, _) = send_raw_http(addr, &req_dup_cl);
    assert_eq!(st_dup_cl, 400);

    let req_te = format!(
        "POST /v1/render HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        addr.port()
    );
    let (st_te, _, _) = send_raw_http(addr, &req_te);
    assert_eq!(st_te, 400);

    // 5. Unbroken oversized header line refused without unbounded allocation (400)
    let huge_hdr = "A".repeat(20_000);
    let req_huge = format!("GET /{} HTTP/1.1\r\nHost: 127.0.0.1:{}\r\n\r\n", huge_hdr, addr.port());
    let (st_huge, _, _) = send_raw_http(addr, &req_huge);
    assert_eq!(st_huge, 400);

    // 6. frameTick > 48-bit HWM1-ORACLE capacity ((1 << 48) + 7) refused fail-closed (400)
    let bad_tick_body = serde_json::json!({
        "width": 64,
        "height": 64,
        "mode": 0,
        "frameTick": (1i64 << 48) + 7,
        "sceneGen": 1,
        "uniforms": [0.0, 0.0, 0.0, 1.0]
    })
    .to_string();
    let req_bad_tick = format!(
        "POST /v1/render HTTP/1.1\r\nHost: 127.0.0.1:{}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
        addr.port(),
        bad_tick_body.len(),
        bad_tick_body
    );
    let (st_tick, _, body_tick) = send_raw_http(addr, &req_bad_tick);
    assert_eq!(st_tick, 400, "48-bit overflow frameTick must be refused: {}", body_tick);

    handle.stop();
}
