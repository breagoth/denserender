//! Canonical pure-Rust Highwayman module for `denserender` (`wgpu`).
//!
//! Zero external dependencies beyond `sha2` already present in `Cargo.toml`.
//! Provides byte-exact parity with:
//! - C11 (`softspace_highwayman_tunnel.c` / `softspace_highwayman_tunnel.h`)
//! - WASM (`softspace_core.wasm` / `softspace_core_wasm.c`)
//! - TypeScript (`highwayman.ts` and `webgpuOpticsCavity.ts`)
//! - Python (`hwm1_frame_codec.py`)
//!
//! Includes:
//! - `SipHash-2-4-128`
//! - `IMP-3` keyed ARX mixer (`arx_mix64`, `arx_mac32`)
//! - `20 B` `Da'at-20` (`0xDA02 + MAC32`)
//! - `160 B` canonical quartet `SsHwm1Oracle160` (`"HWMO"` + 16-shard Merkle-SHA256 + SipHash-2-4-128)
//! - `160 B` optical cavity `HWM1-ORACLE` (`"HWM1"` + 16-shard optical Merkle + beacon tag + SipHash-2-4-128)

use sha2::{Digest, Sha256};

pub const SL2_PRIME: u32 = 65_521;

pub const MAGIC_DAAT20: u16 = 0xda02;
pub const MAGIC_HWM1: u32 = 0x314d_5748; // "HWM1" LE
pub const MAGIC_HWMO: u32 = 0x4f4d_5748; // "HWMO" LE
pub const MAGIC_SSZ2: u32 = 0x325a_5353; // "SSZ2" LE

pub const DAAT20_BYTES: usize = 20;
pub const HWM1_ORACLE160_BYTES: usize = 160;
pub const OPTICS_SHARD_COUNT: usize = 16;

pub const DEFAULT_K0: u64 = 0x7012_cafe_2026_a5a5;
pub const DEFAULT_K1: u64 = 0x9e37_79b9_7f4a_7c15;

pub const DEFAULT_OPTICS_HOP_KEY: [u8; 16] = *b"AQUARIUSHWM12026";
pub const DEFAULT_OPTICS_COMMIT_KEY: [u8; 16] = *b"SOFTSPACEOPTICS1";
pub const HWM1_TAG_PREFIX: [u8; 8] = *b"HWM1-TAG";

pub const OPTICS_HWM1_FLAG_REV1: u16 = 0x0001;
pub const OPTICS_HWM1_FLAG_MODE1: u16 = 0x0010;
pub const OPTICS_HWM1_FLAG_QPC_VALID: u16 = 0x0020;
pub const OPTICS_HWM1_N3A_SHIFT: u16 = 7;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyStatus {
    Verified,
    Altered,
    StateMismatch,
    NonconformingPeer,
}

impl VerifyStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            VerifyStatus::Verified => "verified",
            VerifyStatus::Altered => "altered",
            VerifyStatus::StateMismatch => "state_mismatch",
            VerifyStatus::NonconformingPeer => "nonconforming_peer",
        }
    }
}

/// Constant-time equality comparison for fixed-length MACs and digests.
#[inline]
pub fn ct_memeq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    // Prevent branch-short-circuiting optimizations over the accumulated difference.
    std::hint::black_box(diff) == 0
}

#[inline]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(data);
    let out = hasher.finalize();
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&out);
    arr
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn hex_decode(hex: &str) -> Result<Vec<u8>, &'static str> {
    if (hex.len() & 1) != 0 {
        return Err("nonconforming_peer: odd_hex_length");
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let nibble = |c: u8| -> Result<u8, &'static str> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err("nonconforming_peer: invalid_hex_digit"),
        }
    };
    for pair in bytes.chunks_exact(2) {
        let hi = nibble(pair[0])?;
        let lo = nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

#[inline]
fn load_u64_le(slice: &[u8]) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&slice[..8]);
    u64::from_le_bytes(b)
}

#[inline]
fn sipround(v0: &mut u64, v1: &mut u64, v2: &mut u64, v3: &mut u64) {
    *v0 = v0.wrapping_add(*v1);
    *v1 = v1.rotate_left(13) ^ *v0;
    *v0 = v0.rotate_left(32);

    *v2 = v2.wrapping_add(*v3);
    *v3 = v3.rotate_left(16) ^ *v2;

    *v0 = v0.wrapping_add(*v3);
    *v3 = v3.rotate_left(21) ^ *v0;

    *v2 = v2.wrapping_add(*v1);
    *v1 = v1.rotate_left(17) ^ *v2;
    *v2 = v2.rotate_left(32);
}

/// Canonical `SipHash-2-4-128` matching C11 `ss_hwm_siphash24_128`, WASM `softspace_core.wasm`,
/// TypeScript `siphash24_128` / `opticsSiphash24_128`, and Python `siphash24_128`.
pub fn siphash24_128(key: &[u8; 16], msg: &[u8]) -> [u8; 16] {
    let k0 = load_u64_le(&key[0..8]);
    let k1 = load_u64_le(&key[8..16]);

    let mut v0 = 0x736f_6d65_7073_6575u64 ^ k0;
    let mut v1 = 0x646f_7261_6e64_6f6du64 ^ k1 ^ 0xeeu64;
    let mut v2 = 0x6c79_6765_6e65_7261u64 ^ k0;
    let mut v3 = 0x7465_6462_7974_6573u64 ^ k1;

    let blocks = msg.len() / 8;
    for i in 0..blocks {
        let m = load_u64_le(&msg[i * 8..i * 8 + 8]);
        v3 ^= m;
        sipround(&mut v0, &mut v1, &mut v2, &mut v3);
        sipround(&mut v0, &mut v1, &mut v2, &mut v3);
        v0 ^= m;
    }

    let mut b = ((msg.len() as u64) & 0xff) << 56;
    let tail = &msg[blocks * 8..];
    for (i, &byte) in tail.iter().enumerate() {
        b |= (byte as u64) << (8 * i);
    }

    v3 ^= b;
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    v0 ^= b;

    v2 ^= 0xeeu64;
    for _ in 0..4 {
        sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    }
    let h0 = v0 ^ v1 ^ v2 ^ v3;

    v1 ^= 0xddu64;
    for _ in 0..4 {
        sipround(&mut v0, &mut v1, &mut v2, &mut v3);
    }
    let h1 = v0 ^ v1 ^ v2 ^ v3;

    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&h0.to_le_bytes());
    out[8..16].copy_from_slice(&h1.to_le_bytes());
    out
}

/// IMP-3 64-bit ARX mixer matching C11 `ss_hwm_arx_mix64`.
#[inline]
pub fn arx_mix64(x: u64, k: u64) -> u64 {
    let mut v = x ^ k;
    v = v.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    v ^= v >> 30;
    v = v.wrapping_mul(0x94d0_49bb_1331_11eb);
    v ^= v >> 31;
    v
}

/// IMP-3 keyed ARX MAC32 matching C11 `ss_hwm_arx_mac32`.
#[inline]
pub fn arx_mac32(k0: u64, k1: u64, pay56: u64, tag8: u32) -> u32 {
    let x = arx_mix64(
        (pay56 & 0x00ff_ffff_ffff_ffff) ^ (((tag8 & 0xff) as u64) << 56),
        k0,
    );
    let x = arx_mix64(x ^ k1.rotate_left(17), k1 ^ 0x9e37_79b9_7f4a_7c15);
    (x ^ (x >> 32)) as u32
}

/// 16-shard parallel Merkle-SHA256 matching C11 `ss_hwm_merkle16_sha256`, WASM `ss_merkle16_raw`,
/// TS `merkle16Sha256`, and Python `merkle16_payload_sha256`.
pub fn merkle16_sha256(payload: &[u8]) -> [u8; 32] {
    let len = payload.len();
    let chunk = len.div_ceil(16);
    let mut lv = [[0u8; 32]; 16];
    for (i, slot) in lv.iter_mut().enumerate() {
        let off = i * chunk;
        let slice = if off < len {
            let end = (off + chunk).min(len);
            &payload[off..end]
        } else {
            &[]
        };
        *slot = sha256(slice);
    }

    let mut n = 16usize;
    let mut pair = [0u8; 64];
    while n > 1 {
        let half = n / 2;
        for i in 0..half {
            pair[0..32].copy_from_slice(&lv[2 * i]);
            pair[32..64].copy_from_slice(&lv[2 * i + 1]);
            lv[i] = sha256(&pair);
        }
        n = half;
    }
    lv[0]
}

/// TESLA delayed key disclosure chain step: `SHA-256("DKCH" || key32)`.
pub fn dk_chain_advance(key32: &[u8; 32]) -> [u8; 32] {
    let mut dom = [0u8; 36];
    dom[0..4].copy_from_slice(b"DKCH");
    dom[4..36].copy_from_slice(key32);
    sha256(&dom)
}

// ============================================================================
// Frame 1: Canonical 20 B Da'at-20 (`0xDA02` + IMP-3 ARX MAC32)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DaatSep20 {
    pub magic: u16,
    pub tag: u8,
    pub arity: u8,
    pub ref_id: u32,
    pub epoch: u32,
    pub rel_code: u32,
    pub mac32: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DaatVerifyResult {
    pub ok: bool,
    pub status: VerifyStatus,
    pub reason: &'static str,
    pub frame: Option<DaatSep20>,
}

pub fn seal_daat20(
    tag: u8,
    arity: u8,
    ref_id: u32,
    epoch: u32,
    rel_code: u32,
    k0: u64,
    k1: u64,
) -> [u8; DAAT20_BYTES] {
    let mut raw = [0u8; DAAT20_BYTES];
    raw[0..2].copy_from_slice(&MAGIC_DAAT20.to_le_bytes());
    raw[2] = tag;
    raw[3] = arity;
    raw[4..8].copy_from_slice(&ref_id.to_le_bytes());
    raw[8..12].copy_from_slice(&epoch.to_le_bytes());
    raw[12..16].copy_from_slice(&rel_code.to_le_bytes());

    let w0 = load_u64_le(&raw[0..8]);
    let w1 = load_u64_le(&raw[8..16]);
    let mix = arx_mix64(w0 ^ k0, w1 ^ k1);
    let mac32 = (mix ^ (mix >> 32)) as u32;
    raw[16..20].copy_from_slice(&mac32.to_le_bytes());
    raw
}

pub fn read_daat20(frame: &[u8]) -> Option<DaatSep20> {
    if frame.len() != DAAT20_BYTES {
        return None;
    }
    let magic = u16::from_le_bytes([frame[0], frame[1]]);
    if magic != MAGIC_DAAT20 {
        return None;
    }
    Some(DaatSep20 {
        magic,
        tag: frame[2],
        arity: frame[3],
        ref_id: u32::from_le_bytes([frame[4], frame[5], frame[6], frame[7]]),
        epoch: u32::from_le_bytes([frame[8], frame[9], frame[10], frame[11]]),
        rel_code: u32::from_le_bytes([frame[12], frame[13], frame[14], frame[15]]),
        mac32: u32::from_le_bytes([frame[16], frame[17], frame[18], frame[19]]),
    })
}

pub fn verify_daat20(frame: &[u8], k0: u64, k1: u64) -> DaatVerifyResult {
    if frame.len() != DAAT20_BYTES {
        return DaatVerifyResult {
            ok: false,
            status: VerifyStatus::NonconformingPeer,
            reason: "daat20_length_mismatch",
            frame: None,
        };
    }
    let magic = u16::from_le_bytes([frame[0], frame[1]]);
    if magic != MAGIC_DAAT20 {
        return DaatVerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "daat20_magic_mismatch",
            frame: None,
        };
    }
    let parsed = match read_daat20(frame) {
        Some(f) => f,
        None => {
            return DaatVerifyResult {
                ok: false,
                status: VerifyStatus::Altered,
                reason: "daat20_decode_failed",
                frame: None,
            }
        }
    };
    let expected = seal_daat20(
        parsed.tag,
        parsed.arity,
        parsed.ref_id,
        parsed.epoch,
        parsed.rel_code,
        k0,
        k1,
    );
    if !ct_memeq(&expected[16..20], &frame[16..20]) {
        return DaatVerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "daat20_mac32_mismatch",
            frame: Some(parsed),
        };
    }
    DaatVerifyResult {
        ok: true,
        status: VerifyStatus::Verified,
        reason: "ok",
        frame: Some(parsed),
    }
}

// ============================================================================
// Frame 3A: Canonical Quartet 160 B `SsHwm1Oracle160` ("HWMO")
// Byte-exact parity with C11, WASM (`softspace_core.wasm`), TS (`highwayman.ts`),
// and Python (`hwm1_frame_codec.py`).
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hwm1Oracle160Fields {
    pub flags: u32,
    pub epoch: u64,
    pub dk_chain: [u8; 32],
    pub prev_hash: [u8; 32],
    pub world_root: [u8; 32],
    pub payload_merkle16: [u8; 32],
    pub siphash128: [u8; 16],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Oracle160VerifyResult {
    pub ok: bool,
    pub status: VerifyStatus,
    pub reason: &'static str,
    pub fields: Option<Hwm1Oracle160Fields>,
}

pub fn seal_hwm1_oracle160(
    flags: u32,
    epoch: u64,
    dk_chain: &[u8; 32],
    prev_hash: &[u8; 32],
    world_root: &[u8; 32],
    payload: &[u8],
    sip_key: &[u8; 16],
) -> [u8; HWM1_ORACLE160_BYTES] {
    let mut raw = [0u8; HWM1_ORACLE160_BYTES];
    raw[0..4].copy_from_slice(&MAGIC_HWMO.to_le_bytes());
    raw[4..8].copy_from_slice(&flags.to_le_bytes());
    raw[8..16].copy_from_slice(&epoch.to_le_bytes());
    raw[16..48].copy_from_slice(dk_chain);
    raw[48..80].copy_from_slice(prev_hash);
    raw[80..112].copy_from_slice(world_root);
    let m16 = merkle16_sha256(payload);
    raw[112..144].copy_from_slice(&m16);
    let sip = siphash24_128(sip_key, &raw[0..144]);
    raw[144..160].copy_from_slice(&sip);
    raw
}

pub fn read_hwm1_oracle160(frame: &[u8]) -> Option<Hwm1Oracle160Fields> {
    if frame.len() != HWM1_ORACLE160_BYTES {
        return None;
    }
    let magic = u32::from_le_bytes([frame[0], frame[1], frame[2], frame[3]]);
    if magic != MAGIC_HWMO {
        return None;
    }
    let mut dk_chain = [0u8; 32];
    let mut prev_hash = [0u8; 32];
    let mut world_root = [0u8; 32];
    let mut payload_merkle16 = [0u8; 32];
    let mut siphash128 = [0u8; 16];
    dk_chain.copy_from_slice(&frame[16..48]);
    prev_hash.copy_from_slice(&frame[48..80]);
    world_root.copy_from_slice(&frame[80..112]);
    payload_merkle16.copy_from_slice(&frame[112..144]);
    siphash128.copy_from_slice(&frame[144..160]);
    Some(Hwm1Oracle160Fields {
        flags: u32::from_le_bytes([frame[4], frame[5], frame[6], frame[7]]),
        epoch: load_u64_le(&frame[8..16]),
        dk_chain,
        prev_hash,
        world_root,
        payload_merkle16,
        siphash128,
    })
}

pub fn verify_hwm1_oracle160(
    frame: &[u8],
    payload: &[u8],
    sip_key: &[u8; 16],
) -> Oracle160VerifyResult {
    if frame.len() != HWM1_ORACLE160_BYTES {
        return Oracle160VerifyResult {
            ok: false,
            status: VerifyStatus::NonconformingPeer,
            reason: "oracle160_length_mismatch",
            fields: None,
        };
    }
    let fields = match read_hwm1_oracle160(frame) {
        Some(f) => f,
        None => {
            return Oracle160VerifyResult {
                ok: false,
                status: VerifyStatus::Altered,
                reason: "oracle160_magic_mismatch",
                fields: None,
            }
        }
    };
    let expected_merkle = merkle16_sha256(payload);
    if !ct_memeq(&expected_merkle, &fields.payload_merkle16) {
        return Oracle160VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "oracle160_merkle16_mismatch",
            fields: Some(fields),
        };
    }
    let expected_sip = siphash24_128(sip_key, &frame[0..144]);
    if !ct_memeq(&expected_sip, &fields.siphash128) {
        return Oracle160VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "oracle160_siphash128_mismatch",
            fields: Some(fields),
        };
    }
    Oracle160VerifyResult {
        ok: true,
        status: VerifyStatus::Verified,
        reason: "ok",
        fields: Some(fields),
    }
}

// ============================================================================
// Frame 3B: Optical Cavity 160 B `HWM1-ORACLE` ("HWM1")
// Byte-exact parity with `sealOpticsHwm1Frame` / `verifyOpticsHwm1Frame` in
// `aquarius-website/computer/src/client/plato/webgpuOpticsCavity.ts`.
// ============================================================================

#[derive(Debug, Clone)]
pub struct OpticsHwm1SealInput<'a> {
    pub frame_tick: u64,
    pub width: u32,
    pub height: u32,
    pub mode: u32,
    pub stage: u32,
    pub scene_gen: u32,
    pub dirty_shard_mask: u32,
    pub shard_digests: [u32; OPTICS_SHARD_COUNT],
    pub prev_pulse_hash128: [u8; 16],
    pub delta_input_bytes: Option<&'a [u8]>,
    pub chain_id: u16,
    pub hop_key: [u8; 16],
    pub commit_key: [u8; 16],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpticsHwm1Commit {
    pub frame_bytes: [u8; HWM1_ORACLE160_BYTES],
    pub merkle_root: [u8; 32],
    pub merkle_root_hex: String,
    pub pulse_hash128: [u8; 16],
    pub pulse_hash128_hex: String,
    pub frame_tick: u64,
    pub dirty_shard_mask: u32,
    pub shard_digests: [u32; OPTICS_SHARD_COUNT],
}

#[derive(Debug, Clone, Copy)]
pub struct OpticsHwm1VerifyOptions<'a> {
    pub expected_prev_pulse_hash128: Option<&'a [u8; 16]>,
    pub expected_merkle_root: Option<&'a [u8; 32]>,
    pub hop_key: [u8; 16],
    pub commit_key: [u8; 16],
}

impl Default for OpticsHwm1VerifyOptions<'_> {
    fn default() -> Self {
        Self {
            expected_prev_pulse_hash128: None,
            expected_merkle_root: None,
            hop_key: DEFAULT_OPTICS_HOP_KEY,
            commit_key: DEFAULT_OPTICS_COMMIT_KEY,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpticsHwm1VerifyResult {
    pub ok: bool,
    pub status: VerifyStatus,
    pub reason: &'static str,
    pub frame_bytes: usize,
    pub frame_tick: u64,
    pub dirty_shard_mask: u32,
    pub merkle_root_hex: String,
    pub pulse_hash128_hex: String,
}

pub fn compute_optics_beacon_tag(prefix128: &[u8; 128], commit_key16: &[u8; 16]) -> [u8; 16] {
    let mut buf = [0u8; 8 + 16 + 128];
    buf[0..8].copy_from_slice(&HWM1_TAG_PREFIX);
    buf[8..24].copy_from_slice(commit_key16);
    buf[24..152].copy_from_slice(prefix128);
    let digest = sha256(&buf);
    let mut out = [0u8; 16];
    out.copy_from_slice(&digest[0..16]);
    out
}

pub fn compute_optics_pulse_hash128(frame160: &[u8; HWM1_ORACLE160_BYTES]) -> [u8; 16] {
    let digest = sha256(&frame160[0..144]);
    let mut out = [0u8; 16];
    out.copy_from_slice(&digest[0..16]);
    out
}

/// Computes the 32-byte 16-shard binary Merkle root over 16 GPU/software-reduced `u32`
/// optical shard digests bound to frame tick, dimensions, mode, and scene generation.
pub fn compute_optics_merkle_root16(
    shard_digests: &[u32; OPTICS_SHARD_COUNT],
    frame_tick: u64,
    width: u32,
    height: u32,
    mode: u32,
    scene_gen: u32,
) -> [u8; 32] {
    let mut layer = [[0u8; 32]; OPTICS_SHARD_COUNT];
    let mut leaf_buf = [0u8; 25];
    leaf_buf[0] = 0x00;
    leaf_buf[9..13].copy_from_slice(&(frame_tick as u32).to_le_bytes());
    let dims_packed = (width & 0xffff) | ((height & 0xffff) << 16);
    leaf_buf[13..17].copy_from_slice(&dims_packed.to_le_bytes());
    leaf_buf[17..21].copy_from_slice(&mode.to_le_bytes());
    leaf_buf[21..25].copy_from_slice(&scene_gen.to_le_bytes());

    for (i, slot) in layer.iter_mut().enumerate() {
        leaf_buf[1..5].copy_from_slice(&(i as u32).to_le_bytes());
        leaf_buf[5..9].copy_from_slice(&shard_digests[i].to_le_bytes());
        *slot = sha256(&leaf_buf);
    }

    let mut pair_buf = [0u8; 65];
    pair_buf[0] = 0x01;
    let mut width_lv = OPTICS_SHARD_COUNT >> 1;
    while width_lv >= 1 {
        for i in 0..width_lv {
            pair_buf[1..33].copy_from_slice(&layer[2 * i]);
            pair_buf[33..65].copy_from_slice(&layer[2 * i + 1]);
            layer[i] = sha256(&pair_buf);
        }
        width_lv >>= 1;
    }
    layer[0]
}

/// Seals a coarse optical frame/wave commit into an exact 160-byte `HWM1-ORACLE` frame
/// bit-identical to `sealOpticsHwm1Frame` in `webgpuOpticsCavity.ts`.
pub fn seal_optics_hwm1_frame(input: &OpticsHwm1SealInput<'_>) -> OpticsHwm1Commit {
    let merkle_root = compute_optics_merkle_root16(
        &input.shard_digests,
        input.frame_tick,
        input.width,
        input.height,
        input.mode,
        input.scene_gen,
    );

    let mut default_delta = [0u8; OPTICS_SHARD_COUNT * 4];
    for (i, &w) in input.shard_digests.iter().enumerate() {
        default_delta[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
    }
    let delta_root = sha256(input.delta_input_bytes.unwrap_or(&default_delta));

    let mut buf = [0u8; HWM1_ORACLE160_BYTES];
    let flags: u16 = OPTICS_HWM1_FLAG_REV1
        | OPTICS_HWM1_FLAG_MODE1
        | OPTICS_HWM1_FLAG_QPC_VALID
        | (1u16 << OPTICS_HWM1_N3A_SHIFT);

    buf[0..4].copy_from_slice(b"HWM1");
    buf[4..6].copy_from_slice(&flags.to_le_bytes());
    buf[6..8].copy_from_slice(&1u16.to_le_bytes()); // incarnation
    buf[8..12].copy_from_slice(&(input.frame_tick as u32).to_le_bytes());
    buf[12..14].copy_from_slice(&(((input.frame_tick >> 32) & 0xffff) as u16).to_le_bytes());
    buf[14..16].copy_from_slice(&input.chain_id.to_le_bytes());
    buf[16..18].copy_from_slice(&((input.width & 0xffff) as u16).to_le_bytes());
    buf[18..20].copy_from_slice(&((input.height & 0xffff) as u16).to_le_bytes());
    let mode_stage_scene = (input.mode & 0x0f)
        | ((input.stage & 0x0f) << 4)
        | ((input.scene_gen & 0x00ff_ffff) << 8);
    buf[20..24].copy_from_slice(&mode_stage_scene.to_le_bytes());
    buf[24..56].copy_from_slice(&merkle_root);
    buf[56..72].copy_from_slice(&input.prev_pulse_hash128);
    buf[72..76].copy_from_slice(&(input.dirty_shard_mask & 0xffff).to_le_bytes());
    buf[76..80].copy_from_slice(&0u32.to_le_bytes());
    buf[80..112].copy_from_slice(&delta_root);

    let commit_hash = sha256(&input.commit_key);
    buf[112..128].copy_from_slice(&commit_hash[0..16]);

    let mut prefix128 = [0u8; 128];
    prefix128.copy_from_slice(&buf[0..128]);
    let beacon_tag = compute_optics_beacon_tag(&prefix128, &input.commit_key);
    buf[128..144].copy_from_slice(&beacon_tag);

    let fast_hop_mac = siphash24_128(&input.hop_key, &buf[0..144]);
    buf[144..160].copy_from_slice(&fast_hop_mac);

    let pulse_hash128 = compute_optics_pulse_hash128(&buf);
    OpticsHwm1Commit {
        frame_bytes: buf,
        merkle_root,
        merkle_root_hex: hex_encode(&merkle_root),
        pulse_hash128,
        pulse_hash128_hex: hex_encode(&pulse_hash128),
        frame_tick: input.frame_tick,
        dirty_shard_mask: input.dirty_shard_mask & 0xffff,
        shard_digests: input.shard_digests,
    }
}

/// Verifies an exact 160-byte optical cavity `HWM1-ORACLE` frame, catching 100% of single-bit
/// alterations across all 1,280 bits (`VerifyStatus::Altered`) and chain/Merkle divergence
/// (`VerifyStatus::StateMismatch`).
pub fn verify_optics_hwm1_frame(
    frame: &[u8],
    opts: &OpticsHwm1VerifyOptions<'_>,
) -> OpticsHwm1VerifyResult {
    if frame.len() != HWM1_ORACLE160_BYTES {
        return OpticsHwm1VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "frame_length_mismatch",
            frame_bytes: frame.len(),
            frame_tick: 0,
            dirty_shard_mask: 0,
            merkle_root_hex: String::new(),
            pulse_hash128_hex: String::new(),
        };
    }

    let mut frame160 = [0u8; HWM1_ORACLE160_BYTES];
    frame160.copy_from_slice(frame);

    let tick_lo = u32::from_le_bytes([frame160[8], frame160[9], frame160[10], frame160[11]]) as u64;
    let tick_hi = u16::from_le_bytes([frame160[12], frame160[13]]) as u64;
    let frame_tick = tick_lo | (tick_hi << 32);
    let dirty_shard_mask =
        u32::from_le_bytes([frame160[72], frame160[73], frame160[74], frame160[75]]) & 0xffff;
    let merkle_root_hex = hex_encode(&frame160[24..56]);
    let pulse_hash128_hex = hex_encode(&compute_optics_pulse_hash128(&frame160));

    if &frame160[0..4] != b"HWM1" {
        return OpticsHwm1VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "magic_mismatch",
            frame_bytes: frame160.len(),
            frame_tick,
            dirty_shard_mask,
            merkle_root_hex,
            pulse_hash128_hex,
        };
    }

    let expected_hop = siphash24_128(&opts.hop_key, &frame160[0..144]);
    if !ct_memeq(&expected_hop, &frame160[144..160]) {
        return OpticsHwm1VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "hop_mac_mismatch",
            frame_bytes: frame160.len(),
            frame_tick,
            dirty_shard_mask,
            merkle_root_hex,
            pulse_hash128_hex,
        };
    }

    let mut prefix128 = [0u8; 128];
    prefix128.copy_from_slice(&frame160[0..128]);
    let expected_beacon = compute_optics_beacon_tag(&prefix128, &opts.commit_key);
    if !ct_memeq(&expected_beacon, &frame160[128..144]) {
        return OpticsHwm1VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "beacon_tag_mismatch",
            frame_bytes: frame160.len(),
            frame_tick,
            dirty_shard_mask,
            merkle_root_hex,
            pulse_hash128_hex,
        };
    }

    let flags = u16::from_le_bytes([frame160[4], frame160[5]]);
    if (flags & OPTICS_HWM1_FLAG_REV1) == 0 {
        return OpticsHwm1VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: "rev1_flag_absent",
            frame_bytes: frame160.len(),
            frame_tick,
            dirty_shard_mask,
            merkle_root_hex,
            pulse_hash128_hex,
        };
    }

    if let Some(exp_prev) = opts.expected_prev_pulse_hash128 {
        if !ct_memeq(exp_prev, &frame160[56..72]) {
            return OpticsHwm1VerifyResult {
                ok: false,
                status: VerifyStatus::StateMismatch,
                reason: "prev_pulse_hash_mismatch",
                frame_bytes: frame160.len(),
                frame_tick,
                dirty_shard_mask,
                merkle_root_hex,
                pulse_hash128_hex,
            };
        }
    }

    if let Some(exp_merkle) = opts.expected_merkle_root {
        if !ct_memeq(exp_merkle, &frame160[24..56]) {
            return OpticsHwm1VerifyResult {
                ok: false,
                status: VerifyStatus::StateMismatch,
                reason: "merkle_root_mismatch",
                frame_bytes: frame160.len(),
                frame_tick,
                dirty_shard_mask,
                merkle_root_hex,
                pulse_hash128_hex,
            };
        }
    }

    OpticsHwm1VerifyResult {
        ok: true,
        status: VerifyStatus::Verified,
        reason: "ok",
        frame_bytes: frame160.len(),
        frame_tick,
        dirty_shard_mask,
        merkle_root_hex,
        pulse_hash128_hex,
    }
}

// ============================================================================
// IMP-9: O(changed) 224 B Incremental Scene-Pack Seal (`ss_seal_*`)
// 64 B 4-carrier Pass-H header + 160 B `SsHwm1Oracle160` envelope = 224 B.
// Byte-exact parity with `src/scene_builder.py` (`ss_seal_pack_224`).
// ============================================================================

pub const SS_SEAL_HEADER64_BYTES: usize = 64;
pub const SS_SEAL_224_BYTES: usize = SS_SEAL_HEADER64_BYTES + HWM1_ORACLE160_BYTES; // 224
pub const SS_SEAL_DOMAIN_SCENE: u32 = 0x4452_5343; // 'DRSC'
pub const DEFAULT_SCENE_SEAL_KEY: [u8; 16] = *b"DENSERENDER224S9";

const SS_PASS_H_PREFIX: u32 = 0x3f00_0000;
const SS_PASS_H_MANTISSA: u32 = 0x007f_ffff;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct SsCarrier16 {
    pub w: [u32; 4],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct SsDigest128 {
    pub lo: u64,
    pub hi: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsSealPatchEntry {
    pub index: u32,
    pub xor_carrier: SsCarrier16,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsSealPatch {
    pub before: [SsCarrier16; 4],
    pub after: [SsCarrier16; 4],
    pub entries: Vec<SsSealPatchEntry>,
    pub nbytes: usize,
    pub delta: SsDigest128,
    pub domain: u32,
    pub from_epoch: u32,
    pub to_epoch: u32,
}

#[derive(Debug, Clone)]
pub struct SsSealVault {
    pub header: [SsCarrier16; 4],
    pub particles: Vec<SsCarrier16>,
    pub nbytes: usize,
    pub domain: u32,
    pub epoch: u32,
    pub carrier_key: u32,
    pub k: [u64; 4],
    pub sum: SsDigest128,
    pub sip_key: [u8; 16],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SsSeal224VerifyResult {
    pub ok: bool,
    pub status: VerifyStatus,
    pub reason: &'static str,
    pub seal_bytes: usize,
    pub epoch: u32,
    pub nbytes: usize,
    pub digest_hex: String,
}

#[inline]
fn ss_pass_h_mac32(m0: u32, m1: u32, m2: u32, idx: u32, key: u32) -> u32 {
    let mut a = m0 ^ key.wrapping_add(0x9e37_79b9);
    let mut b = m1 ^ idx.wrapping_mul(2_654_435_761).wrapping_add(0x85eb_ca6b);
    let mut c = m2 ^ (key ^ idx).wrapping_mul(2_246_822_519).wrapping_add(0xc2b2_ae35);
    a = a.wrapping_add(b);
    c = (c ^ a).rotate_right(13);
    b = b.wrapping_add(c);
    a = (a ^ b).rotate_right(7);
    c = c.wrapping_add(a);
    b = (b ^ c).rotate_right(17);
    a = a.wrapping_add(b);
    c = (c ^ a).rotate_right(11);
    (a ^ b ^ c).wrapping_mul(0x27d4_eb2f)
}

#[inline]
pub fn ss_pack_carrier(bits56: u64, trit: u32, idx: u32, key: u32) -> SsCarrier16 {
    let lo = (bits56 as u32) ^ idx.wrapping_mul(2_654_435_761).wrapping_add(0x9e37_79b9);
    let hi = (((bits56 >> 32) as u32)
        ^ idx.wrapping_mul(2_246_822_519).wrapping_add(0x85eb_ca6b))
        & 0x00ff_ffff;
    let parity = (lo ^ hi ^ trit.wrapping_mul(0x5a5)) & 0x7ff;
    let a = lo & SS_PASS_H_MANTISSA;
    let b = (lo >> 23) | ((hi & 0x3fff) << 9);
    let c = (hi >> 14) | ((trit & 3) << 10) | (parity << 12);
    SsCarrier16 {
        w: [
            SS_PASS_H_PREFIX | a,
            SS_PASS_H_PREFIX | b,
            SS_PASS_H_PREFIX | c,
            ss_pass_h_mac32(a, b, c, idx, key),
        ],
    }
}

#[inline]
pub fn ss_valid_carrier(p: SsCarrier16, trit: u32, idx: u32, key: u32) -> bool {
    let a = p.w[0] & SS_PASS_H_MANTISSA;
    let b = p.w[1] & SS_PASS_H_MANTISSA;
    let c = p.w[2] & SS_PASS_H_MANTISSA;
    let lo = a | (b << 23);
    let hi = (b >> 9) | ((c & 1023) << 14);
    let diff = ((p.w[0] & !SS_PASS_H_MANTISSA) ^ SS_PASS_H_PREFIX)
        | ((p.w[1] & !SS_PASS_H_MANTISSA) ^ SS_PASS_H_PREFIX)
        | ((p.w[2] & !SS_PASS_H_MANTISSA) ^ SS_PASS_H_PREFIX)
        | (((c >> 10) & 3) ^ trit)
        | ((c >> 12) ^ ((lo ^ hi ^ trit.wrapping_mul(0x5a5)) & 2047))
        | (p.w[3] ^ ss_pass_h_mac32(a, b, c, idx, key));
    std::hint::black_box(diff) == 0
}

#[inline]
fn ss_extract_carrier(p: SsCarrier16, idx: u32) -> u64 {
    let a = p.w[0] & SS_PASS_H_MANTISSA;
    let b = p.w[1] & SS_PASS_H_MANTISSA;
    let c = p.w[2] & SS_PASS_H_MANTISSA;
    let lo = (a | (b << 23)) ^ idx.wrapping_mul(2_654_435_761).wrapping_add(0x9e37_79b9);
    let hi = ((b >> 9) | ((c & 1023) << 14))
        ^ idx.wrapping_mul(2_246_822_519).wrapping_add(0x85eb_ca6b);
    (lo as u64) | (((hi & 0x00ff_ffff) as u64) << 32)
}

#[inline]
fn ss_load_payload7(slice: &[u8]) -> u64 {
    let mut v = 0u64;
    for (i, &b) in slice.iter().take(7).enumerate() {
        v |= (b as u64) << (8 * i);
    }
    v
}

#[inline]
fn ss_group_count(nbytes: usize) -> usize {
    if nbytes == 0 {
        1
    } else {
        nbytes.div_ceil(7)
    }
}

fn ss_derive_seal_subkeys(key: &[u8; 16], domain: u32) -> ([u64; 4], u32) {
    let mut msg = [0u8; 16];
    msg[0..4].copy_from_slice(&domain.to_le_bytes());
    msg[4..8].copy_from_slice(b"LANE");
    msg[8..16].copy_from_slice(&0x5345_414c_3232_3439u64.to_le_bytes());
    let d01 = siphash24_128(key, &msg);
    msg[4..8].copy_from_slice(b"LAN2");
    let d23 = siphash24_128(key, &msg);
    msg[4..8].copy_from_slice(b"CARR");
    let dc = siphash24_128(key, &msg);
    (
        [
            load_u64_le(&d01[0..8]),
            load_u64_le(&d01[8..16]),
            load_u64_le(&d23[0..8]),
            load_u64_le(&d23[8..16]),
        ],
        u32::from_le_bytes([dc[0], dc[1], dc[2], dc[3]]),
    )
}

#[inline]
fn ss_seal_term(k: &[u64; 4], idx: usize, p: SsCarrier16) -> SsDigest128 {
    let mut sk = [0u8; 16];
    sk[0..8].copy_from_slice(&(k[0] ^ k[2]).to_le_bytes());
    sk[8..16].copy_from_slice(&(k[1] ^ k[3]).to_le_bytes());
    let mut msg = [0u8; 24];
    msg[0..8].copy_from_slice(&(idx as u64).to_le_bytes());
    for (j, &w) in p.w.iter().enumerate() {
        msg[8 + j * 4..12 + j * 4].copy_from_slice(&w.to_le_bytes());
    }
    let out = siphash24_128(&sk, &msg);
    SsDigest128 {
        lo: load_u64_le(&out[0..8]),
        hi: load_u64_le(&out[8..16]),
    }
}

fn ss_seal_make_header(
    k: &[u64; 4],
    carrier_key: u32,
    nbytes: usize,
    domain: u32,
    epoch: u32,
    sum: SsDigest128,
) -> [SsCarrier16; 4] {
    let mut hk = [0u8; 16];
    hk[0..8].copy_from_slice(&(k[0] ^ 0x4845_4144_4552_3031u64).to_le_bytes());
    hk[8..16].copy_from_slice(&(k[3] ^ 0x4845_4144_4552_3032u64).to_le_bytes());
    let mut msg = [0u8; 32];
    msg[0..8].copy_from_slice(&sum.lo.to_le_bytes());
    msg[8..16].copy_from_slice(&sum.hi.to_le_bytes());
    msg[16..24].copy_from_slice(&(nbytes as u64).to_le_bytes());
    let meta = (domain as u64) | ((epoch as u64) << 32);
    msg[24..32].copy_from_slice(&meta.to_le_bytes());
    let tag = siphash24_128(&hk, &msg);
    let t0 = load_u64_le(&tag[0..8]);
    let t1 = load_u64_le(&tag[8..16]);
    let hkey = carrier_key ^ 0x5345_414c;
    let m56 = (1u64 << 56) - 1;
    let bits = [
        ((nbytes as u64) & 0xffff_ffff) | (((domain & 0x00ff_ffff) as u64) << 32),
        ((domain >> 24) as u64) | ((epoch as u64) << 8) | ((t0 & 0xffff) << 40),
        ((t0 >> 16) | (t1 << 48)) & m56,
        t1 >> 8,
    ];
    [
        ss_pack_carrier(bits[0], 2, 0, hkey),
        ss_pack_carrier(bits[1], 2, 1, hkey),
        ss_pack_carrier(bits[2], 2, 2, hkey),
        ss_pack_carrier(bits[3], 2, 3, hkey),
    ]
}

fn ss_header_to_bytes(hdr: &[SsCarrier16; 4]) -> [u8; SS_SEAL_HEADER64_BYTES] {
    let mut out = [0u8; SS_SEAL_HEADER64_BYTES];
    for (j, c) in hdr.iter().enumerate() {
        for (i, &w) in c.w.iter().enumerate() {
            let off = j * 16 + i * 4;
            out[off..off + 4].copy_from_slice(&w.to_le_bytes());
        }
    }
    out
}

pub fn ss_seal_init(data: &[u8], domain: u32, epoch: u32, key: &[u8; 16]) -> SsSealVault {
    let (k, carrier_key) = ss_derive_seal_subkeys(key, domain);
    let count = ss_group_count(data.len());
    let mut particles = Vec::with_capacity(count);
    let mut sum = SsDigest128::default();
    for i in 0..count {
        let off = i * 7;
        let slice = if off < data.len() {
            &data[off..(off + 7).min(data.len())]
        } else {
            &[]
        };
        let c = ss_pack_carrier(ss_load_payload7(slice), 0, i as u32, carrier_key);
        let term = ss_seal_term(&k, i, c);
        sum.lo = sum.lo.wrapping_add(term.lo);
        sum.hi = sum.hi.wrapping_add(term.hi);
        particles.push(c);
    }
    let header = ss_seal_make_header(&k, carrier_key, data.len(), domain, epoch, sum);
    SsSealVault {
        header,
        particles,
        nbytes: data.len(),
        domain,
        epoch,
        carrier_key,
        k,
        sum,
        sip_key: *key,
    }
}

/// O(changed) range commit: updates ONLY carriers intersecting `[offset..offset + data.len())`,
/// updating the additive 128-bit digest via one subtract + one add per modified carrier, and
/// returning a sparse involutory `SsSealPatch` for bit-exact undo/redo.
pub fn ss_seal_commit_range(
    v: &mut SsSealVault,
    from_epoch: u32,
    to_epoch: u32,
    offset: usize,
    data: &[u8],
) -> Result<SsSealPatch, &'static str> {
    if v.epoch != from_epoch {
        return Err("epoch_mismatch");
    }
    if offset.checked_add(data.len()).map_or(true, |end| end > v.nbytes) {
        return Err("range_out_of_bounds");
    }
    let expected_hdr = ss_seal_make_header(&v.k, v.carrier_key, v.nbytes, v.domain, from_epoch, v.sum);
    if !ct_memeq(&ss_header_to_bytes(&v.header), &ss_header_to_bytes(&expected_hdr)) {
        return Err("header_altered");
    }

    let before = v.header;
    let mut entries = Vec::new();
    let mut delta = SsDigest128::default();

    if !data.is_empty() {
        let first = offset / 7;
        let last = (offset + data.len() - 1) / 7;
        for idx in first..=last {
            let old_c = v.particles[idx];
            if !ss_valid_carrier(old_c, 0, idx as u32, v.carrier_key) {
                return Err("carrier_altered");
            }
            let mut pay7 = ss_extract_carrier(old_c, idx as u32).to_le_bytes();
            let grp_start = idx * 7;
            let grp_len = (v.nbytes - grp_start).min(7);
            let lo_b = offset.max(grp_start);
            let hi_b = (offset + data.len()).min(grp_start + grp_len);
            for b in lo_b..hi_b {
                pay7[b - grp_start] = data[b - offset];
            }
            let new_c = ss_pack_carrier(ss_load_payload7(&pay7[..grp_len]), 0, idx as u32, v.carrier_key);
            if new_c != old_c {
                let old_t = ss_seal_term(&v.k, idx, old_c);
                let new_t = ss_seal_term(&v.k, idx, new_c);
                let dlo = new_t.lo.wrapping_sub(old_t.lo);
                let dhi = new_t.hi.wrapping_sub(old_t.hi);
                delta.lo = delta.lo.wrapping_add(dlo);
                delta.hi = delta.hi.wrapping_add(dhi);
                v.particles[idx] = new_c;
                entries.push(SsSealPatchEntry {
                    index: idx as u32,
                    xor_carrier: SsCarrier16 {
                        w: [
                            old_c.w[0] ^ new_c.w[0],
                            old_c.w[1] ^ new_c.w[1],
                            old_c.w[2] ^ new_c.w[2],
                            old_c.w[3] ^ new_c.w[3],
                        ],
                    },
                });
            }
        }
    }

    v.sum.lo = v.sum.lo.wrapping_add(delta.lo);
    v.sum.hi = v.sum.hi.wrapping_add(delta.hi);
    v.epoch = to_epoch;
    v.header = ss_seal_make_header(&v.k, v.carrier_key, v.nbytes, v.domain, to_epoch, v.sum);

    Ok(SsSealPatch {
        before,
        after: v.header,
        entries,
        nbytes: v.nbytes,
        delta,
        domain: v.domain,
        from_epoch,
        to_epoch,
    })
}

/// Applies a sparse patch at `from_epoch` or bit-exact undoes it at `to_epoch`. Fail-closed.
pub fn ss_seal_patch_toggle(v: &mut SsSealVault, p: &SsSealPatch) -> Result<(), &'static str> {
    if v.domain != p.domain || v.nbytes != p.nbytes {
        return Err("patch_shape_mismatch");
    }
    let forward = if v.epoch == p.from_epoch
        && ct_memeq(&ss_header_to_bytes(&v.header), &ss_header_to_bytes(&p.before))
    {
        true
    } else if v.epoch == p.to_epoch
        && ct_memeq(&ss_header_to_bytes(&v.header), &ss_header_to_bytes(&p.after))
    {
        false
    } else {
        return Err("patch_epoch_or_header_mismatch");
    };

    for e in &p.entries {
        let idx = e.index as usize;
        if idx >= v.particles.len() {
            return Err("patch_index_oob");
        }
        let cur = v.particles[idx];
        let next = SsCarrier16 {
            w: [
                cur.w[0] ^ e.xor_carrier.w[0],
                cur.w[1] ^ e.xor_carrier.w[1],
                cur.w[2] ^ e.xor_carrier.w[2],
                cur.w[3] ^ e.xor_carrier.w[3],
            ],
        };
        if !ss_valid_carrier(next, 0, e.index, v.carrier_key) {
            return Err("patch_carrier_altered");
        }
        v.particles[idx] = next;
    }

    if forward {
        v.sum.lo = v.sum.lo.wrapping_add(p.delta.lo);
        v.sum.hi = v.sum.hi.wrapping_add(p.delta.hi);
        v.epoch = p.to_epoch;
        v.header = p.after;
    } else {
        v.sum.lo = v.sum.lo.wrapping_sub(p.delta.lo);
        v.sum.hi = v.sum.hi.wrapping_sub(p.delta.hi);
        v.epoch = p.from_epoch;
        v.header = p.before;
    }
    Ok(())
}

/// Full constant-time audit of every carrier MAC, additive 128-bit digest sum, and 64 B header.
pub fn ss_seal_verify(v: &SsSealVault, expected_epoch: u32) -> bool {
    if v.epoch != expected_epoch {
        return false;
    }
    let mut sum = SsDigest128::default();
    for (idx, &c) in v.particles.iter().enumerate() {
        if !ss_valid_carrier(c, 0, idx as u32, v.carrier_key) {
            return false;
        }
        let t = ss_seal_term(&v.k, idx, c);
        sum.lo = sum.lo.wrapping_add(t.lo);
        sum.hi = sum.hi.wrapping_add(t.hi);
    }
    if sum != v.sum {
        return false;
    }
    let expected = ss_seal_make_header(&v.k, v.carrier_key, v.nbytes, v.domain, expected_epoch, sum);
    ct_memeq(&ss_header_to_bytes(&v.header), &ss_header_to_bytes(&expected))
}

/// Packs the canonical 224 B incremental seal (`64 B` Pass-H header + `160 B` `HWM1-ORACLE`).
pub fn ss_seal_pack_224(v: &SsSealVault) -> [u8; SS_SEAL_224_BYTES] {
    let hdr64 = ss_header_to_bytes(&v.header);
    let mut wr_in = [0u8; 88];
    wr_in[0..64].copy_from_slice(&hdr64);
    wr_in[64..72].copy_from_slice(&v.sum.lo.to_le_bytes());
    wr_in[72..80].copy_from_slice(&v.sum.hi.to_le_bytes());
    wr_in[80..88].copy_from_slice(&(v.nbytes as u64).to_le_bytes());
    let world_root = sha256(&wr_in);
    let dk_chain = dk_chain_advance(&world_root);
    let prev_hash = sha256(&v.domain.to_le_bytes());
    let oracle160 = seal_hwm1_oracle160(
        v.domain,
        v.epoch as u64,
        &dk_chain,
        &prev_hash,
        &world_root,
        &hdr64,
        &v.sip_key,
    );
    let mut out = [0u8; SS_SEAL_224_BYTES];
    out[0..64].copy_from_slice(&hdr64);
    out[64..224].copy_from_slice(&oracle160);
    out
}

/// Fail-closed verification of a 224 B incremental scene-pack seal against raw payload bytes.
pub fn ss_seal_verify_224(
    seal224: &[u8],
    payload: &[u8],
    domain: u32,
    expected_epoch: u32,
    key: &[u8; 16],
) -> SsSeal224VerifyResult {
    if seal224.len() != SS_SEAL_224_BYTES {
        return SsSeal224VerifyResult {
            ok: false,
            status: VerifyStatus::NonconformingPeer,
            reason: "seal224_length_mismatch",
            seal_bytes: seal224.len(),
            epoch: 0,
            nbytes: payload.len(),
            digest_hex: String::new(),
        };
    }
    let vault = ss_seal_init(payload, domain, expected_epoch, key);
    let expected = ss_seal_pack_224(&vault);
    let oracle_res = verify_hwm1_oracle160(&seal224[64..224], &seal224[0..64], key);
    let hkey = vault.carrier_key ^ 0x5345_414c;
    let mut hdr_ok = true;
    for j in 0..4 {
        let mut w = [0u32; 4];
        for i in 0..4 {
            let off = j * 16 + i * 4;
            w[i] = u32::from_le_bytes([seal224[off], seal224[off + 1], seal224[off + 2], seal224[off + 3]]);
        }
        if !ss_valid_carrier(SsCarrier16 { w }, 2, j as u32, hkey) {
            hdr_ok = false;
        }
    }
    let mut sum_bytes = [0u8; 16];
    sum_bytes[0..8].copy_from_slice(&vault.sum.lo.to_le_bytes());
    sum_bytes[8..16].copy_from_slice(&vault.sum.hi.to_le_bytes());
    let digest_hex = hex_encode(&sum_bytes);

    if !hdr_ok || !oracle_res.ok || !ct_memeq(seal224, &expected) {
        return SsSeal224VerifyResult {
            ok: false,
            status: VerifyStatus::Altered,
            reason: if !hdr_ok {
                "seal224_header_carrier_altered"
            } else if !oracle_res.ok {
                oracle_res.reason
            } else {
                "seal224_payload_or_envelope_mismatch"
            },
            seal_bytes: seal224.len(),
            epoch: expected_epoch,
            nbytes: payload.len(),
            digest_hex,
        };
    }
    SsSeal224VerifyResult {
        ok: true,
        status: VerifyStatus::Verified,
        reason: "ok",
        seal_bytes: seal224.len(),
        epoch: expected_epoch,
        nbytes: payload.len(),
        digest_hex,
    }
}
