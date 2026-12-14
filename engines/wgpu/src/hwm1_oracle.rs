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
