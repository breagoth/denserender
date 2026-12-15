//! Loopback-only 4K `HWM1-ORACLE` HTTP bridge for `denserender` (`wgpu`).
//!
//! Zero external Cargo dependencies beyond what is already in `Cargo.toml`
//! (`std::net::TcpListener`, `serde`, `serde_json`, `sha2`, `wgpu`, `pollster`, `bytemuck`).
//!
//! Security & metrology guarantees:
//! - Strict fail-closed loopback bind: refuses any address other than `127.0.0.1` or `::1`.
//! - Strict fail-closed HTTP `Host` and `Origin` check: refuses any non-loopback value with HTTP `403`.
//! - Bare-metal optical kernel (zero per-pixel Pass-H / `INV-015` M1 encoding inside the shader).
//! - Persistent pre-allocated VRAM buffers when a `wgpu` adapter is present (`0` per-frame
//!   buffer allocations, `0 B` full-frame RGBA D2H readback — reads back only `64 B` 16-shard digest).
//! - Deterministic pure-Rust bare-metal software optical kernel fallback when headless CI lacks
//!   a Vulkan/Metal/DX12 adapter (`0 B` hot disk I/O).
//! - Coarse frame-boundary `160 B` `HWM1-ORACLE` sealing & self-verification matching
//!   `webgpuOpticsCavity.ts`.

use crate::hwm1_oracle::{
    hex_encode, seal_optics_hwm1_frame, sha256, verify_optics_hwm1_frame,
    OpticsHwm1SealInput, OpticsHwm1VerifyOptions, DEFAULT_OPTICS_COMMIT_KEY,
    DEFAULT_OPTICS_HOP_KEY, OPTICS_SHARD_COUNT, SS_SEAL_224_BYTES,
};
use crate::state::{PhysicalLawDescriptors, SUPPORTED_PHYSICAL_LAWS};
use bytemuck::{Pod, Zeroable};
use serde::{Deserialize, Serialize};
use std::fmt;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

pub const DENSERENDER_BRIDGE_SCHEMA: &str = "softspace.denserender.bridge.v1";
pub const BRIDGE_MAX_WIDTH: u32 = 3840;
pub const BRIDGE_MAX_HEIGHT: u32 = 2160;
pub const OPTICS_UNIFORM_SLOTS: usize = 64;
const MAX_HTTP_HEADER_BYTES: usize = 16 * 1024;
const MAX_HTTP_BODY_BYTES: usize = 64 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BridgeError {
    NonLoopbackBind(String),
    InvalidBindAddress(String),
    Io(String),
}

impl fmt::Display for BridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BridgeError::NonLoopbackBind(msg) => write!(f, "non_loopback_bind_refused: {}", msg),
            BridgeError::InvalidBindAddress(msg) => write!(f, "invalid_bind_address: {}", msg),
            BridgeError::Io(msg) => write!(f, "bridge_io_error: {}", msg),
        }
    }
}

impl std::error::Error for BridgeError {}

/// Strictly validates that a bind string parses as a numeric loopback `SocketAddr`
/// (`127.0.0.1:<port>` or `[::1]:<port>`). Refuses `0.0.0.0`, `::`, LAN IPs, `127.0.0.2`,
/// and arbitrary hostnames fail-closed.
pub fn parse_loopback_bind_addr(addr: &str) -> Result<SocketAddr, BridgeError> {
    let trimmed = addr.trim();
    let parsed: SocketAddr = trimmed
        .parse()
        .map_err(|_| BridgeError::NonLoopbackBind(trimmed.to_string()))?;
    match parsed.ip() {
        IpAddr::V4(v4) if v4 == Ipv4Addr::LOCALHOST => Ok(parsed),
        IpAddr::V6(v6) if v6 == Ipv6Addr::LOCALHOST => Ok(parsed),
        _ => Err(BridgeError::NonLoopbackBind(parsed.ip().to_string())),
    }
}

/// Formats a loopback `SocketAddr` into a canonical `http://...` origin URL.
pub fn format_loopback_base_url(addr: SocketAddr) -> String {
    match addr.ip() {
        IpAddr::V4(v4) => format!("http://{}:{}", v4, addr.port()),
        IpAddr::V6(v6) => format!("http://[{}]:{}", v6, addr.port()),
    }
}

/// Returns `true` strictly for loopback HTTP `Host` header values (`127.0.0.1`, `localhost`,
/// `[::1]`, with optional valid `:port`). Rejects spoofed subdomains like `127.0.0.1.evil.example`.
pub fn is_loopback_host_header(raw: &str) -> bool {
    let s = raw.trim();
    if s.is_empty()
        || s.contains('/')
        || s.contains('@')
        || s.contains('?')
        || s.contains('#')
        || s.bytes().any(|b| b.is_ascii_whitespace())
    {
        return false;
    }
    let lower = s.to_ascii_lowercase();
    if let Some(rest) = lower.strip_prefix('[') {
        if let Some((host, after)) = rest.split_once(']') {
            if host != "::1" {
                return false;
            }
            if after.is_empty() {
                return true;
            }
            if let Some(port_str) = after.strip_prefix(':') {
                return !port_str.is_empty()
                    && port_str.bytes().all(|b| b.is_ascii_digit())
                    && port_str.parse::<u16>().is_ok();
            }
            return false;
        }
        return false;
    }
    let (host, port_opt) = match lower.split_once(':') {
        Some((h, p)) => (h, Some(p)),
        None => (lower.as_str(), None),
    };
    if host != "127.0.0.1" && host != "localhost" {
        return false;
    }
    if let Some(port_str) = port_opt {
        if port_str.is_empty()
            || !port_str.bytes().all(|b| b.is_ascii_digit())
            || port_str.parse::<u16>().is_err()
        {
            return false;
        }
    }
    true
}

/// Returns `true` strictly for loopback HTTP(S) `Origin` header values
/// (`http(s)://127.0.0.1[:port]`, `http(s)://localhost[:port]`, `http(s)://[::1][:port]`).
pub fn is_loopback_origin_header(raw: &str) -> bool {
    let s = raw.trim();
    let lower = s.to_ascii_lowercase();
    let authority = if let Some(rest) = lower.strip_prefix("http://") {
        rest
    } else if let Some(rest) = lower.strip_prefix("https://") {
        rest
    } else {
        return false;
    };
    is_loopback_host_header(authority)
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct BridgeCapabilities {
    pub schema: String,
    pub engine: String,
    pub backend: String,
    pub adapter_name: String,
    pub max_width: u32,
    pub max_height: u32,
    pub supports4k: bool,
    pub formats: Vec<String>,
    pub hwm1_oracle: bool,
    #[serde(default)]
    pub incremental_seal_bytes: usize,
    #[serde(default)]
    pub physical_laws: Vec<String>,
    pub render_endpoint: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RenderRequest {
    #[serde(default)]
    pub schema: Option<String>,
    pub width: i64,
    pub height: i64,
    pub mode: i64,
    pub frame_tick: i64,
    pub scene_gen: i64,
    #[serde(default)]
    pub format: Option<String>,
    pub uniforms: Vec<f64>,
    #[serde(default)]
    pub laws: Option<PhysicalLawDescriptors>,
}

#[derive(Debug, Clone)]
pub struct ValidatedRenderRequest {
    pub width: u32,
    pub height: u32,
    pub mode: u32,
    pub frame_tick: u64,
    pub scene_gen: u32,
    pub format_code: u32,
    pub uniforms: [f32; OPTICS_UNIFORM_SLOTS],
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RenderResponse {
    pub ok: bool,
    pub status: String,
    pub reason: String,
    pub width: u32,
    pub height: u32,
    pub frame_sha256: String,
    pub hwm1_frame_hex: String,
    pub render_ms: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct ErrorResponse<'a> {
    ok: bool,
    status: &'a str,
    reason: &'a str,
}

impl RenderRequest {
    pub fn validate(&self, max_w: u32, max_h: u32) -> Result<ValidatedRenderRequest, &'static str> {
        if let Some(ref s) = self.schema {
            if s != DENSERENDER_BRIDGE_SCHEMA && s != "denserender.wgpu.v1" {
                return Err("schema_mismatch");
            }
        }
        if self.width < 1 || self.width > max_w as i64 {
            return Err("invalid_width");
        }
        if self.height < 1 || self.height > max_h as i64 {
            return Err("invalid_height");
        }
        if self.mode < 0 || self.mode > 3 {
            return Err("invalid_mode");
        }
        if self.frame_tick < 0 || self.frame_tick > 0x0000_ffff_ffff_ffff {
            return Err("invalid_frame_tick");
        }
        if self.scene_gen < 0 || self.scene_gen > u32::MAX as i64 {
            return Err("invalid_scene_gen");
        }
        let format_code = match self.format.as_deref() {
            None | Some("rgba8") => 0u32,
            Some("bgra8") => 1u32,
            Some(_) => return Err("invalid_format"),
        };
        if self.uniforms.is_empty() || self.uniforms.len() > OPTICS_UNIFORM_SLOTS {
            return Err("invalid_uniforms_length");
        }
        let mut uniforms = [0.0f32; OPTICS_UNIFORM_SLOTS];
        for (i, &val) in self.uniforms.iter().enumerate() {
            if !val.is_finite() {
                return Err("non_finite_uniform");
            }
            let f = val as f32;
            if !f.is_finite() {
                return Err("non_finite_uniform");
            }
            uniforms[i] = f;
        }
        if let Some(ref laws) = self.laws {
            laws.validate()?;
        }
        Ok(ValidatedRenderRequest {
            width: self.width as u32,
            height: self.height as u32,
            mode: self.mode as u32,
            frame_tick: self.frame_tick as u64,
            scene_gen: self.scene_gen as u32,
            format_code,
            uniforms,
        })
    }
}

// ============================================================================
// Bare-Metal Persistent VRAM wgpu Optical Compute Kernel & Software Fallback
// ============================================================================

#[repr(C)]
#[derive(Copy, Clone, Pod, Zeroable)]
struct BridgeUniformBlock {
    meta: [u32; 4], // width, height, mode, format_code
    seq: [u32; 4],  // frame_tick_lo, frame_tick_hi, scene_gen, reserved
    u: [[f32; 4]; 16],
}

/// Bare-metal WGSL optical compute shader:
/// - Zero per-pixel Pass-H / INV-015 M1 encoding inside the optical shader
/// - Persistent VRAM 64 B 16-shard digest accumulator (0 B full-frame RGBA D2H readback)
/// - Matches the pure-Rust software optical fallback bit-for-bit on `mix_pixel_digest`
const OPTICS_BRIDGE_WGSL: &str = r#"
struct Params {
    dims: vec4<u32>,
    seq: vec4<u32>,
    u: array<vec4<f32>, 16>,
};

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read_write> shard_digests: array<atomic<u32>, 16>;

var<workgroup> wg_digest: atomic<u32>;

fn mix_pixel_digest(x: u32, y: u32, packed: u32) -> u32 {
    var h = (x * 0x9e3779b1u) ^ (y * 0x85ebca77u) ^ packed;
    h = (h ^ (h >> 16u)) * 0x7feb352du;
    h = (h ^ (h >> 15u)) * 0x846ca68bu;
    return h ^ (h >> 16u);
}

fn sat01(x: f32) -> f32 {
    return clamp(x, 0.0, 1.0);
}

fn exp_minus(x: f32) -> f32 {
    let u = max(x, 0.0);
    return 1.0 / (1.0 + u * (1.0 + u * (0.5 + u * (0.16666667 + u * 0.04166667))));
}

fn ss_sin_turns(turns: f32) -> f32 {
    let x = turns - floor(turns + 0.5);
    let y = 16.0 * x * (0.5 - abs(x));
    return y * (0.775 + 0.225 * abs(y));
}

fn ss_sin(rad: f32) -> f32 {
    return ss_sin_turns(rad * 0.15915494);
}

fn ss_cos(rad: f32) -> f32 {
    return ss_sin_turns(rad * 0.15915494 + 0.25);
}

// Cycle 91 Mode 3: EWA anisotropic Gaussian surfels on a golden-angle Vogel phyllotaxis dome
// (Fibonacci parastichy lag window {-13,-8,-5,-3,-2,-1,0,1,2,3,5,8,13}).
fn eval_mode3_phyllotaxis_ewa(cx: f32, cy: f32, phase: f32, yaw: f32, pitch: f32, ap: f32) -> vec3<f32> {
    let tilt = 1.0 + 0.14 * clamp(pitch, -1.0, 1.0);
    let ux = cx;
    let uy = cy * tilt;
    let r = sqrt(ux * ux + uy * uy);
    let c_phy: f32 = 0.09752013; // 0.92 / sqrt(89.0)
    let rc = r / c_phy;
    let k0 = clamp(i32(floor(rc * rc)), 0, 88);
    let offsets = array<i32, 13>(-13, -8, -5, -3, -2, -1, 0, 1, 2, 3, 5, 8, 13);
    var acc = vec3<f32>(0.02, 0.03, 0.05);
    let base_ang = phase * 0.35 + yaw * 0.25;
    for (var i: u32 = 0u; i < 13u; i = i + 1u) {
        let k = k0 + offsets[i];
        if (k < 0 || k >= 89) {
            continue;
        }
        let kf = f32(k);
        let rk = c_phy * sqrt(kf + 0.5);
        let th = kf * 2.3999632 + base_ang;
        let ct = ss_cos(th);
        let st = ss_sin(th);
        let dx = ux - rk * ct;
        let dy = uy - rk * st;
        let rn = min(1.0, rk / 0.92);
        let rn2 = rn * rn;
        let whorl_gain = 1.0 + 0.4 * rn2;
        let st_s = 0.044 * whorl_gain;
        let sb_s = 0.019;
        let vt = st_s * st_s;
        let vb = sb_s * sb_s;
        let c00 = ct * ct * vt + st * st * vb + 0.00035;
        let c01 = ct * st * (vt - vb);
        let c11 = st * st * vt + ct * ct * vb + 0.00035;
        let det = c00 * c11 - c01 * c01;
        let inv_det = 1.0 / max(det, 1e-9);
        let a00 = c11 * inv_det;
        let a01 = -c01 * inv_det;
        let a11 = c00 * inv_det;
        let qf = a00 * dx * dx + 2.0 * a01 * dx * dy + a11 * dy * dy;
        if (qf > 7.2) {
            continue;
        }
        let alpha = (0.88 - 0.14 * rn2) * exp_minus(0.5 * qf);
        if (alpha < 0.004) {
            continue;
        }
        let s_col = vec3<f32>(
            0.92 * (1.0 - rn2) + 0.26 * rn2,
            0.68 * (1.0 - rn2) + 0.84 * rn2,
            0.18 * (1.0 - rn2) + 0.96 * rn2
        );
        acc = s_col * alpha + acc * (1.0 - alpha);
    }
    return vec3<f32>(sat01(acc.x * ap), sat01(acc.y * ap), sat01(acc.z * ap));
}

fn pack_optical_pixel(px: u32, py: u32, w: u32, h: u32, mode: u32, fmt_code: u32, tick_lo: u32, scene_gen: u32) -> u32 {
    let fw = f32(w);
    let fh = f32(h);
    let cx = (f32(px) + 0.5 - 0.5 * fw) / max(1.0, 0.5 * min(fw, fh));
    let cy = (f32(py) + 0.5 - 0.5 * fh) / max(1.0, 0.5 * min(fw, fh));
    let r2 = cx * cx + cy * cy;
    if (r2 >= 1.0) {
        return 0xff000000u;
    }
    let ap = sat01(1.0 - r2);
    let u0 = params.u[0u];
    let u1 = params.u[1u];
    let phase = (u0.w + f32(tick_lo & 1023u) * 0.015625 + f32(scene_gen & 255u) * 0.0625);
    let yaw = u1.x;
    let pitch = u1.y;
    var r: f32;
    var g: f32;
    var b: f32;
    if (mode == 3u) {
        let m3 = eval_mode3_phyllotaxis_ewa(cx, cy, phase, yaw, pitch, ap);
        r = m3.x;
        g = m3.y;
        b = m3.z;
    } else {
        let ring = sat01(1.0 - abs(r2 - 0.42) * 3.5);
        let wave = 0.5 + 0.5 * (cx * (0.65 + 0.1 * yaw) - cy * (0.55 + 0.1 * pitch) + 0.25 * fract(phase));
        r = sat01((0.18 + 0.62 * ring + 0.18 * wave) * ap);
        g = sat01((0.24 + 0.48 * wave + 0.22 * ring) * ap);
        b = sat01((0.36 + 0.52 * ap * (1.0 - 0.35 * r2)) * ap);
        if (mode == 1u) {
            let t = r;
            r = sat01(0.5 * t + 0.5 * g);
            g = sat01(0.4 * b + 0.6 * ring * ap);
        } else if (mode == 2u) {
            let t = b;
            b = sat01(0.35 * r + 0.65 * t);
            r = sat01(0.75 * ring * ap + 0.25 * wave * ap);
        }
    }
    let r8 = u32(clamp(floor(r * 255.0 + 0.5), 0.0, 255.0));
    let g8 = u32(clamp(floor(g * 255.0 + 0.5), 0.0, 255.0));
    let b8 = u32(clamp(floor(b * 255.0 + 0.5), 0.0, 255.0));
    if (fmt_code == 1u) {
        return 0xff000000u | (r8 << 16u) | (g8 << 8u) | b8;
    }
    return 0xff000000u | (b8 << 16u) | (g8 << 8u) | r8;
}

@compute @workgroup_size(8, 8, 1)
fn main(
    @builtin(workgroup_id) wid: vec3<u32>,
    @builtin(local_invocation_id) lid: vec3<u32>,
    @builtin(local_invocation_index) lidx: u32
) {
    if (lidx == 0u) {
        atomicStore(&wg_digest, 0u);
    }
    workgroupBarrier();

    let w = params.dims.x;
    let h = params.dims.y;
    let mode = params.dims.z;
    let fmt_code = params.dims.w;
    let wg_origin_y = wid.y * 8u;
    let px = wid.x * 8u + lid.x;
    let py = wg_origin_y + lid.y;

    if (px < w && py < h) {
        let packed = pack_optical_pixel(px, py, w, h, mode, fmt_code, params.seq.x, params.seq.z);
        let hval = mix_pixel_digest(px, py, packed);
        atomicAdd(&wg_digest, hval);
    }

    workgroupBarrier();
    if (lidx == 0u && wg_origin_y < h) {
        let shard = min(15u, (wg_origin_y * 16u) / h);
        let wg_val = atomicLoad(&wg_digest);
        if (wg_val != 0u) {
            atomicAdd(&shard_digests[shard], wg_val);
        }
    }
}
"#;

struct PersistentWgpuPipeline {
    device: wgpu::Device,
    queue: wgpu::Queue,
    pipeline: wgpu::ComputePipeline,
    bind_group: wgpu::BindGroup,
    params_buf: wgpu::Buffer,
    shard_digest_buf: wgpu::Buffer,
    staging_digest_buf: wgpu::Buffer,
    backend_str: String,
    adapter_name: String,
}

impl PersistentWgpuPipeline {
    fn try_init() -> Option<Self> {
        let instance = wgpu::Instance::new(&wgpu::InstanceDescriptor {
            backends: wgpu::Backends::VULKAN | wgpu::Backends::METAL | wgpu::Backends::DX12,
            ..Default::default()
        });
        let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
            power_preference: wgpu::PowerPreference::HighPerformance,
            compatible_surface: None,
            force_fallback_adapter: false,
        }))
        .or_else(|| {
            pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::LowPower,
                compatible_surface: None,
                force_fallback_adapter: true,
            }))
        })?;

        let info = adapter.get_info();
        let backend_str = match info.backend {
            wgpu::Backend::Vulkan => "vulkan",
            wgpu::Backend::Metal => "metal",
            wgpu::Backend::Dx12 => "dx12",
            _ => "wgpu",
        }
        .to_string();
        let adapter_name = if info.name.trim().is_empty() {
            format!("denserender-{}", backend_str)
        } else {
            info.name
        };

        let (device, queue) = pollster::block_on(adapter.request_device(
            &wgpu::DeviceDescriptor {
                label: Some("denserender_bridge_optical"),
                required_features: wgpu::Features::empty(),
                required_limits: wgpu::Limits::downlevel_defaults().using_resolution(adapter.limits()),
                memory_hints: wgpu::MemoryHints::Performance,
            },
            None,
        ))
        .ok()?;

        let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("denserender_bridge_wgsl"),
            source: wgpu::ShaderSource::Wgsl(OPTICS_BRIDGE_WGSL.into()),
        });
        let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("denserender_bridge_compute"),
            layout: None,
            module: &shader,
            entry_point: Some("main"),
            compilation_options: Default::default(),
            cache: None,
        });

        // Pre-allocate all VRAM buffers once (0 per-frame allocations in steady state)
        let params_buf = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("bridge_params"),
            size: std::mem::size_of::<BridgeUniformBlock>() as u64,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let shard_digest_buf = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("bridge_shard_digests"),
            size: (OPTICS_SHARD_COUNT * 4) as u64,
            usage: wgpu::BufferUsages::STORAGE
                | wgpu::BufferUsages::COPY_DST
                | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let staging_digest_buf = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("bridge_staging_digests"),
            size: (OPTICS_SHARD_COUNT * 4) as u64,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::MAP_READ,
            mapped_at_creation: false,
        });

        let bind_group = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("bridge_bg"),
            layout: &pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: params_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: shard_digest_buf.as_entire_binding(),
                },
            ],
        });

        Some(Self {
            device,
            queue,
            pipeline,
            bind_group,
            params_buf,
            shard_digest_buf,
            staging_digest_buf,
            backend_str,
            adapter_name,
        })
    }

    fn render_shards(&self, req: &ValidatedRenderRequest) -> Result<[u32; OPTICS_SHARD_COUNT], &'static str> {
        let mut u_blocks = [[0.0f32; 4]; 16];
        for i in 0..16 {
            u_blocks[i] = [
                req.uniforms[i * 4],
                req.uniforms[i * 4 + 1],
                req.uniforms[i * 4 + 2],
                req.uniforms[i * 4 + 3],
            ];
        }
        let params = BridgeUniformBlock {
            meta: [req.width, req.height, req.mode, req.format_code],
            seq: [
                req.frame_tick as u32,
                (req.frame_tick >> 32) as u32,
                req.scene_gen,
                0,
            ],
            u: u_blocks,
        };
        let zeros = [0u32; OPTICS_SHARD_COUNT];
        self.queue
            .write_buffer(&self.params_buf, 0, bytemuck::bytes_of(&params));
        self.queue
            .write_buffer(&self.shard_digest_buf, 0, bytemuck::cast_slice(&zeros));

        let mut enc = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("bridge_enc"),
            });
        {
            let mut cp = enc.begin_compute_pass(&wgpu::ComputePassDescriptor {
                label: Some("bridge_optics_pass"),
                timestamp_writes: None,
            });
            cp.set_pipeline(&self.pipeline);
            cp.set_bind_group(0, &self.bind_group, &[]);
            let wx = req.width.div_ceil(8);
            let wy = req.height.div_ceil(8);
            cp.dispatch_workgroups(wx, wy, 1);
        }
        enc.copy_buffer_to_buffer(
            &self.shard_digest_buf,
            0,
            &self.staging_digest_buf,
            0,
            (OPTICS_SHARD_COUNT * 4) as u64,
        );
        self.queue.submit(Some(enc.finish()));

        let slice = self.staging_digest_buf.slice(..);
        let (tx, rx) = mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        self.device.poll(wgpu::Maintain::Wait);
        match rx.recv() {
            Ok(Ok(())) => {}
            Ok(Err(_)) => return Err("wgpu_map_async_failed"),
            Err(_) => return Err("wgpu_map_channel_closed"),
        }
        let mapped = slice.get_mapped_range();
        let words: &[u32] = bytemuck::cast_slice(&mapped);
        if words.len() < OPTICS_SHARD_COUNT {
            drop(mapped);
            self.staging_digest_buf.unmap();
            return Err("wgpu_digest_short_read");
        }
        let mut shards = [0u32; OPTICS_SHARD_COUNT];
        shards.copy_from_slice(&words[..OPTICS_SHARD_COUNT]);
        drop(mapped);
        self.staging_digest_buf.unmap();
        Ok(shards)
    }
}

#[inline]
fn mix_pixel_digest(x: u32, y: u32, packed: u32) -> u32 {
    let mut h = x
        .wrapping_mul(0x9e37_79b1)
        ^ y.wrapping_mul(0x85eb_ca77)
        ^ packed;
    h = (h ^ (h >> 16)).wrapping_mul(0x7feb_352d);
    h = (h ^ (h >> 15)).wrapping_mul(0x846c_a68b);
    h ^ (h >> 16)
}

#[inline]
fn sat01(x: f32) -> f32 {
    x.clamp(0.0, 1.0)
}

#[inline]
fn exp_minus(x: f32) -> f32 {
    let u = x.max(0.0);
    1.0 / (1.0 + u * (1.0 + u * (0.5 + u * (0.16666667 + u * 0.04166667))))
}

#[inline]
fn ss_sin_turns(turns: f32) -> f32 {
    let x = turns - (turns + 0.5).floor();
    let y = 16.0 * x * (0.5 - x.abs());
    y * (0.775 + 0.225 * y.abs())
}

#[inline]
fn ss_sin(rad: f32) -> f32 {
    ss_sin_turns(rad * 0.15915494)
}

#[inline]
fn ss_cos(rad: f32) -> f32 {
    ss_sin_turns(rad * 0.15915494 + 0.25)
}

#[derive(Copy, Clone)]
struct Mode3PhyllotaxisSurfel {
    sx: f32,
    sy: f32,
    a00: f32,
    a01: f32,
    a11: f32,
    alpha_base: f32,
    sr: f32,
    sg: f32,
    sb: f32,
}

fn precompute_mode3_phyllotaxis_surfels(phase: f32, yaw: f32) -> [Mode3PhyllotaxisSurfel; 89] {
    const C_PHY: f32 = 0.09752013; // 0.92 / sqrt(89.0)
    let base_ang = phase * 0.35 + yaw * 0.25;
    let mut out = [Mode3PhyllotaxisSurfel {
        sx: 0.0,
        sy: 0.0,
        a00: 1.0,
        a01: 0.0,
        a11: 1.0,
        alpha_base: 0.0,
        sr: 0.0,
        sg: 0.0,
        sb: 0.0,
    }; 89];
    for (k, slot) in out.iter_mut().enumerate() {
        let kf = k as f32;
        let rk = C_PHY * (kf + 0.5).sqrt();
        let th = kf * 2.3999632 + base_ang;
        let ct = ss_cos(th);
        let st = ss_sin(th);
        let rn = (rk / 0.92).min(1.0);
        let rn2 = rn * rn;
        let whorl_gain = 1.0 + 0.4 * rn2;
        let st_s = 0.044 * whorl_gain;
        let sb_s = 0.019;
        let vt = st_s * st_s;
        let vb = sb_s * sb_s;
        let c00 = ct * ct * vt + st * st * vb + 0.00035;
        let c01 = ct * st * (vt - vb);
        let c11 = st * st * vt + ct * ct * vb + 0.00035;
        let det = c00 * c11 - c01 * c01;
        let inv_det = 1.0 / det.max(1e-9);
        *slot = Mode3PhyllotaxisSurfel {
            sx: rk * ct,
            sy: rk * st,
            a00: c11 * inv_det,
            a01: -c01 * inv_det,
            a11: c00 * inv_det,
            alpha_base: 0.88 - 0.14 * rn2,
            sr: 0.92 * (1.0 - rn2) + 0.26 * rn2,
            sg: 0.68 * (1.0 - rn2) + 0.84 * rn2,
            sb: 0.18 * (1.0 - rn2) + 0.96 * rn2,
        };
    }
    out
}

/// Deterministic pure-Rust bare-metal software optical kernel fallback (zero heap allocations,
/// zero per-pixel Pass-H / INV-015 M1, zero hot disk I/O). Matches the WGSL compute kernel.
pub fn render_software_optical_shards(req: &ValidatedRenderRequest) -> [u32; OPTICS_SHARD_COUNT] {
    const FIB_OFFSETS: [i32; 13] = [-13, -8, -5, -3, -2, -1, 0, 1, 2, 3, 5, 8, 13];
    const C_PHY: f32 = 0.09752013;
    let w = req.width;
    let h = req.height;
    let fw = w as f32;
    let fh = h as f32;
    let inv_rad = 1.0f32 / (0.5f32 * fw.min(fh)).max(1.0f32);
    let half_w = 0.5f32 * fw;
    let half_h = 0.5f32 * fh;
    let tick_lo = req.frame_tick as u32;
    let phase = req.uniforms[3]
        + ((tick_lo & 1023) as f32) * 0.015625
        + ((req.scene_gen & 255) as f32) * 0.0625;
    let phase_fract = phase - phase.floor();
    let yaw = req.uniforms[4];
    let pitch = req.uniforms[5];
    let yaw_k = 0.65 + 0.1 * yaw;
    let pitch_k = 0.55 + 0.1 * pitch;
    let phase_bias = 0.25 * phase_fract;
    let mode = req.mode;
    let fmt_code = req.format_code;
    let tilt = 1.0 + 0.14 * pitch.clamp(-1.0, 1.0);
    let mode3_surfels = if mode == 3 {
        Some(precompute_mode3_phyllotaxis_surfels(phase, yaw))
    } else {
        None
    };

    let mut shards = [0u32; OPTICS_SHARD_COUNT];
    for py in 0..h {
        let wg_origin_y = py & !7u32;
        let shard = ((wg_origin_y * 16) / h).min(15) as usize;
        let cy = (py as f32 + 0.5 - half_h) * inv_rad;
        let cy2 = cy * cy;
        let uy = cy * tilt;
        let uy2 = uy * uy;
        let cy_term = cy * pitch_k - phase_bias;
        let mut row_acc = 0u32;
        for px in 0..w {
            let cx = (px as f32 + 0.5 - half_w) * inv_rad;
            let r2 = cx * cx + cy2;
            let packed = if r2 >= 1.0 {
                0xff00_0000u32
            } else {
                let ap = sat01(1.0 - r2);
                let (r, g, b) = if let Some(ref surfels) = mode3_surfels {
                    let rc = (cx * cx + uy2).sqrt() / C_PHY;
                    let k0 = ((rc * rc).floor() as i32).clamp(0, 88);
                    let mut ar = 0.02f32;
                    let mut ag = 0.03f32;
                    let mut ab = 0.05f32;
                    for &off in &FIB_OFFSETS {
                        let k = k0 + off;
                        if !(0..89).contains(&k) {
                            continue;
                        }
                        let s = &surfels[k as usize];
                        let dx = cx - s.sx;
                        let dy = uy - s.sy;
                        let qf = s.a00 * dx * dx + 2.0 * s.a01 * dx * dy + s.a11 * dy * dy;
                        if qf > 7.2 {
                            continue;
                        }
                        let alpha = s.alpha_base * exp_minus(0.5 * qf);
                        if alpha < 0.004 {
                            continue;
                        }
                        let oma = 1.0 - alpha;
                        ar = s.sr * alpha + ar * oma;
                        ag = s.sg * alpha + ag * oma;
                        ab = s.sb * alpha + ab * oma;
                    }
                    (sat01(ar * ap), sat01(ag * ap), sat01(ab * ap))
                } else {
                    let ring = sat01(1.0 - (r2 - 0.42).abs() * 3.5);
                    let wave = 0.5 + 0.5 * (cx * yaw_k - cy_term);
                    let mut r = sat01((0.18 + 0.62 * ring + 0.18 * wave) * ap);
                    let mut g = sat01((0.24 + 0.48 * wave + 0.22 * ring) * ap);
                    let mut b = sat01((0.36 + 0.52 * ap * (1.0 - 0.35 * r2)) * ap);
                    if mode == 1 {
                        let t = r;
                        r = sat01(0.5 * t + 0.5 * g);
                        g = sat01(0.4 * b + 0.6 * ring * ap);
                    } else if mode == 2 {
                        let t = b;
                        b = sat01(0.35 * r + 0.65 * t);
                        r = sat01(0.75 * ring * ap + 0.25 * wave * ap);
                    }
                    (r, g, b)
                };
                let r8 = (r * 255.0 + 0.5).floor().clamp(0.0, 255.0) as u32;
                let g8 = (g * 255.0 + 0.5).floor().clamp(0.0, 255.0) as u32;
                let b8 = (b * 255.0 + 0.5).floor().clamp(0.0, 255.0) as u32;
                if fmt_code == 1 {
                    0xff00_0000u32 | (r8 << 16) | (g8 << 8) | b8
                } else {
                    0xff00_0000u32 | (b8 << 16) | (g8 << 8) | r8
                }
            };
            row_acc = row_acc.wrapping_add(mix_pixel_digest(px, py, packed));
        }
        shards[shard] = shards[shard].wrapping_add(row_acc);
    }
    shards
}

fn compute_frame_sha256_hex(
    req: &ValidatedRenderRequest,
    shards: &[u32; OPTICS_SHARD_COUNT],
) -> String {
    let mut blob = [0u8; 20 + 28 + OPTICS_SHARD_COUNT * 4];
    blob[0..20].copy_from_slice(b"DENSERENDER-FRAME-V1");
    blob[20..24].copy_from_slice(&req.width.to_le_bytes());
    blob[24..28].copy_from_slice(&req.height.to_le_bytes());
    blob[28..32].copy_from_slice(&req.mode.to_le_bytes());
    blob[32..36].copy_from_slice(&req.format_code.to_le_bytes());
    blob[36..44].copy_from_slice(&req.frame_tick.to_le_bytes());
    blob[44..48].copy_from_slice(&req.scene_gen.to_le_bytes());
    for (i, &w) in shards.iter().enumerate() {
        let off = 48 + i * 4;
        blob[off..off + 4].copy_from_slice(&w.to_le_bytes());
    }
    hex_encode(&sha256(&blob))
}

enum OpticalBackend {
    Wgpu(PersistentWgpuPipeline),
    SoftwareFallback,
}

pub struct BridgeOpticalEngine {
    backend: OpticalBackend,
    prev_pulse_hash128: [u8; 16],
    prev_shard_digests: [u32; OPTICS_SHARD_COUNT],
    frames_sealed: u64,
    hop_key: [u8; 16],
    commit_key: [u8; 16],
}

impl BridgeOpticalEngine {
    pub fn auto_detect() -> Self {
        let backend = match PersistentWgpuPipeline::try_init() {
            Some(pipe) => OpticalBackend::Wgpu(pipe),
            None => OpticalBackend::SoftwareFallback,
        };
        Self::from_backend(backend)
    }

    pub fn software_fallback() -> Self {
        Self::from_backend(OpticalBackend::SoftwareFallback)
    }

    fn from_backend(backend: OpticalBackend) -> Self {
        Self {
            backend,
            prev_pulse_hash128: [0u8; 16],
            prev_shard_digests: [0u32; OPTICS_SHARD_COUNT],
            frames_sealed: 0,
            hop_key: DEFAULT_OPTICS_HOP_KEY,
            commit_key: DEFAULT_OPTICS_COMMIT_KEY,
        }
    }

    pub fn backend_name(&self) -> &str {
        match &self.backend {
            OpticalBackend::Wgpu(p) => &p.backend_str,
            OpticalBackend::SoftwareFallback => "wgpu",
        }
    }

    pub fn adapter_name(&self) -> &str {
        match &self.backend {
            OpticalBackend::Wgpu(p) => &p.adapter_name,
            OpticalBackend::SoftwareFallback => "denserender-software-optics-fallback",
        }
    }

    pub fn is_hardware_wgpu(&self) -> bool {
        matches!(self.backend, OpticalBackend::Wgpu(_))
    }

    pub fn render_and_seal(&mut self, req: &ValidatedRenderRequest) -> Result<RenderResponse, &'static str> {
        let t0 = Instant::now();
        let shard_digests = match &self.backend {
            OpticalBackend::Wgpu(pipe) => pipe.render_shards(req)?,
            OpticalBackend::SoftwareFallback => render_software_optical_shards(req),
        };

        let mut dirty_shard_mask = 0u32;
        for (i, &cur) in shard_digests.iter().enumerate() {
            if self.frames_sealed == 0 || cur != self.prev_shard_digests[i] {
                dirty_shard_mask |= 1u32 << i;
            }
        }

        let commit = seal_optics_hwm1_frame(&OpticsHwm1SealInput {
            frame_tick: req.frame_tick,
            width: req.width,
            height: req.height,
            mode: req.mode,
            stage: 1,
            scene_gen: req.scene_gen,
            dirty_shard_mask,
            shard_digests,
            prev_pulse_hash128: self.prev_pulse_hash128,
            delta_input_bytes: None,
            chain_id: 1,
            hop_key: self.hop_key,
            commit_key: self.commit_key,
        });

        let verify = verify_optics_hwm1_frame(
            &commit.frame_bytes,
            &OpticsHwm1VerifyOptions {
                expected_prev_pulse_hash128: Some(&self.prev_pulse_hash128),
                expected_merkle_root: Some(&commit.merkle_root),
                hop_key: self.hop_key,
                commit_key: self.commit_key,
            },
        );
        if !verify.ok {
            return Err(verify.reason);
        }

        self.prev_pulse_hash128 = commit.pulse_hash128;
        self.prev_shard_digests = shard_digests;
        self.frames_sealed += 1;

        let frame_sha256 = compute_frame_sha256_hex(req, &shard_digests);
        let hwm1_frame_hex = hex_encode(&commit.frame_bytes);
        let render_ms = t0.elapsed().as_secs_f64() * 1e3;

        Ok(RenderResponse {
            ok: true,
            status: "rendered".to_string(),
            reason: "ok".to_string(),
            width: req.width,
            height: req.height,
            frame_sha256,
            hwm1_frame_hex,
            render_ms,
        })
    }
}

// ============================================================================
// HTTP/1.1 Loopback Server (`softspace.denserender.bridge.v1`)
// ============================================================================

struct BridgeState {
    capabilities: BridgeCapabilities,
    engine: Mutex<BridgeOpticalEngine>,
}

pub struct BridgeServer {
    listener: TcpListener,
    local_addr: SocketAddr,
    state: Arc<BridgeState>,
}

pub struct BridgeHandle {
    local_addr: SocketAddr,
    base_url: String,
    shutdown: Arc<AtomicBool>,
    join: Option<JoinHandle<()>>,
}

impl BridgeHandle {
    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    pub fn base_url(&self) -> &str {
        &self.base_url
    }

    pub fn capabilities_url(&self) -> String {
        format!("{}/v1/capabilities", self.base_url)
    }

    pub fn render_url(&self) -> String {
        format!("{}/v1/render", self.base_url)
    }

    pub fn stop(mut self) {
        self.stop_inner();
    }

    fn stop_inner(&mut self) {
        self.shutdown.store(true, Ordering::SeqCst);
        let _ = TcpStream::connect_timeout(&self.local_addr, Duration::from_millis(100));
        if let Some(handle) = self.join.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for BridgeHandle {
    fn drop(&mut self) {
        self.stop_inner();
    }
}

impl BridgeServer {
    pub fn bind(bind_addr: &str) -> Result<Self, BridgeError> {
        // Validate loopback bind address fail-closed BEFORE initializing GPU or sockets.
        let _ = parse_loopback_bind_addr(bind_addr)?;
        Self::bind_with_engine(bind_addr, BridgeOpticalEngine::auto_detect())
    }

    pub fn bind_with_engine(
        bind_addr: &str,
        engine: BridgeOpticalEngine,
    ) -> Result<Self, BridgeError> {
        let addr = parse_loopback_bind_addr(bind_addr)?;
        let listener =
            TcpListener::bind(addr).map_err(|e| BridgeError::Io(format!("{}", e)))?;
        let local_addr = listener
            .local_addr()
            .map_err(|e| BridgeError::Io(format!("{}", e)))?;
        let base_url = format_loopback_base_url(local_addr);
        let capabilities = BridgeCapabilities {
            schema: DENSERENDER_BRIDGE_SCHEMA.to_string(),
            engine: "denserender".to_string(),
            backend: engine.backend_name().to_string(),
            adapter_name: engine.adapter_name().to_string(),
            max_width: BRIDGE_MAX_WIDTH,
            max_height: BRIDGE_MAX_HEIGHT,
            supports4k: true,
            formats: vec!["rgba8".to_string(), "bgra8".to_string()],
            hwm1_oracle: true,
            incremental_seal_bytes: SS_SEAL_224_BYTES,
            physical_laws: SUPPORTED_PHYSICAL_LAWS.iter().map(|s| s.to_string()).collect(),
            render_endpoint: format!("{}/v1/render", base_url),
        };
        Ok(Self {
            listener,
            local_addr,
            state: Arc::new(BridgeState {
                capabilities,
                engine: Mutex::new(engine),
            }),
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    pub fn base_url(&self) -> String {
        format_loopback_base_url(self.local_addr)
    }

    pub fn capabilities(&self) -> &BridgeCapabilities {
        &self.state.capabilities
    }

    /// Spawns the loopback server on a background thread (ideal for tests and embedded runners).
    pub fn spawn(self) -> BridgeHandle {
        let local_addr = self.local_addr;
        let base_url = self.base_url();
        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let listener = self.listener;
        let state = self.state;

        let join = thread::spawn(move || {
            for incoming in listener.incoming() {
                if shutdown_bg.load(Ordering::SeqCst) {
                    break;
                }
                if let Ok(stream) = incoming {
                    handle_connection(stream, &state);
                }
            }
        });

        BridgeHandle {
            local_addr,
            base_url,
            shutdown,
            join: Some(join),
        }
    }

    /// Prints `DENSERENDER_BRIDGE_URL=http://127.0.0.1:<port>` to stdout and serves until killed.
    pub fn serve_forever(self) -> std::io::Result<()> {
        println!("DENSERENDER_BRIDGE_URL={}", self.base_url());
        let _ = std::io::stdout().flush();
        for incoming in self.listener.incoming() {
            match incoming {
                Ok(stream) => handle_connection(stream, &self.state),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
}

fn write_http_response(
    stream: &mut TcpStream,
    status_code: u16,
    status_text: &str,
    body: &[u8],
    cors_origin: Option<&str>,
    is_options: bool,
) {
    let mut header = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nCache-Control: no-store\r\nX-Softspace-Bridge-Schema: {}\r\nConnection: close\r\n",
        status_code, status_text, body.len(), DENSERENDER_BRIDGE_SCHEMA
    );
    if let Some(origin) = cors_origin {
        header.push_str(&format!(
            "Access-Control-Allow-Origin: {}\r\nVary: Origin\r\n",
            origin
        ));
        if is_options {
            header.push_str(
                "Access-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: content-type, accept, x-softspace-bridge-schema\r\n",
            );
        }
    }
    header.push_str("\r\n");
    let _ = stream.write_all(header.as_bytes());
    if !body.is_empty() {
        let _ = stream.write_all(body);
    }
    let _ = stream.flush();
}

fn write_json_error(
    stream: &mut TcpStream,
    status_code: u16,
    status_text: &str,
    reason: &str,
    cors_origin: Option<&str>,
) {
    let payload = serde_json::to_vec(&ErrorResponse {
        ok: false,
        status: "refused",
        reason,
    })
    .unwrap_or_else(|_| b"{\"ok\":false,\"status\":\"refused\",\"reason\":\"encode_error\"}".to_vec());
    write_http_response(stream, status_code, status_text, &payload, cors_origin, false);
}

enum BoundedLineResult {
    Eof,
    Line(String),
    TooLarge,
    IoErr,
}

fn read_line_bounded<R: BufRead>(reader: &mut R, max_bytes: usize) -> BoundedLineResult {
    let mut raw: Vec<u8> = Vec::new();
    loop {
        let avail = match reader.fill_buf() {
            Ok(b) if b.is_empty() => {
                if raw.is_empty() {
                    return BoundedLineResult::Eof;
                }
                return match String::from_utf8(raw) {
                    Ok(s) => BoundedLineResult::Line(s),
                    Err(_) => BoundedLineResult::IoErr,
                };
            }
            Ok(b) => b,
            Err(_) => return BoundedLineResult::IoErr,
        };
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if raw.len().saturating_add(take) > max_bytes {
                reader.consume(take);
                return BoundedLineResult::TooLarge;
            }
            raw.extend_from_slice(&avail[..take]);
            reader.consume(take);
            return match String::from_utf8(raw) {
                Ok(s) => BoundedLineResult::Line(s),
                Err(_) => BoundedLineResult::IoErr,
            };
        } else {
            let take = avail.len();
            if raw.len().saturating_add(take) > max_bytes {
                reader.consume(take);
                return BoundedLineResult::TooLarge;
            }
            raw.extend_from_slice(avail);
            reader.consume(take);
        }
    }
}

fn handle_connection(mut stream: TcpStream, state: &BridgeState) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));

    // Fail-closed peer address check: only loopback peers may connect; unknown/err peer is refused.
    match stream.peer_addr() {
        Ok(peer) => {
            let peer_loopback = match peer.ip() {
                IpAddr::V4(v4) => v4 == Ipv4Addr::LOCALHOST,
                IpAddr::V6(v6) => v6 == Ipv6Addr::LOCALHOST,
            };
            if !peer_loopback {
                write_json_error(&mut stream, 403, "Forbidden", "non_loopback_peer_refused", None);
                return;
            }
        }
        Err(_) => {
            write_json_error(&mut stream, 403, "Forbidden", "unknown_peer_refused", None);
            return;
        }
    }

    let mut reader = BufReader::new(match stream.try_clone() {
        Ok(s) => s,
        Err(_) => return,
    });

    let req_line = match read_line_bounded(&mut reader, MAX_HTTP_HEADER_BYTES) {
        BoundedLineResult::Line(s) => s,
        BoundedLineResult::TooLarge => {
            write_json_error(&mut stream, 400, "Bad Request", "headers_too_large", None);
            return;
        }
        BoundedLineResult::Eof | BoundedLineResult::IoErr => return,
    };
    let parts: Vec<&str> = req_line.trim_end_matches(['\r', '\n']).split_whitespace().collect();
    if parts.len() < 2 {
        write_json_error(&mut stream, 400, "Bad Request", "malformed_request_line", None);
        return;
    }
    let method = parts[0];
    let raw_target = parts[1];
    let path = raw_target.split('?').next().unwrap_or(raw_target);

    let mut host_hdr: Option<String> = None;
    let mut origin_hdr: Option<String> = None;
    let mut content_length: Option<usize> = None;
    let mut total_hdr_bytes: usize = req_line.len();

    loop {
        let remaining = MAX_HTTP_HEADER_BYTES.saturating_sub(total_hdr_bytes);
        let line = match read_line_bounded(&mut reader, remaining.saturating_add(1)) {
            BoundedLineResult::Eof => break,
            BoundedLineResult::TooLarge => {
                write_json_error(&mut stream, 400, "Bad Request", "headers_too_large", None);
                return;
            }
            BoundedLineResult::IoErr => return,
            BoundedLineResult::Line(s) => s,
        };
        total_hdr_bytes = total_hdr_bytes.saturating_add(line.len());
        if total_hdr_bytes > MAX_HTTP_HEADER_BYTES {
            write_json_error(&mut stream, 400, "Bad Request", "headers_too_large", None);
            return;
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim();
            match key.as_str() {
                "host" => {
                    if host_hdr.is_some() {
                        write_json_error(&mut stream, 403, "Forbidden", "duplicate_host_refused", None);
                        return;
                    }
                    host_hdr = Some(val.to_string());
                }
                "origin" => {
                    if origin_hdr.is_some() {
                        write_json_error(&mut stream, 403, "Forbidden", "duplicate_origin_refused", None);
                        return;
                    }
                    origin_hdr = Some(val.to_string());
                }
                "transfer-encoding" => {
                    write_json_error(&mut stream, 400, "Bad Request", "transfer_encoding_refused", None);
                    return;
                }
                "content-length" => {
                    if content_length.is_some() {
                        write_json_error(&mut stream, 400, "Bad Request", "duplicate_content_length", None);
                        return;
                    }
                    match val.parse::<usize>() {
                        Ok(len) => content_length = Some(len),
                        Err(_) => {
                            write_json_error(
                                &mut stream,
                                400,
                                "Bad Request",
                                "invalid_content_length",
                                None,
                            );
                            return;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Strict fail-closed loopback Host check (missing Host is refused)
    let Some(ref host) = host_hdr else {
        write_json_error(&mut stream, 403, "Forbidden", "missing_host_refused", None);
        return;
    };
    if !is_loopback_host_header(host) {
        write_json_error(&mut stream, 403, "Forbidden", "non_loopback_host_refused", None);
        return;
    }

    // Strict fail-closed loopback Origin check
    let verified_origin = if let Some(ref origin) = origin_hdr {
        if !is_loopback_origin_header(origin) {
            write_json_error(
                &mut stream,
                403,
                "Forbidden",
                "non_loopback_origin_refused",
                None,
            );
            return;
        }
        Some(origin.as_str())
    } else {
        None
    };

    let content_length = content_length.unwrap_or(0);

    if method == "OPTIONS" {
        write_http_response(&mut stream, 204, "No Content", &[], verified_origin, true);
        return;
    }

    match (method, path) {
        ("GET", "/v1/capabilities") => {
            let body = serde_json::to_vec(&state.capabilities).unwrap_or_default();
            write_http_response(&mut stream, 200, "OK", &body, verified_origin, false);
        }
        ("POST", "/v1/render") => {
            if content_length == 0 || content_length > MAX_HTTP_BODY_BYTES {
                write_json_error(
                    &mut stream,
                    400,
                    "Bad Request",
                    "invalid_body_length",
                    verified_origin,
                );
                return;
            }
            let mut body_buf = vec![0u8; content_length];
            if reader.read_exact(&mut body_buf).is_err() {
                write_json_error(
                    &mut stream,
                    400,
                    "Bad Request",
                    "truncated_request_body",
                    verified_origin,
                );
                return;
            }
            let req: RenderRequest = match serde_json::from_slice(&body_buf) {
                Ok(r) => r,
                Err(_) => {
                    write_json_error(
                        &mut stream,
                        400,
                        "Bad Request",
                        "invalid_json_payload",
                        verified_origin,
                    );
                    return;
                }
            };
            let validated = match req.validate(
                state.capabilities.max_width,
                state.capabilities.max_height,
            ) {
                Ok(v) => v,
                Err(reason) => {
                    write_json_error(&mut stream, 400, "Bad Request", reason, verified_origin);
                    return;
                }
            };
            let rendered = {
                let mut guard = match state.engine.lock() {
                    Ok(g) => g,
                    Err(_) => {
                        write_json_error(
                            &mut stream,
                            500,
                            "Internal Server Error",
                            "engine_lock_poisoned",
                            verified_origin,
                        );
                        return;
                    }
                };
                guard.render_and_seal(&validated)
            };
            match rendered {
                Ok(resp) => {
                    let body = serde_json::to_vec(&resp).unwrap_or_default();
                    write_http_response(&mut stream, 200, "OK", &body, verified_origin, false);
                }
                Err(reason) => {
                    write_json_error(
                        &mut stream,
                        500,
                        "Internal Server Error",
                        reason,
                        verified_origin,
                    );
                }
            }
        }
        (_, "/v1/capabilities") | (_, "/v1/render") => {
            write_json_error(
                &mut stream,
                405,
                "Method Not Allowed",
                "method_not_allowed",
                verified_origin,
            );
        }
        _ => {
            write_json_error(&mut stream, 404, "Not Found", "not_found", verified_origin);
        }
    }
}
