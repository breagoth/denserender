//! native c11 ffi bindings for release 6 kernels:
//! - good-thomas coprime-axis tensor-product dft (c95_good_thomas_dft)
//! - lemma 2.1 shift-averaged multi-scale entropy stratification (c95_entropy_stratification)

#[derive(Debug, Clone, Copy)]
pub struct R6VerifyReport {
    pub dft_max_err: f64,
    pub dft_real_muls: u64,
    pub entropy_scale_gain: f64,
    pub nebulabrot_var_gain: f64,
}

extern "C" {
    fn c95_good_thomas_dft_4axes_f64(
        axes: *const i32,
        in_re_im: *const f64,
        out_re_im: *mut f64,
        out_real_muls: *mut u64,
    ) -> i32;

    fn c95_good_thomas_dft_verify(
        out_max_err: *mut f64,
        out_real_muls: *mut u64,
    ) -> i32;

    fn c95_entropy_stratification_scale_gain(
        pts: *const f64,
        masses: *const f64,
        n: u32,
        scale_s: f64,
    ) -> f64;

    fn c95_entropy_stratification_verify(
        out_scale_gain: *mut f64,
        out_var_gain: *mut f64,
    ) -> i32;
}

pub fn good_thomas_dft_4axes(
    axes: [i32; 4],
    in_re_im: &[f64],
) -> Result<(Vec<f64>, u64), &'static str> {
    let n = axes
        .iter()
        .try_fold(1usize, |acc, &a| if a > 0 { acc.checked_mul(a as usize) } else { None })
        .ok_or("invalid_good_thomas_axes")?;
    if in_re_im.len() != n * 2 {
        return Err("invalid_good_thomas_input_len");
    }
    let mut out = vec![0.0f64; n * 2];
    let mut rmuls = 0u64;
    let rc = unsafe {
        c95_good_thomas_dft_4axes_f64(
            axes.as_ptr(),
            in_re_im.as_ptr(),
            out.as_mut_ptr(),
            &mut rmuls,
        )
    };
    if rc != 0 {
        return Err("good_thomas_dft_failed");
    }
    Ok((out, rmuls))
}

pub fn entropy_scale_gain(pts: &[f64], masses: &[f64], scale_s: f64) -> Result<f64, &'static str> {
    if pts.is_empty() || pts.len() != masses.len() || !(scale_s > 0.0) {
        return Err("invalid_entropy_stratification_input");
    }
    let g = unsafe {
        c95_entropy_stratification_scale_gain(
            pts.as_ptr(),
            masses.as_ptr(),
            pts.len() as u32,
            scale_s,
        )
    };
    if !g.is_finite() || g < -1e-12 || g > 1.0 + 1e-12 {
        return Err("entropy_scale_gain_out_of_bounds");
    }
    Ok(g)
}

pub fn verify_r6_kernels() -> Result<R6VerifyReport, &'static str> {
    let mut dft_max_err = 0.0f64;
    let mut dft_real_muls = 0u64;
    let rc_dft = unsafe { c95_good_thomas_dft_verify(&mut dft_max_err, &mut dft_real_muls) };
    if rc_dft != 0 {
        return Err("r6_good_thomas_dft_verify_failed");
    }
    let mut entropy_scale_gain = 0.0f64;
    let mut nebulabrot_var_gain = 0.0f64;
    let rc_ent = unsafe {
        c95_entropy_stratification_verify(&mut entropy_scale_gain, &mut nebulabrot_var_gain)
    };
    if rc_ent != 0 {
        return Err("r6_entropy_stratification_verify_failed");
    }
    Ok(R6VerifyReport {
        dft_max_err,
        dft_real_muls,
        entropy_scale_gain,
        nebulabrot_var_gain,
    })
}
