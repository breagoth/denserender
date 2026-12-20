#ifndef denserender_r6_kernels_h
#define denserender_r6_kernels_h

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* exact 4-axis coprime good-thomas tensor-product dft (zero inter-stage twiddles).
 * in_re_im and out_re_im are interleaved (re, im) pairs of length axes[0]*axes[1]*axes[2]*axes[3].
 * returns 0 on success, non-zero on invalid axes or allocation failure. */
int c95_good_thomas_dft_4axes_f64(const int axes[4],
                                  const double *in_re_im,
                                  double *out_re_im,
                                  uint64_t *out_real_muls);

/* deterministic release 6 good-thomas + catalytic lemma 2.1/3.2-3.4 verification.
 * returns 0 iff all checks pass below 1e-12 error. */
int c95_good_thomas_dft_verify(double *out_max_err, uint64_t *out_real_muls);

/* lemma 2.1 shift-averaged multi-scale grid entropy gain g_{s,2s}(x) = h_s(x) - h_{2s}(x). */
double c95_entropy_stratification_scale_gain(const double *pts,
                                             const double *masses,
                                             uint32_t n,
                                             double scale_s);

/* deterministic release 6 entropy-rate stratification + single-patch dtn verification.
 * returns 0 iff all checks pass and negative controls are refused. */
int c95_entropy_stratification_verify(double *out_scale_gain, double *out_var_gain);

#ifdef __cplusplus
}
#endif

#endif
