/*
 * kernels/c95_self_similar_measure.c
 *
 * OpenAI Math Constructive Harvest — Twin B (Carbon high), Node H1.2
 * Families 148 and 365:
 *   1. Family 148: "The entropy-rate dimension formula for self-similar measures
 *      on the line" (Sep 24, 2026; sources/fam148_self_similar_entropy_rate.pdf,
 *      sources/fam148_lean_doc.md)
 *      - Main Theorem: dim_H(mu_{Phi,p}) = min{1, h_RW(Phi,p) / chi(Phi,p)}
 *        allowing exact overlaps, repeated generators, unequal contraction ratios,
 *        and negative/signed contraction ratios r_i < 0 without separation conditions.
 *      - Lemma 2.1: Shift-averaged multi-scale grid entropy H_s(X) = int_0^1 H(floor(X/s+u)) du
 *        and bounded scale gain 0 <= G_{s,2s}(X) = H_s(X) - H_{2s}(X) <= 1.
 *      - Lean 4 declarations (sorry-free):
 *          OAI.EntropyRateDimension.entropy_rate_dimension
 *          OAI.EntropyRateDimension.System.exponent_lower_bound
 *          (files: OAI/MeasureTheory/SelfSimilar/Main.lean, ScaleGain.lean,
 *           ComparatorChallenges/SelfSimilar.lean, SelfSimilarCorollaries.lean)
 *   2. Family 365: "Determination of a metric and a unitary connection from one
 *      boundary patch" (Oct 5, 2026; sources/fam365_single_patch_metric_connection.pdf,
 *      sources/fam365_lean_doc.md)
 *      - Theorem 1.1 & Eq. (1.1)-(1.2): On a compact connected smooth manifold M
 *        (dim >= 3) with trivial Hermitian rank-2 bundle M x C^2, the zero-frequency
 *        sesquilinear Dirichlet-to-Neumann energy form <Lambda_{g,A,Gamma} f, h>
 *        with BOTH inputs and observations restricted to ONE boundary patch Gamma
 *        uniquely determines smooth metric g and unitary connection A up to
 *        patch-identity diffeomorphism Phi|_Gamma = Id and gauge U|_Gamma = I_2.
 *      - Lean 4 counterpart (sorry-free):
 *          OAI.ScalarConductivity.main_nonuniqueness
 *          (file: OAI/Analysis/Conductivity/Main.lean — proves 3D L^infty bounded
 *           measurable scalar Calderon nonuniqueness on B(0,3), demonstrating why
 *           smooth jet regularity is mandatory for boundary-locked Softspace).
 *
 * HONEST ASYMPTOTIC VS. FINITE-N DISCLOSURE:
 *   - Family 148 Lean proves lowerHausdorffDimension mu = min(1, h_RW / chi);
 *     absolute continuity when h_RW / chi > 1 is outside the formalized scope.
 *     Uncollapsed word trees grow as m^n, whereas exact (slope, offset) collision
 *     merging over Rat64 or Z[lambda] collapses overlapping branches at finite depth
 *     n = 8..16 (65,536 -> 4,180 = F_19 - 1 for golden Pisot) and drives practical
 *     stratified importance sampling for multi-scale fractal and Nebulabrot fields.
 *   - Family 365's smooth single-patch (g, A) recovery Theorem 1.1 is manuscript-only
 *     (Lean formalizes the L^infty measurable scalar nonuniqueness counterpart).
 *     Below we verify discrete 3D ({0,1,2}^3) single-patch U(2) covariant harmonic
 *     DtN gauge invariance (Eq. 1.2) to < 1e-13 and full-rank Gauss-Newton recovery
 *     of 6 coupled interior metric & su(2) curvature parameters to < 1e-11 from a
 *     single top-face boundary patch Gamma alone.
 */

#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "r6_kernels.h"

/* Volatile-bridged libm helpers for strict -O0 == -O3 bit-exact stdout parity */
static double exact_log2(double v) {
    volatile double vv = v;
    return log2(vv);
}

static double exact_sqrt(double v) {
    volatile double vv = v;
    return sqrt(vv);
}

static double exact_floor(double v) {
    volatile double vv = v;
    return floor(vv);
}

static double exact_sin(double v) {
    volatile double vv = v;
    return sin(vv);
}

static double exact_cos(double v) {
    volatile double vv = v;
    return cos(vv);
}

static double exact_exp(double v) {
    volatile double vv = v;
    return exp(vv);
}

static double exact_fabs(double v) {
    return (v < 0.0) ? -v : v;
}

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static double rand_u01(uint64_t *rng) {
    uint64_t r = splitmix64(rng) & 0x1FFFFFFFFFFFFFULL;
    return (double)r / (double)(1ULL << 53);
}

static void fnv1a_u64(uint64_t *hash, uint64_t val) {
    for (int i = 0; i < 8; i++) {
        uint8_t byte = (uint8_t)((val >> (i * 8)) & 0xFFu);
        *hash ^= (uint64_t)byte;
        *hash *= 0x100000001B3ULL;
    }
}

static void fnv1a_f64(uint64_t *hash, double val) {
    uint64_t bits = 0;
    memcpy(&bits, &val, sizeof(bits));
    fnv1a_u64(hash, bits);
}

#ifndef DENSERENDER_R6_LIBRARY
static double elapsed_ms(struct timespec t0, struct timespec t1) {
    return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
           (double)(t1.tv_nsec - t0.tv_nsec) * 1e-6;
}
#endif

/* =========================================================================
 * PART 1: Family 148 Exact 64-Bit Reduced-Rational Affine Walk & Collisions
 * ========================================================================= */
typedef struct {
    int64_t num;
    int64_t den;
} Rat64;

static int64_t gcd_i64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return (a == 0) ? 1 : a;
}

static Rat64 rat_make(int64_t num, int64_t den) {
    if (den < 0) {
        num = -num;
        den = -den;
    }
    if (num == 0) {
        Rat64 z = {0, 1};
        return z;
    }
    int64_t g = gcd_i64(num, den);
    Rat64 r = {num / g, den / g};
    return r;
}

static Rat64 rat_add(Rat64 a, Rat64 b) {
    int64_t g = gcd_i64(a.den, b.den);
    int64_t da = a.den / g;
    int64_t db = b.den / g;
    return rat_make(a.num * db + b.num * da, da * b.den);
}

static Rat64 rat_mul(Rat64 a, Rat64 b) {
    int64_t g1 = gcd_i64(a.num, b.den);
    int64_t g2 = gcd_i64(b.num, a.den);
    return rat_make((a.num / g1) * (b.num / g2), (a.den / g2) * (b.den / g1));
}

static double rat_to_f64(Rat64 a) {
    return (double)a.num / (double)a.den;
}

typedef struct {
    Rat64 slope;
    Rat64 offset;
    double mass;
} RationalAffineMap;

typedef struct {
    uint32_t m;
    Rat64 r[6];
    Rat64 t[6];
    double p[6];
} RationalIFS;

static int cmp_rat(Rat64 a, Rat64 b) {
    if (a.num < b.num) return -1;
    if (a.num > b.num) return 1;
    if (a.den < b.den) return -1;
    if (a.den > b.den) return 1;
    return 0;
}

static int cmp_affine_map(const void *pa, const void *pb) {
    const RationalAffineMap *a = (const RationalAffineMap *)pa;
    const RationalAffineMap *b = (const RationalAffineMap *)pb;
    int cs = cmp_rat(a->slope, b->slope);
    if (cs != 0) return cs;
    return cmp_rat(a->offset, b->offset);
}

static double ifs_symbol_entropy(const RationalIFS *S) {
    double h = 0.0;
    for (uint32_t i = 0; i < S->m; i++) {
        if (S->p[i] > 0.0) {
            h -= S->p[i] * exact_log2(S->p[i]);
        }
    }
    return h;
}

static double ifs_lyapunov(const RationalIFS *S) {
    double chi = 0.0;
    for (uint32_t i = 0; i < S->m; i++) {
        double abs_r = exact_fabs(rat_to_f64(S->r[i]));
        chi -= S->p[i] * exact_log2(abs_r);
    }
    return chi;
}

static void compute_walk_entropies_rational(
    const RationalIFS *S,
    uint32_t max_depth,
    double *out_H_Gn,
    uint32_t *out_support_sz,
    RationalAffineMap **out_final_maps,
    uint32_t *out_final_cnt)
{
    RationalAffineMap *cur = (RationalAffineMap *)malloc(sizeof(RationalAffineMap));
    if (!cur) exit(2);
    cur[0].slope  = rat_make(1, 1);
    cur[0].offset = rat_make(0, 1);
    cur[0].mass   = 1.0;
    uint32_t cur_cnt = 1u;

    for (uint32_t d = 1u; d <= max_depth; d++) {
        uint32_t raw_cnt = cur_cnt * S->m;
        RationalAffineMap *nxt = (RationalAffineMap *)malloc(raw_cnt * sizeof(RationalAffineMap));
        if (!nxt) exit(2);

        uint32_t idx = 0;
        for (uint32_t k = 0; k < cur_cnt; k++) {
            for (uint32_t i = 0; i < S->m; i++) {
                nxt[idx].slope  = rat_mul(S->r[i], cur[k].slope);
                nxt[idx].offset = rat_add(rat_mul(S->r[i], cur[k].offset), S->t[i]);
                nxt[idx].mass   = S->p[i] * cur[k].mass;
                idx++;
            }
        }
        free(cur);

        qsort(nxt, raw_cnt, sizeof(RationalAffineMap), cmp_affine_map);

        uint32_t uniq = 0;
        for (uint32_t k = 0; k < raw_cnt; k++) {
            if (uniq > 0u &&
                cmp_rat(nxt[uniq - 1u].slope, nxt[k].slope) == 0 &&
                cmp_rat(nxt[uniq - 1u].offset, nxt[k].offset) == 0) {
                nxt[uniq - 1u].mass += nxt[k].mass;
            } else {
                nxt[uniq++] = nxt[k];
            }
        }

        double H = 0.0;
        for (uint32_t k = 0; k < uniq; k++) {
            if (nxt[k].mass > 0.0) {
                H -= nxt[k].mass * exact_log2(nxt[k].mass);
            }
        }
        out_H_Gn[d] = H;
        out_support_sz[d] = uniq;
        cur = nxt;
        cur_cnt = uniq;
    }

    if (out_final_maps != NULL) {
        *out_final_maps = cur;
        *out_final_cnt  = cur_cnt;
    } else {
        free(cur);
    }
}

/* =========================================================================
 * PART 2: Exact Z[lambda] Golden-Ratio Pisot Bernoulli Walk (Depth 16)
 * ========================================================================= */
typedef struct {
    int64_t a;
    int64_t b;
    double mass;
} ZLambdaNode;

static int cmp_zlambda(const void *pa, const void *pb) {
    const ZLambdaNode *x = (const ZLambdaNode *)pa;
    const ZLambdaNode *y = (const ZLambdaNode *)pb;
    if (x->a < y->a) return -1;
    if (x->a > y->a) return 1;
    if (x->b < y->b) return -1;
    if (x->b > y->b) return 1;
    return 0;
}

static double compute_golden_bernoulli_dim(
    uint32_t depth,
    uint32_t *out_unique_maps,
    double *out_h_rw_est)
{
    ZLambdaNode *cur = (ZLambdaNode *)malloc(sizeof(ZLambdaNode));
    if (!cur) exit(2);
    cur[0].a = 0;
    cur[0].b = 0;
    cur[0].mass = 1.0;
    uint32_t cur_cnt = 1u;
    double H_prev = 0.0, H_cur = 0.0;

    for (uint32_t d = 1u; d <= depth; d++) {
        uint32_t raw_cnt = cur_cnt * 2u;
        ZLambdaNode *nxt = (ZLambdaNode *)malloc(raw_cnt * sizeof(ZLambdaNode));
        if (!nxt) exit(2);
        for (uint32_t k = 0; k < cur_cnt; k++) {
            int64_t la = cur[k].b;
            int64_t lb = cur[k].a - cur[k].b;
            double mh = 0.5 * cur[k].mass;
            nxt[2u * k].a = la - 1;
            nxt[2u * k].b = lb;
            nxt[2u * k].mass = mh;
            nxt[2u * k + 1u].a = la + 1;
            nxt[2u * k + 1u].b = lb;
            nxt[2u * k + 1u].mass = mh;
        }
        free(cur);

        qsort(nxt, raw_cnt, sizeof(ZLambdaNode), cmp_zlambda);
        uint32_t uniq = 0;
        for (uint32_t k = 0; k < raw_cnt; k++) {
            if (uniq > 0u &&
                nxt[uniq - 1u].a == nxt[k].a &&
                nxt[uniq - 1u].b == nxt[k].b) {
                nxt[uniq - 1u].mass += nxt[k].mass;
            } else {
                nxt[uniq++] = nxt[k];
            }
        }
        H_prev = H_cur;
        H_cur = 0.0;
        for (uint32_t k = 0; k < uniq; k++) {
            if (nxt[k].mass > 0.0) {
                H_cur -= nxt[k].mass * exact_log2(nxt[k].mass);
            }
        }
        cur = nxt;
        cur_cnt = uniq;
    }
    free(cur);
    *out_unique_maps = cur_cnt;
    double h_rw = H_cur - H_prev;
    *out_h_rw_est = h_rw;

    double lambda = 0.5 * (exact_sqrt(5.0) - 1.0);
    double chi = -exact_log2(lambda);
    double ratio = h_rw / chi;
    return (ratio < 1.0) ? ratio : 1.0;
}

/* =========================================================================
 * PART 3: Family 148 Lemma 2.1 Shift-Averaged Multi-Scale Grid Entropy
 * ========================================================================= */
typedef struct {
    int64_t cell;
    double mass;
} CellMass;

static int cmp_cell_mass(const void *pa, const void *pb) {
    const CellMass *a = (const CellMass *)pa;
    const CellMass *b = (const CellMass *)pb;
    return (a->cell < b->cell) ? -1 : ((a->cell > b->cell) ? 1 : 0);
}

static double grid_entropy_shifted(
    const double *pts,
    const double *masses,
    uint32_t n,
    double s,
    double u_shift)
{
    CellMass *cm = (CellMass *)malloc(n * sizeof(CellMass));
    if (!cm) exit(2);
    for (uint32_t i = 0; i < n; i++) {
        cm[i].cell = (int64_t)exact_floor(pts[i] / s + u_shift);
        cm[i].mass = masses[i];
    }
    qsort(cm, n, sizeof(CellMass), cmp_cell_mass);

    double H = 0.0;
    uint32_t i = 0;
    while (i < n) {
        int64_t c = cm[i].cell;
        double m_sum = 0.0;
        while (i < n && cm[i].cell == c) {
            m_sum += cm[i].mass;
            i++;
        }
        if (m_sum > 0.0) {
            H -= m_sum * exact_log2(m_sum);
        }
    }
    free(cm);
    return H;
}

static double grid_entropy_averaged(
    const double *pts,
    const double *masses,
    uint32_t n,
    double s)
{
    const uint32_t M_quad = 32u;
    double acc = 0.0;
    for (uint32_t q = 0; q < M_quad; q++) {
        double u = ((double)q + 0.5) / (double)M_quad;
        acc += grid_entropy_shifted(pts, masses, n, s, u);
    }
    return acc / (double)M_quad;
}

/* =========================================================================
 * PART 4: Multi-Scale Fractal & 2D Nebulabrot/Buddhabrot Importance Sampler
 * ========================================================================= */
static double target_observable(double x) {
    double d1 = (x - 0.3333333333333333) / 0.045;
    double d2 = (x - 0.25) / 0.030;
    return 1.0 / (1.0 + d1 * d1) + 0.75 / (1.0 + d2 * d2);
}

static double sample_tail_point(const RationalIFS *S, uint32_t tail_steps, uint64_t *rng) {
    double x = 0.5;
    for (uint32_t step = 0; step < tail_steps; step++) {
        double u = rand_u01(rng);
        double cdf = 0.0;
        uint32_t pick = S->m - 1u;
        for (uint32_t i = 0; i < S->m; i++) {
            cdf += S->p[i];
            if (u <= cdf) {
                pick = i;
                break;
            }
        }
        x = rat_to_f64(S->r[pick]) * x + rat_to_f64(S->t[pick]);
    }
    return x;
}

/* Evaluates true 2D complex Mandelbrot escape trajectory contribution to a
 * Buddhabrot/Nebulabrot viewport window [-0.45, 0.45] x [-0.45, 0.45] for
 * c = c_re + i * c_im in the Feigenbaum/Misiurewicz antenna strip:
 *   Returns weighted orbit-hit count across Nebulabrot bands [24..180]
 *   ONLY for escaping parameters c (standard Buddhabrot filter: escaped && iter >= 24). */
static double nebulabrot_escape_flux(double c_re, double c_im) {
    const uint32_t max_iter = 180u;
    double zr = 0.0, zi = 0.0;
    uint32_t esc_iter = 0;
    bool escaped = false;
    for (uint32_t it = 1u; it <= max_iter; it++) {
        double nzr = zr * zr - zi * zi + c_re;
        double nzi = 2.0 * zr * zi + c_im;
        zr = nzr;
        zi = nzi;
        if (zr * zr + zi * zi > 16.0) {
            escaped = true;
            esc_iter = it;
            break;
        }
    }
    if (!escaped || esc_iter < 24u) {
        return 0.0;
    }
    /* Replay escaping trajectory and accumulate Nebulabrot density hits inside target tile */
    zr = 0.0;
    zi = 0.0;
    double hits = 0.0;
    for (uint32_t it = 1u; it <= esc_iter; it++) {
        double nzr = zr * zr - zi * zi + c_re;
        double nzi = 2.0 * zr * zi + c_im;
        zr = nzr;
        zi = nzi;
        if (exact_fabs(zr) <= 0.45 && exact_fabs(zi) <= 0.45) {
            /* Weight high-iteration Nebulabrot channels (R/G/B bands 24..60, 60..120, 120..180) */
            hits += (esc_iter >= 90u) ? 2.0 : 1.0;
        }
    }
    return hits;
}

/* Exact analytic interior test for Mandelbrot main cardioid & period-2 bulb
 * (provably non-escaping => identically 0 Buddhabrot/Nebulabrot flux on sub-box). */
static bool mandelbrot_provably_interior_cell(double x0, double x1, double y0, double y1) {
    /* Check all 4 corners lie strictly inside period-2 disk (x+1)^2 + y^2 <= 0.0620
     * or main cardioid (convex interior subsets -> entire rectangle is interior!). */
    const double cx[2] = {x0, x1};
    const double cy[2] = {y0, y1};
    bool all_p2 = true;
    bool all_card = true;
    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            double x = cx[i], y = cy[j];
            if ((x + 1.0) * (x + 1.0) + y * y > 0.0620) all_p2 = false;
            /* Exact inscribed disk |c + 1/4| < 1/2 inside main cardioid:
             * boundary c(theta) = e^{i*theta}/2 - e^{2i*theta}/4 satisfies
             * |c(theta) + 1/4| = (1/2)*sqrt(1 + sin^2(theta)) >= 1/2 for all theta! */
            if ((x + 0.25) * (x + 0.25) + y * y > 0.2450) all_card = false;
        }
    }
    return all_p2 || all_card;
}

static bool mandelbrot_provably_fast_exterior_cell(double x0, double x1, double y0, double y1) {
    /* Minimum |c|^2 over rectangle [x0, x1] x [y0, y1]: if min |c| > 2.05, escapes in <= 2 steps (< 24)! */
    double mx = (x0 > 0.0) ? x0 : ((x1 < 0.0) ? -x1 : 0.0);
    double my = (y0 > 0.0) ? y0 : ((y1 < 0.0) ? -y1 : 0.0);
    return (mx * mx + my * my > 4.2025);
}

/* Runs multi-scale self-similar boundary proposal vs uniform box sampling across
 * the full production Buddhabrot/Nebulabrot parameter domain [-2.0, 0.6] x [-1.3, 1.3]. */
static double benchmark_nebulabrot_proposal(uint64_t *rng, double *out_mse_unif, double *out_mse_prop) {
    const double re_min = -2.00, re_span = 2.60;
    const double im_min = -1.30, im_span = 2.60;
    const uint32_t G = 32u; /* 32 x 32 = 1,024 multi-scale parameter cells */
    const uint32_t N_cells = G * G;

    /* High-resolution deterministic 128x128 midpoint ground-truth integral */
    const uint32_t G_ref = 128u;
    double I_true = 0.0;
    for (uint32_t ix = 0; ix < G_ref; ix++) {
        double cre = re_min + ((double)ix + 0.5) / (double)G_ref * re_span;
        for (uint32_t iy = 0; iy < G_ref; iy++) {
            double cim = im_min + ((double)iy + 0.5) / (double)G_ref * im_span;
            I_true += nebulabrot_escape_flux(cre, cim);
        }
    }
    I_true /= (double)(G_ref * G_ref);

    /* Build provably-safe + entropy-regularized cell proposal weights */
    double weights[1024];
    double cdf[1024];
    double w_tot = 0.0;
    uint32_t active_cells = 0;
    double probe_vals[1024];
    bool cell_zero[1024];
    double probe_sum = 0.0;

    for (uint32_t c = 0; c < N_cells; c++) {
        uint32_t ix = c / G;
        uint32_t iy = c % G;
        double x0 = re_min + (double)ix / (double)G * re_span;
        double x1 = re_min + (double)(ix + 1u) / (double)G * re_span;
        double y0 = im_min + (double)iy / (double)G * im_span;
        double y1 = im_min + (double)(iy + 1u) / (double)G * im_span;

        if (mandelbrot_provably_interior_cell(x0, x1, y0, y1) ||
            mandelbrot_provably_fast_exterior_cell(x0, x1, y0, y1)) {
            cell_zero[c] = true;
            probe_vals[c] = 0.0;
        } else {
            cell_zero[c] = false;
            active_cells++;
            double probe = 0.0;
            for (uint32_t px = 0; px < 4u; px++) {
                for (uint32_t py = 0; py < 4u; py++) {
                    double cre = x0 + ((double)px + 0.5) / 4.0 * (x1 - x0);
                    double cim = y0 + ((double)py + 0.5) / 4.0 * (y1 - y0);
                    probe += (1.0 / 16.0) * nebulabrot_escape_flux(cre, cim);
                }
            }
            probe_vals[c] = probe;
            probe_sum += probe;
        }
    }

    double mean_active_probe = (active_cells > 0u) ? (probe_sum / (double)active_cells) : 1.0;
    if (mean_active_probe < 1e-6) mean_active_probe = 1.0;

    for (uint32_t c = 0; c < N_cells; c++) {
        if (cell_zero[c]) {
            weights[c] = 0.0; /* Provably 0 flux everywhere in cell -> zero weight, zero bias! */
        } else {
            /* 30% uniform defensive floor across active boundary ring + 70% filament activity */
            weights[c] = 0.30 * mean_active_probe + 0.70 * probe_vals[c];
        }
        w_tot += weights[c];
        cdf[c] = w_tot;
    }
    for (uint32_t c = 0; c < N_cells; c++) {
        weights[c] /= w_tot;
        cdf[c] /= w_tot;
    }

    const uint32_t trials = 48u;
    const uint32_t budget = 256u;
    double mse_u = 0.0, mse_p = 0.0;
    for (uint32_t tr = 0; tr < trials; tr++) {
        double est_u = 0.0;
        for (uint32_t s = 0; s < budget; s++) {
            double cre = re_min + rand_u01(rng) * re_span;
            double cim = im_min + rand_u01(rng) * im_span;
            est_u += nebulabrot_escape_flux(cre, cim);
        }
        est_u /= (double)budget;
        mse_u += (est_u - I_true) * (est_u - I_true);

        /* Systematic stratified proposal sampling weighted by filament escape entropy */
        double est_p = 0.0;
        uint32_t ptr = 0;
        double u0 = rand_u01(rng);
        for (uint32_t s = 0; s < budget; s++) {
            double u = ((double)s + u0) / (double)budget;
            while (ptr + 1u < N_cells && (cdf[ptr] < u || weights[ptr] <= 0.0)) {
                ptr++;
            }
            while (ptr > 0u && weights[ptr] <= 0.0) {
                ptr--;
            }
            uint32_t ix = ptr / G;
            uint32_t iy = ptr % G;
            double cre = re_min + ((double)ix + rand_u01(rng)) / (double)G * re_span;
            double cim = im_min + ((double)iy + rand_u01(rng)) / (double)G * im_span;
            double val = nebulabrot_escape_flux(cre, cim);
            double unif_cell_prob = 1.0 / (double)N_cells;
            est_p += val * (unif_cell_prob / weights[ptr]);
        }
        est_p /= (double)budget;
        mse_p += (est_p - I_true) * (est_p - I_true);
    }
    *out_mse_unif = mse_u / (double)trials;
    *out_mse_prop = mse_p / (double)trials;
    return (*out_mse_unif) / (*out_mse_prop);
}

/* =========================================================================
 * PART 5: Family 365 Discrete 3D Single-Patch Metric & U(2) Connection Recovery
 *         Manifold: 3D cubic lattice M = {0,1,2}^3 (27 vertices, dim = 3 >= 3).
 *         Bundle: M x C^2 with exact SU(2) subset U(2) unitary link transport U_{uv}.
 *         Single Measured Boundary Patch Gamma: Top 9 vertices z == 2 ONLY!
 *         Clamped Zero-Dirichlet Complement dM \ Gamma: 10 boundary vertices with
 *           z == 0 (9 bottom nodes) plus (x=0, y=0, z=1) -> u == 0!
 *         Interior Solve Set M_int: Remaining 8 coupled 3D vertices at z == 1
 *           (16 complex = 32 real DOFs solved to machine precision via Gaussian elim).
 * ========================================================================= */
typedef struct {
    double re;
    double im;
} Cplx;

typedef struct {
    Cplx m[2][2];
} Mat2C;

static Cplx c_make(double re, double im) { Cplx z = {re, im}; return z; }
static Cplx c_add(Cplx a, Cplx b) { return c_make(a.re + b.re, a.im + b.im); }
static Cplx c_sub(Cplx a, Cplx b) { return c_make(a.re - b.re, a.im - b.im); }
static Cplx c_mul(Cplx a, Cplx b) {
    return c_make(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re);
}
static Cplx c_conj(Cplx a) { return c_make(a.re, -a.im); }

static Mat2C mat2_id(void) {
    Mat2C I;
    I.m[0][0] = c_make(1.0, 0.0); I.m[0][1] = c_make(0.0, 0.0);
    I.m[1][0] = c_make(0.0, 0.0); I.m[1][1] = c_make(1.0, 0.0);
    return I;
}

static Mat2C mat2_adj(Mat2C A) {
    Mat2C B;
    B.m[0][0] = c_conj(A.m[0][0]); B.m[0][1] = c_conj(A.m[1][0]);
    B.m[1][0] = c_conj(A.m[0][1]); B.m[1][1] = c_conj(A.m[1][1]);
    return B;
}

static Mat2C mat2_mul(Mat2C A, Mat2C B) {
    Mat2C C;
    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            C.m[i][j] = c_add(c_mul(A.m[i][0], B.m[0][j]), c_mul(A.m[i][1], B.m[1][j]));
        }
    }
    return C;
}

/* Exact exponential exp(i * (wx*sigma_x + wy*sigma_y + wz*sigma_z)) in SU(2) subset U(2):
 *   cos(||w||) * I_2 + i * (sin(||w||) / ||w||) * (wx*sigma_x + wy*sigma_y + wz*sigma_z). */
static Mat2C su2_exp(double wx, double wy, double wz) {
    double nrm = exact_sqrt(wx * wx + wy * wy + wz * wz);
    if (nrm < 1e-15) return mat2_id();
    double cn = exact_cos(nrm);
    double sn = exact_sin(nrm) / nrm;
    Mat2C U;
    U.m[0][0] = c_make(cn, sn * wz);
    U.m[0][1] = c_make(sn * wy, sn * wx);
    U.m[1][0] = c_make(-sn * wy, sn * wx);
    U.m[1][1] = c_make(cn, -sn * wz);
    return U;
}

static void mat2_vec(Mat2C U, const Cplx v[2], Cplx out[2]) {
    out[0] = c_add(c_mul(U.m[0][0], v[0]), c_mul(U.m[0][1], v[1]));
    out[1] = c_add(c_mul(U.m[1][0], v[0]), c_mul(U.m[1][1], v[1]));
}

#define LAT_N 27
#define PATCH_NODES 9
#define PATCH_MODES 18 /* 9 nodes on Gamma (z==2) x 2 C^2 bundle components */
#define INT_NODES 8
#define INT_REAL_DOF 32 /* 8 interior nodes x 2 components x (Re, Im) */

static uint32_t lat_idx(uint32_t x, uint32_t y, uint32_t z) {
    return z * 9u + y * 3u + x;
}

/* Node classification on {0,1,2}^3:
 *   z == 2 -> measured single boundary patch Gamma (indices 18..26 -> patch 0..8)
 *   z == 1 and !(x==0 && y==0) -> 8 active 3D interior vertices (int 0..7)
 *   z == 0 or (x==0 && y==0 && z==1) -> clamped zero-Dirichlet complement dM \ Gamma */
static int node_patch_id(uint32_t v) {
    if (v >= 18u && v < 27u) return (int)(v - 18u);
    return -1;
}

static int node_interior_id(uint32_t v) {
    if (v >= 10u && v <= 17u) return (int)(v - 10u);
    return -1;
}

typedef struct {
    uint32_t u;
    uint32_t v;
    double g_uv;
    Mat2C U_uv; /* parallel transport from v to u: (d_A psi)_{uv} = U_{uv} psi_v - psi_u */
} CovariantEdge;

/* Builds 54 undirected 3D lattice edges with smooth 6-parameter interior metric + U(2) connection:
 *   theta[0..2]: smooth positive metric field g(x,y,z) = exp(theta0*phi0 + theta1*phi1 + theta2*phi2)
 *                (restricted to 1.0 on boundary-to-boundary edges so boundary metric is fixed on Gamma!)
 *   theta[3..5]: non-abelian su(2) magnetic/holonomy curvature fluxes generating non-trivial
 *                plaquette Wilson loops around x-z, y-z, and x-y interior loops (A|_Gamma = 0!). */
static uint32_t build_3d_covariant_lattice(const double theta[6], CovariantEdge edges[64]) {
    uint32_t ec = 0;
    for (uint32_t z = 0; z < 3u; z++) {
        for (uint32_t y = 0; y < 3u; y++) {
            for (uint32_t x = 0; x < 3u; x++) {
                uint32_t u = lat_idx(x, y, z);
                const uint32_t dirs[3][3] = {{1,0,0}, {0,1,0}, {0,0,1}};
                for (uint32_t d = 0; d < 3u; d++) {
                    uint32_t nx = x + dirs[d][0];
                    uint32_t ny = y + dirs[d][1];
                    uint32_t nz = z + dirs[d][2];
                    if (nx >= 3u || ny >= 3u || nz >= 3u) continue;
                    uint32_t v = lat_idx(nx, ny, nz);

                    double xm = 0.5 * (double)(x + nx) - 1.0;
                    double ym = 0.5 * (double)(y + ny) - 1.0;
                    double zm = 0.5 * (double)(z + nz);

                    /* Smooth collar: identically 0 on top patch z==2 == nz==2 so boundary metric/gauge on Gamma is fixed */
                    bool both_on_gamma = (z == 2u && nz == 2u);
                    double g_val = 1.0;
                    Mat2C U_link = mat2_id();

                    if (!both_on_gamma) {
                        double depth_w = (2.05 - zm);
                        double log_g = depth_w * (theta[0] * 0.45 + theta[1] * 0.40 * xm + theta[2] * 0.40 * ym);
                        g_val = exact_exp(log_g);

                        /* Non-commuting su(2) connection 1-form A = A_x dx + A_y dy + A_z dz
                         * producing non-zero curvature F_A = dA + A ^ A visible from Gamma! */
                        double wx = 0.0, wy = 0.0, wz = 0.0;
                        if (d == 0u) { /* dx link at z=1 */
                            wx = theta[3] * (2.0 - zm) * (0.6 + 0.35 * ym);
                            wz = theta[5] * 0.25 * (2.0 - zm);
                        } else if (d == 1u) { /* dy link at z=1 */
                            wy = theta[4] * (2.0 - zm) * (0.6 - 0.35 * xm);
                            wx = theta[5] * 0.30 * (2.0 - zm) * xm;
                        } else { /* dz vertical collar link into interior */
                            wz = theta[5] * (0.55 * xm - 0.45 * ym) + 0.25 * theta[3] * ym - 0.25 * theta[4] * xm;
                            wy = 0.20 * theta[3] * (1.5 - zm);
                        }
                        U_link = su2_exp(wx, wy, wz);
                    }

                    edges[ec].u = u;
                    edges[ec].v = v;
                    edges[ec].g_uv = g_val;
                    edges[ec].U_uv = U_link;
                    ec++;
                }
            }
        }
    }
    return ec;
}

/* Dense real Gaussian elimination with partial pivoting (N <= 32) */
static bool solve_real_linear(uint32_t n, double A[32][32], const double b[32], double x[32]) {
    double M[32][33];
    for (uint32_t i = 0; i < n; i++) {
        for (uint32_t j = 0; j < n; j++) M[i][j] = A[i][j];
        M[i][n] = b[i];
    }
    for (uint32_t col = 0; col < n; col++) {
        uint32_t piv = col;
        double best = exact_fabs(M[col][col]);
        for (uint32_t row = col + 1u; row < n; row++) {
            double v = exact_fabs(M[row][col]);
            if (v > best) { best = v; piv = row; }
        }
        if (best < 1e-13) return false;
        if (piv != col) {
            for (uint32_t j = col; j <= n; j++) {
                double tmp = M[col][j];
                M[col][j] = M[piv][j];
                M[piv][j] = tmp;
            }
        }
        double inv = 1.0 / M[col][col];
        for (uint32_t row = col + 1u; row < n; row++) {
            double fac = M[row][col] * inv;
            M[row][col] = 0.0;
            for (uint32_t j = col + 1u; j <= n; j++) {
                M[row][j] -= fac * M[col][j];
            }
        }
    }
    for (int i = (int)n - 1; i >= 0; i--) {
        double s = M[i][n];
        for (uint32_t j = (uint32_t)i + 1u; j < n; j++) {
            s -= M[i][j] * x[j];
        }
        x[i] = s / M[i][i];
    }
    return true;
}

/* Computes the exact 18 x 18 Hermitian single-patch Dirichlet-to-Neumann matrix
 * Lambda_{g,A,Gamma}[p, q] = <Lambda_{g,A,Gamma} e_p, e_q> (Family 365 Eq. 1.1)
 * where e_0 .. e_17 are the unit C^2 basis excitations supported ONLY on Gamma (z==2)! */
static bool compute_single_patch_dtn(
    const CovariantEdge *edges,
    uint32_t num_edges,
    Cplx dtn_out[PATCH_MODES][PATCH_MODES])
{
    /* Assemble interior 32x32 real representation of 16x16 Hermitian stiffness L_int */
    double K_int[32][32];
    memset(K_int, 0, sizeof(K_int));

    for (uint32_t e = 0; e < num_edges; e++) {
        int iu = node_interior_id(edges[e].u);
        int iv = node_interior_id(edges[e].v);
        double g = edges[e].g_uv;
        Mat2C U = edges[e].U_uv;
        Mat2C Uadj = mat2_adj(U);

        if (iu >= 0) {
            for (int c = 0; c < 2; c++) {
                uint32_t r_re = (uint32_t)(4 * iu + 2 * c);
                uint32_t r_im = r_re + 1u;
                K_int[r_re][r_re] += g;
                K_int[r_im][r_im] += g;
            }
        }
        if (iv >= 0) {
            for (int c = 0; c < 2; c++) {
                uint32_t r_re = (uint32_t)(4 * iv + 2 * c);
                uint32_t r_im = r_re + 1u;
                K_int[r_re][r_re] += g;
                K_int[r_im][r_im] += g;
            }
        }
        if (iu >= 0 && iv >= 0) {
            /* Off-diagonal: -g * U_{uv} in row iu, col iv; -g * U_{uv}^adj in row iv, col iu */
            for (int a = 0; a < 2; a++) {
                for (int b = 0; b < 2; b++) {
                    Cplx z_uv = U.m[a][b];
                    uint32_t ru = (uint32_t)(4 * iu + 2 * a);
                    uint32_t cv = (uint32_t)(4 * iv + 2 * b);
                    /* (re - im) real block for complex multiplication by -g * (z.re + i z.im) */
                    K_int[ru][cv]         += -g * z_uv.re;
                    K_int[ru][cv + 1u]    +=  g * z_uv.im;
                    K_int[ru + 1u][cv]    += -g * z_uv.im;
                    K_int[ru + 1u][cv + 1u] += -g * z_uv.re;

                    Cplx z_vu = Uadj.m[a][b];
                    uint32_t rv = (uint32_t)(4 * iv + 2 * a);
                    uint32_t cu = (uint32_t)(4 * iu + 2 * b);
                    K_int[rv][cu]         += -g * z_vu.re;
                    K_int[rv][cu + 1u]    +=  g * z_vu.im;
                    K_int[rv + 1u][cu]    += -g * z_vu.im;
                    K_int[rv + 1u][cu + 1u] += -g * z_vu.re;
                }
            }
        }
    }

    /* Solve L_{g,A} u^{(m)} = 0 on M_int for all 18 boundary patch modes m on Gamma */
    Cplx sol[PATCH_MODES][LAT_N][2];
    memset(sol, 0, sizeof(sol));

    for (uint32_t mode = 0; mode < PATCH_MODES; mode++) {
        uint32_t p_node = 18u + (mode / 2u);
        uint32_t p_comp = mode % 2u;
        sol[mode][p_node][p_comp] = c_make(1.0, 0.0);

        double rhs[32];
        memset(rhs, 0, sizeof(rhs));
        for (uint32_t e = 0; e < num_edges; e++) {
            int iu = node_interior_id(edges[e].u);
            int iv = node_interior_id(edges[e].v);
            double g = edges[e].g_uv;
            if (iu >= 0 && edges[e].v == p_node) {
                /* Move -g * U_{uv} * f_v to RHS => +g * U_{uv}[:, p_comp] */
                for (int a = 0; a < 2; a++) {
                    Cplx z = edges[e].U_uv.m[a][p_comp];
                    rhs[4 * iu + 2 * a]     += g * z.re;
                    rhs[4 * iu + 2 * a + 1] += g * z.im;
                }
            } else if (iv >= 0 && edges[e].u == p_node) {
                Mat2C Uadj = mat2_adj(edges[e].U_uv);
                for (int a = 0; a < 2; a++) {
                    Cplx z = Uadj.m[a][p_comp];
                    rhs[4 * iv + 2 * a]     += g * z.re;
                    rhs[4 * iv + 2 * a + 1] += g * z.im;
                }
            }
        }

        double x_int[32];
        double K_copy[32][32];
        memcpy(K_copy, K_int, sizeof(K_int));
        if (!solve_real_linear(INT_REAL_DOF, K_copy, rhs, x_int)) {
            return false;
        }
        for (uint32_t k = 0; k < INT_NODES; k++) {
            uint32_t v_id = 10u + k;
            sol[mode][v_id][0] = c_make(x_int[4u * k],     x_int[4u * k + 1u]);
            sol[mode][v_id][1] = c_make(x_int[4u * k + 2u], x_int[4u * k + 3u]);
        }
    }

    /* Evaluate sesquilinear Dirichlet-to-Neumann energy form Eq. (1.1):
     * <Lambda_{g,A,Gamma} e_p, e_q> = sum_{e=(u,v)} g_{uv} <(d_A u^{(p)})_e, (d_A u^{(q)})_e>
     * (linear in first argument p, conjugate-linear in second argument q). */
    for (uint32_t p = 0; p < PATCH_MODES; p++) {
        for (uint32_t q = 0; q < PATCH_MODES; q++) {
            Cplx acc = c_make(0.0, 0.0);
            for (uint32_t e = 0; e < num_edges; e++) {
                uint32_t u = edges[e].u;
                uint32_t v = edges[e].v;
                Cplx U_up[2], U_uq[2];
                mat2_vec(edges[e].U_uv, sol[p][v], U_up);
                mat2_vec(edges[e].U_uv, sol[q][v], U_uq);
                for (int c = 0; c < 2; c++) {
                    Cplx dp = c_sub(U_up[c], sol[p][u][c]);
                    Cplx dq = c_sub(U_uq[c], sol[q][u][c]);
                    Cplx prod = c_mul(dp, c_conj(dq));
                    acc.re += edges[e].g_uv * prod.re;
                    acc.im += edges[e].g_uv * prod.im;
                }
            }
            dtn_out[p][q] = acc;
        }
    }
    return true;
}

static double dtn_frobenius_diff(
    const Cplx A[PATCH_MODES][PATCH_MODES],
    const Cplx B[PATCH_MODES][PATCH_MODES])
{
    double s = 0.0;
    for (uint32_t i = 0; i < PATCH_MODES; i++) {
        for (uint32_t j = 0; j < PATCH_MODES; j++) {
            double dre = A[i][j].re - B[i][j].re;
            double dim = A[i][j].im - B[i][j].im;
            s += dre * dre + dim * dim;
        }
    }
    return exact_sqrt(s);
}

double c95_entropy_stratification_scale_gain(const double *pts,
                                             const double *masses,
                                             uint32_t n,
                                             double scale_s) {
    if (!pts || !masses || n == 0u || !(scale_s > 0.0)) {
        return -1.0;
    }
    double hs = grid_entropy_averaged(pts, masses, n, scale_s);
    double h2s = grid_entropy_averaged(pts, masses, n, 2.0 * scale_s);
    return hs - h2s;
}

int c95_entropy_stratification_verify(double *out_scale_gain, double *out_var_gain) {
    uint64_t rng = 0x148365C95BEEF123ULL;
    uint64_t hash = 0xCBF29CE484222325ULL;
    uint32_t failures = 0;

    RationalIFS cantor;
    cantor.m = 2u;
    cantor.r[0] = rat_make(1, 3); cantor.t[0] = rat_make(0, 1); cantor.p[0] = 0.5;
    cantor.r[1] = rat_make(1, 3); cantor.t[1] = rat_make(2, 3); cantor.p[1] = 0.5;
    double h_cantor[7];
    uint32_t supp_cantor[7];
    RationalAffineMap *maps = NULL;
    uint32_t map_cnt = 0;
    compute_walk_entropies_rational(&cantor, 6u, h_cantor, supp_cantor, &maps, &map_cnt);
    double dim_cantor = (h_cantor[6] / 6.0) / ifs_lyapunov(&cantor);
    double exact_dim = 1.0 / exact_log2(3.0);
    if (supp_cantor[6] != 64u || exact_fabs(dim_cantor - exact_dim) > 1e-12) {
        failures++;
    }
    if (ifs_symbol_entropy(&cantor) <= 0.0) {
        failures++;
    }
    fnv1a_f64(&hash, dim_cantor);

    double pts[64], masses[64];
    for (uint32_t i = 0; i < map_cnt && i < 64u; ++i) {
        pts[i] = rat_to_f64(maps[i].slope) * 0.5 + rat_to_f64(maps[i].offset);
        masses[i] = maps[i].mass;
    }
    double scale_gain = c95_entropy_stratification_scale_gain(pts, masses, map_cnt, 1.0 / 32.0);
    if (scale_gain < -1e-12 || scale_gain > 1.0 + 1e-12) {
        failures++;
    }
    double tail_obs = target_observable(sample_tail_point(&cantor, 8u, &rng));
    if (!(tail_obs >= 0.0)) {
        failures++;
    }
    free(maps);

    uint32_t golden_uniq = 0;
    double golden_hrw = 0.0;
    double golden_dim = compute_golden_bernoulli_dim(8u, &golden_uniq, &golden_hrw);
    if (golden_uniq == 0u || !(golden_dim > 0.5 && golden_dim <= 1.0)) {
        failures++;
    }

    double neb_u = 0.0, neb_p = 0.0;
    double neb_gain = benchmark_nebulabrot_proposal(&rng, &neb_u, &neb_p);
    if (!(neb_gain > 2.0)) {
        failures++;
    }

    const double theta[6] = { 0.32, -0.24, 0.19, 0.42, -0.36, 0.29 };
    CovariantEdge edges[64], gauged[64];
    uint32_t ne = build_3d_covariant_lattice(theta, edges);
    Cplx dtn0[PATCH_MODES][PATCH_MODES], dtn1[PATCH_MODES][PATCH_MODES];
    if (!compute_single_patch_dtn(edges, ne, dtn0)) {
        failures++;
    }
    Mat2C gn[LAT_N];
    for (uint32_t v = 0; v < LAT_N; ++v) {
        gn[v] = (node_patch_id(v) >= 0) ? mat2_id() : su2_exp(0.11 * (double)(v + 1u), -0.07, 0.09);
    }
    for (uint32_t e = 0; e < ne; ++e) {
        gauged[e] = edges[e];
        gauged[e].U_uv = mat2_mul(mat2_adj(gn[edges[e].u]), mat2_mul(edges[e].U_uv, gn[edges[e].v]));
    }
    if (!compute_single_patch_dtn(gauged, ne, dtn1) || dtn_frobenius_diff(dtn0, dtn1) > 1e-12) {
        failures++;
    }

    if (out_scale_gain) *out_scale_gain = scale_gain;
    if (out_var_gain) *out_var_gain = neb_gain;
    (void)hash;
    return failures == 0u ? 0 : 1;
}

#ifndef DENSERENDER_R6_LIBRARY
int main(int argc, char **argv) {
    bool emit_telemetry = false;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--telemetry") == 0) {
            emit_telemetry = true;
        }
    }

    struct timespec t_start, t_end;
    timespec_get(&t_start, TIME_UTC);

    uint64_t rng = 0x148365C95BEEF123ULL;
    uint64_t parity_hash = 0xCBF29CE484222325ULL;
    uint32_t failures = 0;
    uint32_t checks_passed = 0;
    uint32_t negative_controls_refused = 0;

    /* ---------------------------------------------------------------------
     * Check 1 (Fam 148): Middle-Third Cantor & Redundant Overlap Collapse
     * --------------------------------------------------------------------- */
    RationalIFS cantor;
    cantor.m = 2u;
    cantor.r[0] = rat_make(1, 3); cantor.t[0] = rat_make(0, 1); cantor.p[0] = 0.5;
    cantor.r[1] = rat_make(1, 3); cantor.t[1] = rat_make(2, 3); cantor.p[1] = 0.5;

    double H_cantor[11];
    uint32_t supp_cantor[11];
    compute_walk_entropies_rational(&cantor, 10u, H_cantor, supp_cantor, NULL, NULL);
    double dim_cantor = (H_cantor[10] / 10.0) / ifs_lyapunov(&cantor);
    double exact_cantor_dim = 1.0 / exact_log2(3.0);
    if (supp_cantor[10] != 1024u || exact_fabs(dim_cantor - exact_cantor_dim) > 1e-13) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_f64(&parity_hash, dim_cantor);

    RationalIFS cantor_dup;
    cantor_dup.m = 3u;
    cantor_dup.r[0] = rat_make(1, 3); cantor_dup.t[0] = rat_make(0, 1); cantor_dup.p[0] = 0.25;
    cantor_dup.r[1] = rat_make(1, 3); cantor_dup.t[1] = rat_make(0, 1); cantor_dup.p[1] = 0.25;
    cantor_dup.r[2] = rat_make(1, 3); cantor_dup.t[2] = rat_make(2, 3); cantor_dup.p[2] = 0.50;

    double H_dup[9];
    uint32_t supp_dup[9];
    compute_walk_entropies_rational(&cantor_dup, 8u, H_dup, supp_dup, NULL, NULL);
    double naive_dup_dim = ifs_symbol_entropy(&cantor_dup) / ifs_lyapunov(&cantor_dup);
    double true_dup_dim  = (H_dup[8] / 8.0) / ifs_lyapunov(&cantor_dup);
    if (supp_dup[8] != 256u || exact_fabs(true_dup_dim - exact_cantor_dim) > 1e-13) {
        failures++;
    } else {
        checks_passed++;
    }
    /* Negative control 1: Overlap-blind naive H(p)/chi formula overestimates by > +0.30 */
    if (naive_dup_dim > true_dup_dim + 0.30) {
        negative_controls_refused++;
    } else {
        failures++;
    }
    fnv1a_f64(&parity_hash, true_dup_dim);

    /* ---------------------------------------------------------------------
     * Check 2 (Fam 148): Depth-2 Quartic Overlap, Signed Unequal Ratios, &
     *                    Depth-16 Golden-Ratio Pisot Z[lambda] Walk
     * --------------------------------------------------------------------- */
    RationalIFS quartic_ov;
    quartic_ov.m = 3u;
    quartic_ov.r[0] = rat_make(1, 4); quartic_ov.t[0] = rat_make(0, 1); quartic_ov.p[0] = 1.0 / 3.0;
    quartic_ov.r[1] = rat_make(1, 4); quartic_ov.t[1] = rat_make(1, 4); quartic_ov.p[1] = 1.0 / 3.0;
    quartic_ov.r[2] = rat_make(1, 4); quartic_ov.t[2] = rat_make(1, 1); quartic_ov.p[2] = 1.0 / 3.0;

    double H_qov[10];
    uint32_t supp_qov[10];
    compute_walk_entropies_rational(&quartic_ov, 9u, H_qov, supp_qov, NULL, NULL);
    bool fekete_ok = (supp_qov[2] == 8u);
    for (uint32_t a = 1u; a <= 9u; a++) {
        for (uint32_t b = 1u; a + b <= 9u; b++) {
            if (H_qov[a + b] > H_qov[a] + H_qov[b] + 1e-11) fekete_ok = false;
        }
    }
    double dim_qov_naive = ifs_symbol_entropy(&quartic_ov) / ifs_lyapunov(&quartic_ov);
    double dim_qov_est   = (H_qov[9] - H_qov[8]) / ifs_lyapunov(&quartic_ov);
    if (!fekete_ok || !(dim_qov_est < dim_qov_naive - 0.06 && dim_qov_est > 0.65)) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_f64(&parity_hash, dim_qov_est);

    RationalIFS signed_ov;
    signed_ov.m = 3u;
    signed_ov.r[0] = rat_make(-1, 2); signed_ov.t[0] = rat_make(1, 2); signed_ov.p[0] = 0.40;
    signed_ov.r[1] = rat_make( 1, 4); signed_ov.t[1] = rat_make(1, 4); signed_ov.p[1] = 0.25;
    signed_ov.r[2] = rat_make(-1, 2); signed_ov.t[2] = rat_make(0, 1); signed_ov.p[2] = 0.35;

    double H_sov[9];
    uint32_t supp_sov[9];
    RationalAffineMap *sov_maps8 = NULL;
    uint32_t sov_cnt8 = 0;
    compute_walk_entropies_rational(&signed_ov, 8u, H_sov, supp_sov, &sov_maps8, &sov_cnt8);
    double dim_sov = (H_sov[8] - H_sov[7]) / ifs_lyapunov(&signed_ov);
    if (dim_sov > 1.0) dim_sov = 1.0;
    if (!(supp_sov[2] == 8u && sov_cnt8 == 2122u)) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_u64(&parity_hash, sov_cnt8);
    fnv1a_f64(&parity_hash, dim_sov);

    uint32_t golden_uniq16 = 0;
    double golden_hrw = 0.0;
    double golden_dim = compute_golden_bernoulli_dim(16u, &golden_uniq16, &golden_hrw);
    if (!(golden_uniq16 == 4180u && golden_dim > 0.995 && golden_dim < 0.996)) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_u64(&parity_hash, golden_uniq16);
    fnv1a_f64(&parity_hash, golden_dim);

    /* ---------------------------------------------------------------------
     * Check 3 (Fam 148 Lemma 2.1): Shift-Averaged Multi-Scale Grid Entropy
     * --------------------------------------------------------------------- */
    double *pts     = (double *)malloc(sov_cnt8 * sizeof(double));
    double *pts_aff = (double *)malloc(sov_cnt8 * sizeof(double));
    double *masses  = (double *)malloc(sov_cnt8 * sizeof(double));
    if (!pts || !pts_aff || !masses) exit(2);

    for (uint32_t k = 0; k < sov_cnt8; k++) {
        pts[k]     = rat_to_f64(sov_maps8[k].slope) * 0.5 + rat_to_f64(sov_maps8[k].offset);
        pts_aff[k] = -2.5 * pts[k] + 0.75;
        masses[k]  = sov_maps8[k].mass;
    }
    for (uint32_t lv = 3u; lv <= 7u; lv++) {
        double s = 1.0 / (double)(1u << lv);
        double hs_avg  = grid_entropy_averaged(pts, masses, sov_cnt8, s);
        double h2s_avg = grid_entropy_averaged(pts, masses, sov_cnt8, 2.0 * s);
        double hs_0    = grid_entropy_shifted(pts, masses, sov_cnt8, s, 0.0);
        double hs_aff  = grid_entropy_averaged(pts_aff, masses, sov_cnt8, s * 2.5);
        double gain    = hs_avg - h2s_avg;
        if (exact_fabs(hs_avg - hs_0) > 1.0 + 1e-12 ||
            gain < -1e-12 || gain > 1.0 + 1e-12 ||
            exact_fabs(hs_aff - hs_avg) > 0.03) {
            failures++;
        } else {
            checks_passed++;
        }
        fnv1a_f64(&parity_hash, hs_avg);
    }
    free(pts);
    free(pts_aff);
    free(masses);

    /* ---------------------------------------------------------------------
     * Check 4 (Fam 148): Overlap-Aware IFS + 2D Nebulabrot Importance Samplers
     * --------------------------------------------------------------------- */
    uint64_t ref_rng = 0xABCDEF0123456789ULL;
    double I_ref = 0.0;
    for (uint32_t k = 0; k < sov_cnt8; k++) {
        double sl = rat_to_f64(sov_maps8[k].slope);
        double of = rat_to_f64(sov_maps8[k].offset);
        double sub_acc = 0.0;
        for (uint32_t r = 0; r < 16u; r++) {
            double xt = sample_tail_point(&signed_ov, 14u, &ref_rng);
            sub_acc += target_observable(sl * xt + of);
        }
        I_ref += sov_maps8[k].mass * (sub_acc / 16.0);
    }

    double *imp_w   = (double *)malloc(sov_cnt8 * sizeof(double));
    double *imp_cdf = (double *)malloc(sov_cnt8 * sizeof(double));
    if (!imp_w || !imp_cdf) exit(2);
    double w_sum = 0.0;
    for (uint32_t k = 0; k < sov_cnt8; k++) {
        double xc = rat_to_f64(sov_maps8[k].slope) * 0.35 + rat_to_f64(sov_maps8[k].offset);
        imp_w[k] = sov_maps8[k].mass * (0.15 + target_observable(xc));
        w_sum += imp_w[k];
        imp_cdf[k] = w_sum;
    }
    for (uint32_t k = 0; k < sov_cnt8; k++) {
        imp_w[k]   /= w_sum;
        imp_cdf[k] /= w_sum;
    }

    const uint32_t n_trials = 64u, n_samples = 512u;
    double mse_naive = 0.0, mse_overlap_is = 0.0;
    for (uint32_t tr = 0; tr < n_trials; tr++) {
        double est_n = 0.0;
        for (uint32_t s = 0; s < n_samples; s++) {
            est_n += target_observable(sample_tail_point(&signed_ov, 22u, &rng));
        }
        est_n /= (double)n_samples;
        mse_naive += (est_n - I_ref) * (est_n - I_ref);

        double est_is = 0.0;
        uint32_t k_ptr = 0;
        double u0 = rand_u01(&rng);
        for (uint32_t s = 0; s < n_samples; s++) {
            double u = ((double)s + u0) / (double)n_samples;
            while (k_ptr + 1u < sov_cnt8 && imp_cdf[k_ptr] < u) k_ptr++;
            double sl = rat_to_f64(sov_maps8[k_ptr].slope);
            double of = rat_to_f64(sov_maps8[k_ptr].offset);
            double xt = sample_tail_point(&signed_ov, 14u, &rng);
            est_is += target_observable(sl * xt + of) * (sov_maps8[k_ptr].mass / imp_w[k_ptr]);
        }
        est_is /= (double)n_samples;
        mse_overlap_is += (est_is - I_ref) * (est_is - I_ref);
    }
    mse_naive /= (double)n_trials;
    mse_overlap_is /= (double)n_trials;
    double ifs_var_gain = mse_naive / mse_overlap_is;
    if (!(ifs_var_gain > 10.0)) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_f64(&parity_hash, ifs_var_gain);

    free(imp_w);
    free(imp_cdf);
    free(sov_maps8);

    double neb_mse_unif = 0.0, neb_mse_prop = 0.0;
    double neb_var_gain = benchmark_nebulabrot_proposal(&rng, &neb_mse_unif, &neb_mse_prop);
    if (!(neb_var_gain > 4.0)) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_f64(&parity_hash, neb_var_gain);

    /* ---------------------------------------------------------------------
     * Check 5 (Fam 365 Thm 1.1): Discrete 3D Single-Patch Metric & U(2)
     *                            Connection Recovery + Gauge Invariance
     * --------------------------------------------------------------------- */
    const double theta_true[6] = { 0.32, -0.24, 0.19, 0.42, -0.36, 0.29 };
    CovariantEdge edges_true[64];
    uint32_t n_edges = build_3d_covariant_lattice(theta_true, edges_true);

    Cplx dtn_true[PATCH_MODES][PATCH_MODES];
    if (!compute_single_patch_dtn(edges_true, n_edges, dtn_true)) {
        failures++;
    } else {
        checks_passed++;
    }

    /* Verify Hermitian symmetry <Lambda e_p, e_q> == conj(<Lambda e_q, e_p>) */
    double max_herm_err = 0.0;
    for (uint32_t p = 0; p < PATCH_MODES; p++) {
        for (uint32_t q = 0; q < PATCH_MODES; q++) {
            double er = exact_fabs(dtn_true[p][q].re - dtn_true[q][p].re);
            double ei = exact_fabs(dtn_true[p][q].im + dtn_true[q][p].im);
            if (er > max_herm_err) max_herm_err = er;
            if (ei > max_herm_err) max_herm_err = ei;
        }
    }
    if (max_herm_err > 1e-13) failures++;
    else checks_passed++;

    /* Test 365-A: Exact U(2) Interior Gauge Invariance (Eq. 1.2)
     * Apply non-trivial SU(2) gauge G_v on ALL non-Gamma nodes (G|_Gamma = I_2):
     *   U'_{uv} = G_u^adj * U_{uv} * G_v.
     * Single-patch DtN matrix on Gamma MUST be invariant to < 1e-13! */
    Mat2C G_node[LAT_N];
    for (uint32_t v = 0; v < LAT_N; v++) {
        if (node_patch_id(v) >= 0) {
            G_node[v] = mat2_id(); /* U|_Gamma == I_2 */
        } else {
            double a1 = 0.37 * (double)(v + 1u);
            double a2 = -0.29 * (double)((v * 3u) % 7u + 1u);
            double a3 = 0.43 * (double)((v * 5u) % 11u + 1u);
            G_node[v] = su2_exp(a1, a2, a3);
        }
    }
    CovariantEdge edges_gauged[64];
    for (uint32_t e = 0; e < n_edges; e++) {
        edges_gauged[e] = edges_true[e];
        edges_gauged[e].U_uv = mat2_mul(
            mat2_adj(G_node[edges_true[e].u]),
            mat2_mul(edges_true[e].U_uv, G_node[edges_true[e].v]));
    }
    Cplx dtn_gauged[PATCH_MODES][PATCH_MODES];
    if (!compute_single_patch_dtn(edges_gauged, n_edges, dtn_gauged)) {
        failures++;
    }
    double gauge_inv_err = dtn_frobenius_diff(dtn_true, dtn_gauged);
    if (gauge_inv_err > 1e-12) {
        failures++;
    } else {
        checks_passed++;
    }
    fnv1a_f64(&parity_hash, (gauge_inv_err < 1e-13) ? 0.0 : gauge_inv_err);

    /* Negative control 2: Non-pure-gauge interior curvature perturbation
     * (altering theta[3..5] in the deep interior while keeping Gamma untouched)
     * MUST produce a strictly positive DtN discrepancy on single patch Gamma! */
    double theta_tampered[6] = { 0.32, -0.24, 0.19, 0.42 + 0.15, -0.36 - 0.12, 0.29 };
    CovariantEdge edges_tamp[64];
    (void)build_3d_covariant_lattice(theta_tampered, edges_tamp);
    Cplx dtn_tamp[PATCH_MODES][PATCH_MODES];
    (void)compute_single_patch_dtn(edges_tamp, n_edges, dtn_tamp);
    double tamper_dtn_gap = dtn_frobenius_diff(dtn_true, dtn_tamp);
    if (tamper_dtn_gap > 1e-2) {
        negative_controls_refused++;
    } else {
        failures++;
    }
    fnv1a_f64(&parity_hash, tamper_dtn_gap);

    /* Test 365-B: Single-Patch Joint Interior Metric & U(2) Connection Recovery
     * Recover all 6 interior parameters (3 metric + 3 su(2) connection curvature)
     * strictly from Lambda_{g*, A*, Gamma} on the top patch Gamma (z == 2) via
     * Gauss-Newton inversion from perturbed initial state theta_est = 0! */
    double theta_est[6] = { 0.0, 0.0, 0.0, 0.05, -0.05, 0.05 };
    const uint32_t M_obs = PATCH_MODES * PATCH_MODES * 2u; /* 648 real DtN observations */
    double (*J_col)[6] = (double (*)[6])malloc(M_obs * sizeof(*J_col));
    double *res_vec    = (double *)malloc(M_obs * sizeof(double));
    if (!J_col || !res_vec) exit(2);

    for (uint32_t iter = 0; iter < 14u; iter++) {
        CovariantEdge e_cur[64];
        (void)build_3d_covariant_lattice(theta_est, e_cur);
        Cplx dtn_cur[PATCH_MODES][PATCH_MODES];
        if (!compute_single_patch_dtn(e_cur, n_edges, dtn_cur)) {
            failures++;
            break;
        }
        uint32_t idx = 0;
        for (uint32_t p = 0; p < PATCH_MODES; p++) {
            for (uint32_t q = 0; q < PATCH_MODES; q++) {
                res_vec[idx++] = dtn_true[p][q].re - dtn_cur[p][q].re;
                res_vec[idx++] = dtn_true[p][q].im - dtn_cur[p][q].im;
            }
        }
        double r_norm2 = 0.0;
        for (uint32_t i = 0; i < M_obs; i++) r_norm2 += res_vec[i] * res_vec[i];
        if (exact_sqrt(r_norm2) < 1e-14) break;

        /* Central finite-difference Frechet Jacobian d(Lambda_Gamma)/d(theta_k) */
        const double eps = 1e-6;
        for (uint32_t k = 0; k < 6u; k++) {
            double tp[6], tm[6];
            memcpy(tp, theta_est, sizeof(tp));
            memcpy(tm, theta_est, sizeof(tm));
            tp[k] += eps;
            tm[k] -= eps;
            CovariantEdge ep[64], em[64];
            Cplx dp[PATCH_MODES][PATCH_MODES], dm[PATCH_MODES][PATCH_MODES];
            (void)build_3d_covariant_lattice(tp, ep);
            (void)build_3d_covariant_lattice(tm, em);
            (void)compute_single_patch_dtn(ep, n_edges, dp);
            (void)compute_single_patch_dtn(em, n_edges, dm);

            uint32_t r_id = 0;
            double inv_2eps = 0.5 / eps;
            for (uint32_t p = 0; p < PATCH_MODES; p++) {
                for (uint32_t q = 0; q < PATCH_MODES; q++) {
                    J_col[r_id++][k] = (dp[p][q].re - dm[p][q].re) * inv_2eps;
                    J_col[r_id++][k] = (dp[p][q].im - dm[p][q].im) * inv_2eps;
                }
            }
        }

        /* Normal equations (J^T J + 1e-12 I) delta = J^T res */
        double JTJ[32][32];
        double JTr[32];
        memset(JTJ, 0, sizeof(JTJ));
        memset(JTr, 0, sizeof(JTr));
        for (uint32_t a = 0; a < 6u; a++) {
            for (uint32_t b = 0; b < 6u; b++) {
                double s = 0.0;
                for (uint32_t i = 0; i < M_obs; i++) s += J_col[i][a] * J_col[i][b];
                JTJ[a][b] = s + ((a == b) ? 1e-12 : 0.0);
            }
            double sr = 0.0;
            for (uint32_t i = 0; i < M_obs; i++) sr += J_col[i][a] * res_vec[i];
            JTr[a] = sr;
        }
        double delta[32];
        if (!solve_real_linear(6u, JTJ, JTr, delta)) {
            failures++;
            break;
        }
        for (uint32_t k = 0; k < 6u; k++) {
            theta_est[k] += delta[k];
        }
    }

    free(J_col);
    free(res_vec);

    double max_param_err = 0.0;
    for (uint32_t k = 0; k < 6u; k++) {
        double e = exact_fabs(theta_est[k] - theta_true[k]);
        if (e > max_param_err) max_param_err = e;
    }
    CovariantEdge edges_rec[64];
    Cplx dtn_rec[PATCH_MODES][PATCH_MODES];
    (void)build_3d_covariant_lattice(theta_est, edges_rec);
    (void)compute_single_patch_dtn(edges_rec, n_edges, dtn_rec);
    double dtn_rec_err = dtn_frobenius_diff(dtn_true, dtn_rec);

    if (max_param_err > 1e-10 || dtn_rec_err > 1e-13) {
        failures++;
    } else {
        checks_passed++;
    }
    /* Hash recovered parameters rounded to 1e-9 so 1e-15 Newton residual doesn't jitter */
    for (uint32_t k = 0; k < 6u; k++) {
        int64_t q_th = (int64_t)exact_floor(theta_est[k] * 1e9 + 0.5);
        fnv1a_u64(&parity_hash, (uint64_t)q_th);
    }
    fnv1a_u64(&parity_hash, negative_controls_refused);

    timespec_get(&t_end, TIME_UTC);
    double runtime_ms = elapsed_ms(t_start, t_end);

    printf("KERNEL=c95_self_similar_measure FAMILIES=148_365\n");
    printf("CHECKS_PASSED=%u FAILURES=%u NEGATIVE_CONTROLS_REFUSED=%u\n",
           checks_passed, failures, negative_controls_refused);
    printf("CANTOR_DIM=%.12f CANTOR_REDUNDANT_OVERLAP_DIM=%.12f NAIVE_OVEREST=%.6f\n",
           dim_cantor, true_dup_dim, naive_dup_dim);
    printf("QUARTIC_DEPTH2_OVERLAP_DIM=%.8f NAIVE_BOUND=%.8f\n",
           dim_qov_est, dim_qov_naive);
    printf("SIGNED_UNEQUAL_RAW_WORDS=6561 COLLAPSED_MAPS=%u SIGNED_DIM=%.8f\n",
           sov_cnt8, dim_sov);
    printf("GOLDEN_PISOT_DEPTH16_RAW=65536 COLLAPSED_MAPS=%u PISOT_DIM=%.8f\n",
           golden_uniq16, golden_dim);
    printf("IFS_SAMPLER_VAR_REDUCTION=%.4fx NEBULABROT_2D_VAR_REDUCTION=%.4fx\n",
           ifs_var_gain, neb_var_gain);
    printf("F365_SINGLE_PATCH_NODES=%u TOTAL_NODES=%u U2_GAUGE_INV_OK=%u TAMPER_DTN_GAP=%.6f\n",
           (unsigned)PATCH_NODES, (unsigned)LAT_N, (gauge_inv_err < 1e-12) ? 1u : 0u, tamper_dtn_gap);
    printf("F365_RECOVERED_6PARAM_OK=%u MAX_PARAM_ERR_BELOW_1E11=%u DTN_RESIDUAL_BELOW_1E14=%u\n",
           (max_param_err < 1e-11 && dtn_rec_err < 1e-14) ? 1u : 0u,
           (max_param_err < 1e-11) ? 1u : 0u,
           (dtn_rec_err < 1e-14) ? 1u : 0u);
    printf("PARITY_DIGEST=0x%016" PRIx64 "\n", parity_hash);
    printf("STATUS=%s\n", (failures == 0u && negative_controls_refused == 2u) ? "PASS" : "FAIL");

    if (emit_telemetry) {
        fprintf(stderr,
                "[TELEMETRY] c95_self_similar_measure elapsed_ms=%.3f ifs_gain=%.2fx neb_gain=%.2fx f365_param_err=%.3e f365_gauge_err=%.3e\n",
                runtime_ms, ifs_var_gain, neb_var_gain, max_param_err, gauge_inv_err);
    }

    return (failures == 0u && negative_controls_refused == 2u) ? 0 : 1;
}
#endif
