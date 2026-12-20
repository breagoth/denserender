# denserender mark primitive

the denserender mark is the binary fresnel zone plate through its fifth zone. the plate is the pattern `t(r) = sign sin(π r² / r_1²)`, and the mark draws its first five zone boundaries as circles in one evenodd path.

## frame

- viewbox `0 0 512 512`, one `<path id="mark">` with `fill-rule="evenodd"`, five circles centered on `(256, 256)`
- fill `#000000` in `assets/mark.svg` and `#ffffff` in `assets/mark-dark.svg`
- ink width `377`, with zone 5 closing at radius `188.5`

## construction

- `sin(π r² / r_1²)` changes sign where `r² / r_1²` is an integer, so boundary `n` sits at `r_n = r_1 √n`, and the sign is positive in zones 1, 3 and 5
- `r_1 = 377 / (2 √5) = 84.300`, and the five boundaries fall at `84.300`, `119.218`, `146.011`, `168.600` and `188.500`
- every zone holds the same area `π r_1² = 22,325.571`, so ink zones 1, 3 and 5 cover three fifths of the disc
- zone widths run `84.300` (the central radius), `34.918`, `26.794`, `22.588` and `19.900`; zone `n` has width `r_1 (√n - √(n - 1))`, which narrows as `r_1 / (2 √n)`
- five zones are the fewest that show the narrowing across two rings; the outer ring's width of `19.900` is the narrowing itself
- evenodd parity counts the circles that enclose a point, and the count is odd in zones 1, 3 and 5, the zones the plate passes, so the svg fill rule computes the plate's transmission directly

## readings

- a zone plate focuses light by diffraction, a lens made of exact rings, the optics behind analytic glass shells and depth of field
- the plate continues through every `n` with ever narrower zones, which makes it the classic test figure for resolution; a raster of pitch `p` holds the plate out to `n = (r_1 / 2p)²`, and an analytic renderer draws it whole at every size
- the concentric rings carry the reticle of the earlier denserender mark forward

## checks

- resvg renders the mark at 512, 64 and 32 px on `#ffffff` and `#000000`; the rings hold as separate bands at 64 px and above, and at 32 px the two outer rings approach one pixel, where the raster begins to alias the plate as the construction predicts
- rendered ink covers `0.2559` of the 512 px canvas, and three fifths of the disc gives `0.2555`
- the dark file differs from the light file in its fill value alone
