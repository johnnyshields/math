-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/Convention.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Chart.MarkedFloor

/-!
# Index convention of the marked-band matrix, and what it forces

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`,
`eq:weighted-seam-ribbon`).

Convention, fixed by `CellCut/BoardMatrix.lean`: the board matrix has entry
`h_{x - y}` at row `x` (a first-list beta) and column `y` (a second-list beta), `h_j = 0` for
`j < 0`.  A beta in band `a` with residue `r` is `a g + r`; a marked residue is `r ≤ u < g`.  The
entry at row `(a, r)` and column `(b, r')` is `h_{(a - b) g + r - r'}`, which vanishes whenever
`a < b`, because `(a - b) g + r - r' ≤ u - g < 0`.  The port `x_j = h_{j g + u}` is the entry at
row residue `u` and column residue `0` with `a - b = j`, so `j ≥ 1` couples a band to a strictly
earlier one and `x_0 = h_u` lies inside a diagonal block.

`det_eq_of_agree_diagonal` records what the convention gives when every diagonal band block is
square, applied to the reversed band number `Fin.rev ∘ band` (the matrix vanishes from earlier to
later bands): the determinant then depends on the diagonal blocks alone, so no port `x_j` with
`j ≥ 1` can appear.  The marked matrix of the coincident source is not of that form: its end
column `τ` sits in band `0` and its end row `L g + τ` in band `L`, so the first and last diagonal
band blocks are rectangular, and the ports enter through the corner (`ChartBorder.lean`,
`BandBorder.lean`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two matrices vanishing from a band to a strictly lower band and agreeing on the diagonal band
blocks have the same determinant, whatever they carry below the diagonal blocks. -/
theorem det_eq_of_agree_diagonal {L : ℕ} (M N : Matrix ι ι R) (band : ι → Fin (L + 1))
    (hM : ∀ i j, band j < band i → M i j = 0) (hN : ∀ i j, band j < band i → N i j = 0)
    (hd : ∀ i j, band i = band j → M i j = N i j) : M.det = N.det := by
  rw [det_band_triangular M band hM, det_band_triangular N band hN]
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1
  ext ⟨i, hi⟩ ⟨j, hj⟩
  exact hd i j (hi.trans hj.symm)

end SkewRibbonPeriod
