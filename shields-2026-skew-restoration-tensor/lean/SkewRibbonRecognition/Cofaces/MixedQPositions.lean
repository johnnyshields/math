-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedQPositions.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedQPositions.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedQPositions.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceSupport
import SkewRibbonRecognition.Cofaces.ActiveProducers

/-!
# The position conditions of `MixedCF0` from the nonvanishing of `Q`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:CF0`: for `0 < a < N = span J` the
numerator coefficient `Q_a = mixedQ J a` of the rotated profile is nonzero exactly when `N - a`
is not a column of `J`.  Hence the position conditions of `MixedCF0` (`N - (k + ε) ∉ Y_J`) follow
from `η Q_{k+ε} ≠ 0`.

* `mixedQ_ne_zero_iff`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- `Q_a ≠ 0` iff `N - a` is not a column of `J`, for `0 < a < N`.

Remaining for `MixedCF0` (not built; waits on the cutoff-equation family): (1) a point of the
mixed chart with prescribed outside coordinates `c_b = G_b / g_t` (`lambda_point_mixed_base` fixes
only the alphabet on `[0, N_J]`); (2) the separation of the outside-dependent part
`∑ q_b c_b` from the intercept and the clock term in `mixedPointValue_coface` against
`mixed_GG_linear_point`, using that `η` and `R` depend on the point only through the alphabet;
(3) a first-order intercept premise `Pβ / Q + R Z = 0` at order 1, from the cutoff equations
(`ph:intercept-exclusion`). -/
theorem mixedQ_ne_zero_iff {J : Diagram} (hJ : IsConnectedSkew J) (a : ℤ) (h0 : 0 < a)
    (hN : a < (span J : ℤ)) : mixedQ J a ≠ 0 ↔ (span J : ℤ) - a ∉ betaY J := by
  have hspan := Comparison.span_eq_xi_zero hJ
  have hr0 : (cellProfile J).2.rotate.xi 0 = (cellProfile J).2.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  unfold mixedQ
  rw [cofaceP_ne_zero_iff (cellProfile J).2.rotate a h0 (by omega)]
  constructor
  · intro h hy
    obtain ⟨j, hj⟩ := Endpoints.mem_betaY_iff.mp hy
    exact h j.rev (by rw [Profile.xi_rotate, Fin.rev_rev, hj]; omega)
  · intro h i hi
    apply h
    exact Endpoints.mem_betaY_iff.mpr ⟨i.rev, by rw [Profile.xi_rotate] at hi; omega⟩

end SkewRibbonRecognition
