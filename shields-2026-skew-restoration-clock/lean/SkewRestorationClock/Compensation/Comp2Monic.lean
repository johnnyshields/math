/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Operators.CornerBridge
import SkewRestorationClock.Windows.BordersWinTangent

/-!
# The prime of a maximum whole and its monic

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `eq:lifts`, `lem:free-action`): "Thus both inputs fix all the needed source row
coordinates. ... These directions therefore fix the monic of every corresponding chart through `E`."

For the profile `P` of a connected whole with at least two rows and `L` its top letter,
`chi_eq_schur_div_pderiv` gives `[z^{span}] V_P = s_P / ∂_{h_L} s_P`.  With the prime `f = s_P`,
which is linear in `h_L` with leading coefficient `c = ∂_{h_L} s_P ≠ 0` free of `h_L`
(`det_jtInc_decomp`), a direction `D` that fixes the border value (`D [z^{span}] V_P = 0`, the
conclusion of `Strip.deriv_chi_lift`) keeps the normal: `D f` is small at `f`
(`tangent_of_border_value`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon

/-- **A direction fixing the border value of a whole is tangent to the normal of its prime.**  `D`
is a derivation of `Frac Λ` with `D g` integral at the prime for `g = ∂_{h_L} f`. -/
theorem tangent_of_border_value {m : ℕ} (P : Profile (m + 1)) (L : ℕ+)
    (hL : (L : ℕ) = SkewGluing.span P.cells) {R : Lambda}
    (hlin : P.schur = MvPolynomial.pderiv L P.schur * MvPolynomial.X L + R) (hc : MvPolynomial.pderiv L P.schur ≠ 0)
    (hcL : L ∉ (MvPolynomial.pderiv L P.schur).vars) (hR : L ∉ R.vars) (hf : Prime P.schur)
    (D : DerOn LambdaField)
    (hD : D (PowerSeries.coeff (Prof.span P)
      (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) = 0)
    (hloc : FLoc P.schur (D (algebraMap Lambda LambdaField (MvPolynomial.pderiv L P.schur)))) :
    FSmall P.schur (D (algebraMap Lambda LambdaField P.schur)) := by
  refine fsmall_deriv_of_chi_zero hf (S := L) (coeff_not_mem_span hlin hc hcL hR) D ?_ hloc
  rw [← chi_eq_schur_div_pderiv P L hL]
  exact hD

end SkewRestorationClock.Compensation
