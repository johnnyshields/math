-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorKappa.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorKappa.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorKappa.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorData
import SkewRibbonPeriod.Aligned.Lift.NumeratorCuts

/-!
# The proper coefficient of a numerator is prime to the selected prime

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Its proper
corners are products of regular determinants and nonzero component corners, hence nonzero in the
residue field", in the form `link_trunc` consumes (`hκ`).

For a profile `Pn` of top label `jq + u` whose complementary minor is prime to `Q`, the derivative
of `s_Pn` at the pivot `x_j` is prime to `Q` (`numerator_kappa`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **The proper coefficient of a numerator is prime to the prime.** -/
theorem numerator_kappa {η : MarkedInner} (hη : η.IsLegal) {j : ℕ} (hj : 1 ≤ j) {Q : Lambda}
    (hQ : Prime Q) {m : ℕ} (Pn : Profile m)
    (htop : ((j * η.period.toNat + η.width : ℕ) : ℤ) = Pn.xi 0)
    (hmin : ¬ Q ∣ betaDet (fun i : Fin m => Pn.xi i.succ) (fun i : Fin m => Pn.zeta i.castSucc)) :
    ¬ Q ∣ pderiv ((pivotSystemOfMark hη).x j) Pn.schur := by
  have hd : (((pivotSystemOfMark hη).x j : ℕ+) : ℤ) = Pn.xi 0 := by
    rw [← htop, pivotSystemOfMark_x hη hj]
  exact pderiv_top_prime Pn hQ hd hmin

end SkewRibbonPeriod
