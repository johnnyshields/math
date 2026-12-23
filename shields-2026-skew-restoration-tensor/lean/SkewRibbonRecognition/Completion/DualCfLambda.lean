-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/DualCfLambda.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/DualCfLambda.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/DualCfLambda.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinDualCf
import SkewRibbonRecognition.Cofaces.CofaceSupport
import SkewRibbonRecognition.Cofaces.TransposeChild

/-!
# The left coframe of the antitranspose is nonzero over the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  Over the letters of `Λ`,
`cf†_x = (-1)^{N-x} ι(P^{rot}_{N-x})` (`cfK_antitranspose_eq`), and the numerator coefficient
`P^{rot}_m` is the coface `cofaceP` of the rotation (`coeff_numerator_cofaceP`), which is nonzero
exactly when `m` is not a row of the rotation (`cofaceP_ne_zero_iff`).  So `cf†_x ≠ 0` for
`0 < N - x < N` with `N - x` not a row of `rotate J`.

* `cfK_antitranspose_ne_zero`.

This is nonvanishing over the generic letters.  The chart alphabet is a specialization of these
letters; nonvanishing there is a separate statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

theorem cfK_antitranspose_ne_zero {J : Diagram} (hJ : IsConnectedSkew J) (x : ℤ)
    (h1 : x < (SkewGluing.span J : ℤ)) (h2 : 0 < x)
    (hrow : ∀ i, (cellProfile (SkewGluing.rotate J)).2.xi i ≠ (SkewGluing.span J : ℤ) - x) :
    cfK hΛK (cellProfile (antitranspose J)).2 x ≠ 0 := by
  rw [cfK_antitranspose_eq hJ x h1.le]
  have hN : (cellProfile (SkewGluing.rotate J)).2.xi 0 = (SkewGluing.span J : ℤ) := by
    rw [← span_eq_xi_zero (isConnectedSkew_rotate hJ)]; exact (congrArg (fun n : ℕ => (n : ℤ)) span_rotate)
  have ha : (((SkewGluing.span J : ℤ) - x).toNat : ℤ) = (SkewGluing.span J : ℤ) - x :=
    Int.toNat_of_nonneg (by omega)
  have hP : (numeratorOfProfile fracLetters (cellProfile (SkewGluing.rotate J)).2).coeff
      ((SkewGluing.span J : ℤ) - x).toNat ≠ 0 := by
    rw [coeff_numerator_cofaceP _ _ (by omega)]
    rw [ha]
    exact (cofaceP_ne_zero_iff _ _ (by omega) (by omega)).mpr hrow
  have hι : lambdaInvol ((numeratorOfProfile fracLetters
      (cellProfile (SkewGluing.rotate J)).2).coeff ((SkewGluing.span J : ℤ) - x).toNat) ≠ 0 :=
    fun h => hP ((map_eq_zero_iff _ (lambdaInvol).injective).mp h)
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hι

end SkewRibbonRecognition
