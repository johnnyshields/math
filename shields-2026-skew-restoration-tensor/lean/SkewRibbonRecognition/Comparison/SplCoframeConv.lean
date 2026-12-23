-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplCoframeConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplCoframeConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplCoframeConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLambdaOne
import SkewRibbonRecognition.Comparison.SplOrderOneBridge
import SkewRibbonRecognition.Endpoints.EndpointScalarWrapper

/-!
# The coframe polynomials over the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: the right coframe
polynomial `coframeOf fracLetters (betaDiagramOf P)` of the endpoint tail identity has coefficient
`gfullK hΛK P a` at the position `a` (`coeff_rightCoframe_eq_gfullK`); the letters agree
(`letterOf_fracLetters`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Endpoints Polynomial

theorem fracLetters_eq (k : ℕ) : fracLetters k = hΛK (k : ℤ) := by
  unfold fracLetters hΛK lambdaLetters
  rw [hh_natCast]

theorem letterOf_fracLetters (k : ℤ) : letterOf fracLetters k = hΛK k := by
  unfold letterOf
  split_ifs with h
  · exact (hΛK_neg h).symm
  · rw [fracLetters_eq]; congr 1; omega

/-- **The right coframe vector over the letters of `Λ` is `cofaceGK hΛK`.** -/
theorem coframeVecOf_fracLetters {n : ℕ} (P : Profile n) (j : Fin n) :
    coframeVecOf fracLetters (betaDiagramOf P) j = cofaceGK hΛK P j := by
  unfold coframeVecOf cofaceGK
  congr 1
  have e1 : properMatrixOf fracLetters (betaDiagramOf P) =
      jtK hΛK (properRows P) (properCols P) := by
    refine Matrix.ext fun i j => ?_
    simp only [properMatrixOf, jtK, Matrix.of_apply, betaDiagramOf, properRows, properCols]
    exact letterOf_fracLetters _
  have e2 : topVecOf fracLetters (betaDiagramOf P) = fun i => hΛK (properRows P i) := by
    funext i
    simp only [topVecOf, betaDiagramOf, properRows]
    rw [Profile.zeta_last, sub_zero]
    exact (letterOf_fracLetters _).trans rfl
  rw [e1, e2]

/-- **The coefficient of the right coframe polynomial is `gfullK`.** -/
theorem coeff_coframeOf_eq_gfullK {n : ℕ} (P : Profile n) (a : ℕ) :
    (coframeOf fracLetters (betaDiagramOf P)).coeff a = gfullK hΛK P (a : ℤ) := by
  classical
  have hpos : ∀ j : Fin n, colPos (betaDiagramOf P) j = (P.zeta j.castSucc).toNat := by
    intro j
    simp only [colPos, betaDiagramOf]
    rw [Profile.zeta_last, sub_zero]
  unfold coframeOf
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases ha : a = 0
  · subst ha
    have : ∀ j : Fin n, (if 0 = colPos (betaDiagramOf P) j then
        coframeVecOf fracLetters (betaDiagramOf P) j else 0) = 0 := by
      intro j
      rw [if_neg]
      rw [hpos j]
      have := zeta_castSucc_ne_zero P j
      have h2 := P.zeta_nonneg j.castSucc
      omega
    rw [Finset.sum_eq_zero fun j _ => this j]
    simp [gfullK_zero]
  · rw [if_neg ha, zero_add]
    unfold gfullK
    rw [if_neg (by exact_mod_cast ha)]
    by_cases hex : ∃ j : Fin n, P.zeta j.castSucc = (a : ℤ)
    · rw [dif_pos hex]
      rw [Finset.sum_eq_single hex.choose]
      · rw [if_pos, coframeVecOf_fracLetters]
        rw [hpos, hex.choose_spec]; simp
      · intro j _ hj
        rw [if_neg]
        intro hja
        apply hj
        have h1 : P.zeta j.castSucc = (a : ℤ) := by
          rw [hpos] at hja
          have h2 := P.zeta_nonneg j.castSucc
          omega
        exact Fin.castSucc_injective _ (P.zeta_strictAnti.injective (h1.trans hex.choose_spec.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hex]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro hja
      apply hex
      refine ⟨j, ?_⟩
      rw [hpos] at hja
      have h2 := P.zeta_nonneg j.castSucc
      omega

end SkewRibbonRecognition
