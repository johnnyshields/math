/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1
import SkewRibbonRecognition.Cofaces.AdjDiffNeutral
import SkewRibbonRecognition.Children.SplMatrixPowersInst
import SkewRibbonRecognition.Comparison.LandingStageC5Half

/-!
# The box array of the half-turn difference is `adjDiff`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: for a profile `P` with
`P.xi 0 = M` and its half-turn `P.rotate`, the natural-indexed difference array
`evalOne (absAdj P j k − absAdj P.rotate j k)`, restricted to the box `1 ≤ j ≤ M`, `0 ≤ k < M`
(`boxArr`), is `adjDiff κ M G C` with `G`, `C` the coframes of `P` and `P.rotate`
(`boxArr_diff_eq_adjDiff`).  The two sides also agree off the box because the coframes vanish
from `M` on.

**Vacuous at the landing letters.**  The hypothesis that the full Jacobi-Trudi determinant vanishes
at `hMix L s` cannot hold there (the evaluated determinant is nonzero), so this file's statements
hold only at letters where it does; the landing uses the neutral-letter versions
(`matrixPowers_landing_neutral`, `matrixPowers_final_neutral`, `hGC_neutral'`, `q1Raw_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Matrix Finset Polynomial

variable {L : LandingData}

theorem coeff_coframeOf_rotate_top (s : ℕ) {n : ℕ} (P : Profile n) {k : ℕ}
    (hk : (P.xi 0).toNat ≤ k) :
    (coframeOf (hMix L s) (betaDiagramOf P.rotate)).coeff k = 0 := by
  refine coeff_coframeOf_eq_zero_of_top_le P.rotate _ ?_
  rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; simpa using hk

theorem boxArr_diff_eq_adjDiff (s : ℕ) {n : ℕ} (P : Profile n) (M : ℕ) (hM : P.xi 0 = M)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf P)).det = 0) :
    boxArr M (fun j k => evalOne (landingEvMix L s) (absAdj P (j : ℤ) (k : ℤ) -
        absAdj P.rotate (j : ℤ) (k : ℤ))) =
      SkewRibbonRecognition.adjDiff (cornerOf (hMix L s) (betaDiagramOf P)) M
        (fun k => (coframeOf (hMix L s) (betaDiagramOf P)).coeff k)
        (fun k => (coframeOf (hMix L s) (betaDiagramOf P.rotate)).coeff k) := by
  have hMn : (P.xi 0).toNat = M := by rw [hM]; simp
  have hG : ∀ k, M ≤ k → (coframeOf (hMix L s) (betaDiagramOf P)).coeff k = 0 :=
    fun k hk => coeff_coframeOf_eq_zero_of_top_le P _ (by omega)
  have hC : ∀ k, M ≤ k → (coframeOf (hMix L s) (betaDiagramOf P.rotate)).coeff k = 0 :=
    fun k hk => coeff_coframeOf_rotate_top s P (by omega)
  funext j k
  have key := absAdjSpec_diff_eq_adjDiff_neutral P (hMix L s) hT hdet M hM j k
  by_cases hbox : 1 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k < M
  · unfold boxArr
    rw [if_pos hbox]
    beta_reduce
    rw [map_sub, evalOne_absAdj_hMix, evalOne_absAdj_hMix]
    have e1 : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have e2 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    simp only [e1, e2]
    exact key
  · unfold boxArr
    rw [if_neg hbox]
    unfold SkewRibbonRecognition.adjDiff
    split_ifs with hb
    · obtain ⟨h1, h2, h3, h4⟩ := hb
      have hjM : (j = 0) ∨ (k = M) := by omega
      rcases hjM with h0 | h0
      · subst h0
        have e : ((M : ℤ) - 0).toNat = M := by simp
        beta_reduce
        rw [e, hG M le_rfl, hC M le_rfl]; simp
      · subst h0
        have e : ((M : ℤ)).toNat = M := by simp
        beta_reduce
        rw [e, hG M le_rfl, hC M le_rfl]; simp
    · rfl

theorem mixedArray_eq_diff_rotate (hH : HalfTurnPair L) (s j k : ℕ) :
    mixedArray L s j k = evalOne (landingEvMix L s) (absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
      absAdj (cellProfile L.V).2.rotate (j : ℤ) (k : ℤ)) := by
  unfold mixedArray
  rw [cellProfile_of_halfTurn hH]

/-- **The box array of the landing difference array is `adjDiff`.** -/
theorem boxArr_mixedArray_eq_adjDiff (hH : HalfTurnPair L) (s : ℕ) (M : ℕ)
    (hM : (cellProfile L.V).2.xi 0 = M)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det = 0) :
    boxArr M (fun j k => mixedArray L s j k) =
      SkewRibbonRecognition.adjDiff (cornerOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)) M
        (fun k => (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).coeff k)
        (fun k => (coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2.rotate)).coeff k) := by
  have := boxArr_diff_eq_adjDiff (L := L) s (cellProfile L.V).2 M hM hT hdet
  have hfun : (fun j k => mixedArray L s j k) = fun j k : ℕ => evalOne (landingEvMix L s)
      (absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
        absAdj (cellProfile L.V).2.rotate (j : ℤ) (k : ℤ)) := by
    funext j k; exact mixedArray_eq_diff_rotate hH s j k
  rw [hfun]
  exact this

end SkewRibbonRecognition.Comparison
