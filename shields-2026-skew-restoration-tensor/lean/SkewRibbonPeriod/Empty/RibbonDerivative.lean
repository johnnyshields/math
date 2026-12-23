-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/RibbonDerivative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/RibbonDerivative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/RibbonDerivative.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.TopSign
import SkewRibbonPeriod.Empty.AreaLaw
import SkewGluing.CellProfile
import SkewGluing.CellSchur

/-!
# The weighted derivative of a ribbon Schur function

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `lem:weighted-peeling`): for a ribbon `T` with `m ≥ 2` cells and `n + 1` rows,
`V_{m-1} s_T = (-1)^n h_1`.

A ribbon profile has every adjacent overlap minus one equal to zero.  The Jacobi--Trudi board then
has `ξ_{i+1} = ζ_i`, the minor omitting the top row and last column is unitriangular, and the only
marked entry of `V_{m-1}` that survives is the top-right corner, of index `m`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- The cofactor of the top-right entry of a ribbon board is `(-1)^n`. -/
theorem cof_top_right_ribbon {n : ℕ} (P : Profile n) (hg : ∀ j, P.g j = 0) :
    boardCof P.xi P.zeta 0 (Fin.last n) = (-1) ^ n := by
  unfold boardCof
  rw [cof_eq_updateRow, ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, Fin.val_last, zero_add]
  have hdet : ((boardMat P.xi P.zeta).submatrix (0 : Fin (n + 1)).succAbove
      (Fin.last n).succAbove).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero,
        Fin.succAbove_last]
      have := P.xi_succ_sub_zeta_castSucc i
      rw [hg i] at this
      rw [show P.xi i.succ - P.zeta i.castSucc = 0 by omega]
      exact complete_zero
    · intro i j hij
      simp only [Matrix.submatrix_apply, boardMat, Matrix.of_apply, Fin.succAbove_zero,
        Fin.succAbove_last]
      have h1 := P.xi_succ_sub_zeta_castSucc i
      rw [hg i] at h1
      have h2 : P.zeta i.castSucc < P.zeta j.castSucc :=
        P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij)
      exact complete_of_neg (by omega)
  rw [hdet, mul_one]

/-- **Ribbon derivative.**  For a ribbon profile (all adjacent overlaps minus one zero) with
`n + 1` rows and span `m ≥ 2`, `V_{m-1} s = (-1)^n h_1`. -/
theorem weightDer_ribbon {n : ℕ} (P : Profile n) (hg : ∀ j, P.g j = 0) {m : ℕ} (hm2 : 2 ≤ m)
    (hm : (m : ℤ) = P.xi 0 - P.zeta (Fin.last n)) :
    weightDer (m - 1) P.schur = (-1 : CompleteRing) ^ n * MvPolynomial.X 1 := by
  have hL : 1 ≤ m - 1 := by omega
  rw [← boardDet_profile, weightDer_boardDet hL]
  have hz : ∀ i j : Fin (n + 1), (i ≠ 0 ∨ j ≠ Fin.last n) →
      (((P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ) : ℤ) : ℚ)) •
        (complete (P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ)) * boardCof P.xi P.zeta i j) = 0 := by
    intro i j hij
    have h1 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 : P.zeta (Fin.last n) ≤ P.zeta j := P.zeta_strictAnti.antitone (Fin.le_last j)
    by_cases hneg : P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ) < 0
    · rw [complete_of_neg hneg]; simp
    by_cases hz0 : P.xi i - P.zeta j - ((m - 1 : ℕ) : ℤ) = 0
    · rw [hz0]; simp
    exfalso
    have h3 : P.xi i = P.xi 0 ∧ P.zeta j = P.zeta (Fin.last n) := by omega
    rcases hij with hi | hj
    · exact hi (P.xi_strictAnti.injective h3.1)
    · exact hj (P.zeta_strictAnti.injective h3.2)
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [Finset.sum_eq_single (Fin.last n)]
    · have e : P.xi 0 - P.zeta (Fin.last n) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
      rw [e, cof_top_right_ribbon P hg, complete_of_pos (by norm_num : (0 : ℤ) < 1)]
      simp [mul_comm]
    · intro j _ hj; exact hz 0 j (Or.inr hj)
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    exact hz i j (Or.inl hi)
  · simp

/-- Consecutive rows of a ribbon share at most one column. -/
theorem IsRibbon.rowOverlap_le_one {T : Diagram} (hT : GaugeExample.IsRibbon T) (a : ℤ) :
    rowOverlap T a ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb, b', hb', hne⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_inter, mem_rowCols] at hb hb'
  have key : ∀ b b' : ℤ, b < b' → (a, b) ∈ T → (a + 1, b') ∈ T → False := by
    intro b b' hbb h1 h2
    have hmem := hT.1.1 (a, b) h1 (a + 1, b') h2 (by simp) hbb.le
    apply hT.2 (a, b) h1
    refine ⟨?_, ?_, ?_⟩
    · have := hmem a (by simp) (b + 1) (by simp; omega)
      simpa [Prod.ext_iff] using this
    · have := hmem (a + 1) (by simp) b (by simp; omega)
      simpa [Prod.ext_iff] using this
    · have := hmem (a + 1) (by simp) (b + 1) (by simp; omega)
      simpa [Prod.ext_iff] using this
  rcases lt_or_gt_of_ne hne with h | h
  · exact key b b' h hb.1 hb'.2
  · exact key b' b h hb'.1 hb.2

/-- **A ribbon is a translate of a profile diagram with all overlaps minus one zero**, with as many
rows as the ribbon and span equal to its number of cells. -/
theorem IsRibbon.exists_profile {T : Diagram} (hT : GaugeExample.IsRibbon T) :
    ∃ (n : ℕ) (P : Profile n), (∀ j, P.g j = 0) ∧ n + 1 = numRows T ∧
      (T.card : ℤ) = P.xi 0 - P.zeta (Fin.last n) ∧ cellSchur T = P.schur := by
  have hTc := hT.1
  obtain ⟨hn, -, hg⟩ := cellProfile_spec hTc
  refine ⟨(cellProfile T).1, (cellProfile T).2, ?_, hn, ?_, cellSchur_of_isConnectedSkew hTc⟩
  · intro j
    have h1 := hg j
    have h2 := IsRibbon.rowOverlap_le_one hT (topRow T + (j : ℕ))
    omega
  · obtain ⟨v, hv⟩ := hTc.exists_translate_cells
    have hspan : (span T : ℤ) = (cellProfile T).2.xi 0 := by
      have h1 := congrArg span hv
      rw [span_translate] at h1
      rw [h1]; exact Profile.span_cells _
    have hcard : T.card = span T := by
      unfold span contents
      exact (Finset.card_image_of_injOn
        (fun a ha b hb h => IsRibbon.content_injOn hT ha hb h)).symm
    rw [hcard, hspan, Profile.zeta_last]; ring

/-- **Ribbon derivative for diagrams**: `V_{m-1} s_T = (-1)^{rows T - 1} h_1` for a ribbon with
`m ≥ 2` cells. -/
theorem weightDer_cellSchur_ribbon {T : Diagram} (hT : GaugeExample.IsRibbon T) (hm : 2 ≤ T.card) :
    weightDer (T.card - 1) (cellSchur T) =
      (-1 : CompleteRing) ^ (numRows T - 1) * MvPolynomial.X 1 := by
  obtain ⟨n, P, hg, hn, hcard, hs⟩ := IsRibbon.exists_profile hT
  rw [hs, weightDer_ribbon P hg hm hcard]
  congr 2
  omega

end SkewRibbonPeriod
