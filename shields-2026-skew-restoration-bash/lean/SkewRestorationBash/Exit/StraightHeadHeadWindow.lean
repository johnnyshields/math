/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadWindowProduct
import SkewRestorationBash.Exit.StraightHeadNativeBoards

/-!
# A balanced window of the proper square depends only on the words inside it

The determinant of a balanced window `[a, a + m)`, `a ≥ 1`, is the sorted flag-set determinant
of the translated flags, and those flags are the positions where the closed words `X` and `Y`
read one.  Two windows with the same words have the same determinant.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos letterOf)

open scoped Classical in
/-- A balanced window is the translated flag-set determinant on given flag sets `R'`, `C'`. -/
theorem properWindowDet_eq_setDetK_shift {D : Diagram} {n a m : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} (hw : a + m ≤ n + 1)
    (R' C' : Finset (Fin m))
    (hrows : ∀ i : Fin m, i ∈ R' ↔ a + i.val ∈ Set.range (rowPos (chartBeta D)))
    (hcols : ∀ i : Fin m, i ∈ C' ↔ a + i.val ∈ Set.range (colPos (chartBeta D)))
    (hcw : ∀ i, (a ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val < a + m) ↔
      (a ≤ (wholeProperCols (cellProfile D).2 hT i).val ∧
        (wholeProperCols (cellProfile D).2 hT i).val < a + m)) :
    ∃ (k : ℕ) (hR : R'.card = k) (hC : C'.card = k),
      (properWindowRows (cellProfile D).2 hT a (a + m)).card = k ∧
      properWindowDet (cellProfile D).2 hT a (a + m) = setDetK R' C' k hR hC := by
  obtain ⟨k, hR, hC, hdet⟩ := proper_window_det_eq_setDetK (cellProfile D).2 hT a (a + m) hcw
  have eR : properWindowRows (cellProfile D).2 hT a (a + m) = R'.image (shiftFin a hw) := by
    ext x
    simp only [properWindowRows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      have hxa : (wholeProperRows (cellProfile D).2 hT i).val - a < m := by omega
      refine ⟨⟨(wholeProperRows (cellProfile D).2 hT i).val - a, hxa⟩, ?_, ?_⟩
      · rw [hrows]
        refine ⟨i, ?_⟩
        simp only [chartBeta]
        rw [← whole_proper_rows_val_eq _ hT]
        omega
      · apply Fin.ext
        simp only [shiftFin]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [hrows] at hj
      obtain ⟨i, hi⟩ := hj
      simp only [chartBeta] at hi
      refine ⟨i, ?_, ?_⟩
      · rw [whole_proper_rows_val_eq _ hT, hi]
        have := j.isLt
        omega
      · apply Fin.ext
        simp only [shiftFin]
        rw [whole_proper_rows_val_eq _ hT, hi]
  have eC : properWindowCols (cellProfile D).2 hT a (a + m) = C'.image (shiftFin a hw) := by
    ext x
    simp only [properWindowCols, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have ⟨h1, h2⟩ := (hcw i).1 hi
      have hxa : (wholeProperCols (cellProfile D).2 hT i).val - a < m := by omega
      refine ⟨⟨(wholeProperCols (cellProfile D).2 hT i).val - a, hxa⟩, ?_, ?_⟩
      · rw [hcols]
        refine ⟨i, ?_⟩
        simp only [chartBeta]
        rw [← whole_proper_cols_val_eq _ hT]
        omega
      · apply Fin.ext
        simp only [shiftFin]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [hcols] at hj
      obtain ⟨i, hi⟩ := hj
      simp only [chartBeta] at hi
      have hcj : (wholeProperCols (cellProfile D).2 hT i).val = a + j.val := by
        rw [whole_proper_cols_val_eq _ hT, hi]
      refine ⟨i, ?_, ?_⟩
      · apply (hcw i).2
        have := j.isLt
        omega
      · apply Fin.ext
        simp only [shiftFin]
        exact hcj
  have hRc : (R'.image (shiftFin a hw)).card = k := by rw [← eR]; exact hR
  have hCc : (C'.image (shiftFin a hw)).card = k := by rw [← eC]; exact hC
  have hk1 : R'.card = k := by
    rw [← hRc, Finset.card_image_of_injective _ (shiftFin_strictMono a hw).injective]
  have hk2 : C'.card = k := by
    rw [← hCc, Finset.card_image_of_injective _ (shiftFin_strictMono a hw).injective]
  refine ⟨k, hk1, hk2, hR, ?_⟩
  unfold properWindowDet
  rw [hdet, setDetK_of_eq eR eC hR hC hRc hCc, setDetK_shift a hw _ _ hk1 hk2 hRc hCc]

open scoped Classical in
/-- Balanced windows of two diagrams with the same closed words have the same determinant. -/
theorem properWindowDet_eq_of_words {D₁ D₂ : Diagram} {n₁ n₂ a₁ a₂ m : ℕ}
    (h₁ : IsConnectedSkew D₁) (h₂ : IsConnectedSkew D₂)
    {hT₁ : (cellProfile D₁).2.xi 0 = ((n₁ + 1 : ℕ) : ℤ)}
    {hT₂ : (cellProfile D₂).2.xi 0 = ((n₂ + 1 : ℕ) : ℤ)}
    (hw₁ : a₁ + m ≤ n₁ + 1) (hw₂ : a₂ + m ≤ n₂ + 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcw₁ : ∀ i, (a₁ ≤ (wholeProperRows (cellProfile D₁).2 hT₁ i).val ∧
        (wholeProperRows (cellProfile D₁).2 hT₁ i).val < a₁ + m) ↔
      (a₁ ≤ (wholeProperCols (cellProfile D₁).2 hT₁ i).val ∧
        (wholeProperCols (cellProfile D₁).2 hT₁ i).val < a₁ + m))
    (hcw₂ : ∀ i, (a₂ ≤ (wholeProperRows (cellProfile D₂).2 hT₂ i).val ∧
        (wholeProperRows (cellProfile D₂).2 hT₂ i).val < a₂ + m) ↔
      (a₂ ≤ (wholeProperCols (cellProfile D₂).2 hT₂ i).val ∧
        (wholeProperCols (cellProfile D₂).2 hT₂ i).val < a₂ + m))
    (hX : ∀ i : Fin m, Xw D₁ ((a₁ + i.val : ℕ) : ℤ) = Xw D₂ ((a₂ + i.val : ℕ) : ℤ))
    (hY : ∀ i : Fin m, Yw D₁ ((a₁ + i.val : ℕ) : ℤ) = Yw D₂ ((a₂ + i.val : ℕ) : ℤ)) :
    properWindowDet (cellProfile D₁).2 hT₁ a₁ (a₁ + m) =
      properWindowDet (cellProfile D₂).2 hT₂ a₂ (a₂ + m) := by
  have s₁ : (span D₁ : ℤ) = ((n₁ + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero h₁).trans hT₁
  have s₂ : (span D₂ : ℤ) = ((n₂ + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero h₂).trans hT₂
  let R' : Finset (Fin m) := Finset.univ.filter fun i => Xw D₁ ((a₁ + i.val : ℕ) : ℤ) = 1
  let C' : Finset (Fin m) := Finset.univ.filter fun i => Yw D₁ ((a₁ + i.val : ℕ) : ℤ) = 1
  obtain ⟨k₁, hR₁, hC₁, -, e₁⟩ := properWindowDet_eq_setDetK_shift (D := D₁) (hT := hT₁) hw₁ R' C'
    (fun i => by
      have := i.isLt
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_rowPos_iff_Xw h₁ (by omega) (by omega) |>.symm)
    (fun i => by
      have := i.isLt
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_colPos_iff_Yw h₁ (by omega) (by omega) |>.symm) hcw₁
  obtain ⟨k₂, hR₂, hC₂, -, e₂⟩ := properWindowDet_eq_setDetK_shift (D := D₂) (hT := hT₂) hw₂ R' C'
    (fun i => by
      have := i.isLt
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hX i]
      exact mem_range_rowPos_iff_Xw h₂ (by omega) (by omega) |>.symm)
    (fun i => by
      have := i.isLt
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hY i]
      exact mem_range_colPos_iff_Yw h₂ (by omega) (by omega) |>.symm) hcw₂
  rw [e₁, e₂]
  have hk : k₁ = k₂ := hR₁.symm.trans hR₂
  subst hk
  rfl

open scoped Classical in
/-- Balanced windows of two diagrams with the same closed words have the same number of rows. -/
theorem properWindowRows_card_eq_of_words {D₁ D₂ : Diagram} {n₁ n₂ a₁ a₂ m : ℕ}
    (h₁ : IsConnectedSkew D₁) (h₂ : IsConnectedSkew D₂)
    {hT₁ : (cellProfile D₁).2.xi 0 = ((n₁ + 1 : ℕ) : ℤ)}
    {hT₂ : (cellProfile D₂).2.xi 0 = ((n₂ + 1 : ℕ) : ℤ)}
    (hw₁ : a₁ + m ≤ n₁ + 1) (hw₂ : a₂ + m ≤ n₂ + 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcw₁ : ∀ i, (a₁ ≤ (wholeProperRows (cellProfile D₁).2 hT₁ i).val ∧
        (wholeProperRows (cellProfile D₁).2 hT₁ i).val < a₁ + m) ↔
      (a₁ ≤ (wholeProperCols (cellProfile D₁).2 hT₁ i).val ∧
        (wholeProperCols (cellProfile D₁).2 hT₁ i).val < a₁ + m))
    (hcw₂ : ∀ i, (a₂ ≤ (wholeProperRows (cellProfile D₂).2 hT₂ i).val ∧
        (wholeProperRows (cellProfile D₂).2 hT₂ i).val < a₂ + m) ↔
      (a₂ ≤ (wholeProperCols (cellProfile D₂).2 hT₂ i).val ∧
        (wholeProperCols (cellProfile D₂).2 hT₂ i).val < a₂ + m))
    (hX : ∀ i : Fin m, Xw D₁ ((a₁ + i.val : ℕ) : ℤ) = Xw D₂ ((a₂ + i.val : ℕ) : ℤ))
    (hY : ∀ i : Fin m, Yw D₁ ((a₁ + i.val : ℕ) : ℤ) = Yw D₂ ((a₂ + i.val : ℕ) : ℤ)) :
    (properWindowRows (cellProfile D₁).2 hT₁ a₁ (a₁ + m)).card =
      (properWindowRows (cellProfile D₂).2 hT₂ a₂ (a₂ + m)).card := by
  have s₁ : (span D₁ : ℤ) = ((n₁ + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero h₁).trans hT₁
  have s₂ : (span D₂ : ℤ) = ((n₂ + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero h₂).trans hT₂
  let R' : Finset (Fin m) := Finset.univ.filter fun i => Xw D₁ ((a₁ + i.val : ℕ) : ℤ) = 1
  let C' : Finset (Fin m) := Finset.univ.filter fun i => Yw D₁ ((a₁ + i.val : ℕ) : ℤ) = 1
  obtain ⟨k₁, hR₁, -, hc₁, -⟩ := properWindowDet_eq_setDetK_shift (D := D₁) (hT := hT₁) hw₁ R' C'
    (fun i => by
      have := i.isLt
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_rowPos_iff_Xw h₁ (by omega) (by omega) |>.symm)
    (fun i => by
      have := i.isLt
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_colPos_iff_Yw h₁ (by omega) (by omega) |>.symm) hcw₁
  obtain ⟨k₂, hR₂, -, hc₂, -⟩ := properWindowDet_eq_setDetK_shift (D := D₂) (hT := hT₂) hw₂ R' C'
    (fun i => by
      have := i.isLt
      simp only [R', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hX i]
      exact mem_range_rowPos_iff_Xw h₂ (by omega) (by omega) |>.symm)
    (fun i => by
      have := i.isLt
      simp only [C', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hY i]
      exact mem_range_colPos_iff_Yw h₂ (by omega) (by omega) |>.symm) hcw₂
  rw [hc₁, hc₂]
  exact hR₁.symm.trans hR₂

end SkewRestorationBash
