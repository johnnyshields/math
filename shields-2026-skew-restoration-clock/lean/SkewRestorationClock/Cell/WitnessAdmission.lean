/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmissionCases
import SkewRestorationClock.Cell.Witness
import SkewRestorationClock.Ribbon.CompInv

/-!
# Non-vacuity of `admission_of_cases`

The hypotheses of `admission_of_cases` are consistent: they hold for the connected diagram of the
profile with row lengths `2, 2` and overlap `0` (a ribbon of span `4 = 3 + 1`, pitch `p = 3`, width
`w = 1`, `H_K(1) = H_K(2) = 1`), with the end heads `A_σ = T_σ = 0` and `TwoStartsCase` witnessed by
the zero variation.  The proper padded inverse is supported at the single entry `(2, 2)`, which lies
outside both head windows `[0, 1]` and `[3, 4]`, so both head blocks vanish.

The heads are zero: the instance tests the consistency of the hypotheses (the identification of the
end heads with the blocks of `projOp`, the structure `EndHeads` and the case hypothesis), not a
nonzero paired sum.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries Matrix

/-- The profile with row lengths `2, 2` and overlap `0`. -/
def wQ : Profile 1 where
  r := ![2, 2]
  g := ![0]
  r_pos := by intro i; fin_cases i <;> simp
  g_lt_castSucc := by intro j; fin_cases j; simp
  g_lt_succ := by intro j; fin_cases j; simp

theorem wQ_zeta0 : wQ.zeta 0 = 2 := by
  simp [Profile.zeta, wQ]

theorem wQ_zeta1 : wQ.zeta 1 = 0 := wQ.zeta_last

theorem wQ_xi0 : wQ.xi 0 = 4 := by
  change wQ.zeta 0 + (wQ.r 0 : ℤ) = 4
  rw [wQ_zeta0]; simp [wQ]

theorem wQ_xi1 : wQ.xi 1 = 2 := by
  change wQ.zeta 1 + (wQ.r 1 : ℤ) = 2
  rw [wQ_zeta1]; simp [wQ]

theorem wQ_span : Prof.span wQ = 4 := by
  unfold Prof.span
  rw [wQ_xi0]; rfl

theorem wQ_heights : heightB wQ.cells 1 = 1 ∧ heightB wQ.cells 2 = 1 := by
  have hX : ∀ k : ℕ, wordX wQ.cells k = if k = 4 ∨ k = 2 then 1 else 0 := by
    intro k
    rw [Prof.wordX_cells]
    have : (∃ i : Fin (1 + 1), wQ.xi i = (k : ℤ)) ↔ (k = 4 ∨ k = 2) := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · left; have := wQ_xi0; simp at hi; omega
        · right; have := wQ_xi1; simp at hi; omega
      · rintro (h | h)
        · exact ⟨0, by rw [wQ_xi0, h]; rfl⟩
        · exact ⟨1, by rw [wQ_xi1, h]; rfl⟩
    simp only [this]
  have hY : ∀ k : ℕ, wordY wQ.cells k = if k = 2 ∨ k = 0 then 1 else 0 := by
    intro k
    rw [Prof.wordY_cells]
    have : (∃ i : Fin (1 + 1), wQ.zeta i = (k : ℤ)) ↔ (k = 2 ∨ k = 0) := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · left; have := wQ_zeta0; simp at hi; omega
        · right; have := wQ_zeta1; simp at hi; omega
      · rintro (h | h)
        · exact ⟨0, by rw [wQ_zeta0, h]; rfl⟩
        · exact ⟨1, by rw [wQ_zeta1, h]; rfl⟩
    simp only [this]
  unfold heightB wordHeight
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hX, hY]
  norm_num

/-- The proper padded inverse of `wQ` is supported at the entry `(2, 2)`. -/
theorem wQ_support (k l : Fin (Prof.span wQ + 1))
    (h : Prof.properPaddedInverse wQ k l ≠ 0) : (k : ℕ) = 2 ∧ (l : ℕ) = 2 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse wQ
  by_cases hk : k ∈ Finset.univ.image (Prof.properCol wQ)
  · by_cases hl : l ∈ Finset.univ.image (Prof.properRow wQ)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hl
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj
      simp only [Prof.properCol, Prof.properRow, Prof.colIdx, Prof.rowIdx]
      have h1 := wQ_zeta0
      have h2 := wQ_xi1
      constructor
      · change (wQ.zeta (Fin.castSucc 0)).toNat = 2
        have : (Fin.castSucc (0 : Fin 1) : Fin (1 + 1)) = 0 := rfl
        rw [this, h1]; rfl
      · change (wQ.xi (Fin.succ 0)).toNat = 2
        have : (Fin.succ (0 : Fin 1) : Fin (1 + 1)) = 1 := rfl
        rw [this, h2]; rfl
    · exact absurd (hL.col_eq_zero k l hl) h
  · exact absurd (hL.row_eq_zero k hk l) h

/-- The end heads of the plus reading vanish. -/
theorem wQ_headA :
    headA (Prof.span wQ) 1 (Prof.properPaddedInverse wQ) jtSeries = 0 := by
  ext i j
  unfold headA
  simp only [Operators.blk, Matrix.of_apply, Matrix.zero_apply, zero_add]
  unfold Operators.ext
  split_ifs with h
  · by_contra hne
    rw [projOp_eq] at hne
    obtain ⟨x, y, hx, hy, hL⟩ := Ribbon.proj_entry_exists _ _ _
      (fun a x h => Ribbon.mulMat_lower _ a x h) (fun a x h => Ribbon.mulMat_lower _ a x h) _ _ hne
    have h1 := (wQ_support x y hL).1
    have hi := i.2
    have h2 := Fin.le_def.mp hx
    simp only at h2
    omega
  · rfl

theorem wQ_headT :
    headT (Prof.span wQ) 1 3 (Prof.properPaddedInverse wQ) jtSeries = 0 := by
  ext i j
  unfold headT
  simp only [Operators.blk, Matrix.of_apply, Matrix.zero_apply]
  unfold Operators.ext
  split_ifs with h
  · by_contra hne
    rw [projOp_eq] at hne
    obtain ⟨x, y, hx, hy, hL⟩ := Ribbon.proj_entry_exists _ _ _
      (fun a x h => Ribbon.mulMat_lower _ a x h) (fun a x h => Ribbon.mulMat_lower _ a x h) _ _ hne
    have h1 := (wQ_support x y hL).2
    have h2 := Fin.le_def.mp hy
    simp only at h2
    omega
  · rfl

/-- The zero end heads: `A_σ = T_σ = 0`. -/
noncomputable def zeroEnd (W : LambdaField⟦X⟧) : EndHeads LambdaField 1 W where
  A := fun _ => 0
  T := fun _ => 0
  turn := fun σ => by simp [adj]
  paired := fun x _ => by simpa using inKe_zero

/-- The zero variation witnesses `TwoStartsCase` for the zero end heads. -/
theorem zeroEnd_twoStarts (W : LambdaField⟦X⟧) : TwoStartsCase (zeroEnd W) := by
  intro u _
  refine ⟨{
    D := 0
    χ := 1
    ℓ := 0
    b := fun _ => 0
    χ_ne := one_ne_zero
    fix_χ := by simp
    fix_u := fun i => by simp
    fix_A := fun σ i j => by simp [zeroEnd]
    fix_T := fun σ i j => by simp [zeroEnd]
    fix_ρ := fun i => by simp
    fix_G := fun i j => by simp
    dot_b := fun σ => by
      funext i
      simp [dv, zeroEnd, EndHeads.Δ, readRow, rowOf]
    sum_AQ := fun x => by
      simpa [zeroEnd, EndHeads.Δ] using inKe_zero
    const := fun x _ => by
      have : ∀ v : Fin (1 + 1) → LambdaField, dv (0 : DerL) v = 0 :=
        fun v => by funext i; simp [dv]
      rw [this]
      exact inKe_zero }⟩

/-- **Non-vacuity of `admission_of_cases`.**  The hypotheses hold for the ribbon `wQ.cells` of span
`4`, pitch `3`, width `1`, with the zero end heads and the two-starts case; the conclusion is the
legal mark. -/
theorem admission_instance : AdmitsLegalMark 3 1 wQ.cells := by
  have hspan : Prof.span wQ = 3 + 1 := wQ_span
  obtain ⟨h1, h2⟩ := wQ_heights
  exact admission_of_cases wQ (p := 3) (w := 1) (by norm_num) (by norm_num)
    wQ.isConnectedSkew_cells hspan h1 (by simpa using h2)
    (zeroEnd _) (wQ_headA.symm) (wQ_headT.symm) (Or.inr (Or.inl (zeroEnd_twoStarts _)))

end SkewRestorationClock.Cell
