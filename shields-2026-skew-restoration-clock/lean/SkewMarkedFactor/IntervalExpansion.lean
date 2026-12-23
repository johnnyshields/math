-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/IntervalExpansion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/IntervalExpansion.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.DiscreteProfile

/-!
# Interval expansion of Hessenberg determinants

«Discrete interiors at a common period» (`sec:discrete`, `eq:interval-expansion`) of
`shields-2026-skew-marked-factor.tex`.
-/

namespace SkewGluing

variable {R : Type*} [CommRing R]

/-- Interval product of the corner entries and the signed contracted seams. A `true` seam
continues the current interval, and a `false` seam closes it. -/
def intervalTerm (entry : ℕ → ℕ → R) (first seam : ℕ) : {n : ℕ} → (Fin n → Bool) → R
  | 0, _ => entry first seam
  | _ + 1, S =>
    if S 0 then -entry (seam + 1) seam * intervalTerm entry first (seam + 1) (S ∘ Fin.succ)
    else entry first seam * intervalTerm entry (seam + 1) (seam + 1) (S ∘ Fin.succ)

/-- Matrix of the remaining columns, with a possibly earlier first row (the start of the open
interval). The other rows are aligned with their columns. -/
private def intervalMatrix (entry : ℕ → ℕ → R) (first seam n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => entry (if i = 0 then first else seam + i.val) (seam + j.val)

omit [CommRing R] in
private theorem intervalMatrix_minor_cut (entry : ℕ → ℕ → R) (first seam n : ℕ) :
    (intervalMatrix entry first seam (n + 1)).submatrix Fin.succ Fin.succ =
      intervalMatrix entry (seam + 1) (seam + 1) n := by
  ext i j
  simp only [Matrix.submatrix_apply, intervalMatrix, Matrix.of_apply, Fin.succ_ne_zero,
    ite_false, Fin.val_succ]
  by_cases hi : i = 0
  · subst i; simp [Nat.add_assoc, Nat.add_comm 1]
  · simp only [hi, ite_false]; congr 1 <;> omega

omit [CommRing R] in
private theorem intervalMatrix_minor_join (entry : ℕ → ℕ → R) (first seam n : ℕ) :
    (intervalMatrix entry first seam (n + 1)).submatrix
      (1 : Fin (n + 2)).succAbove Fin.succ = intervalMatrix entry first (seam + 1) n := by
  ext i j
  simp only [Matrix.submatrix_apply, intervalMatrix, Matrix.of_apply, Fin.val_succ]
  by_cases hi : i = 0
  · subst i; simp [Nat.add_assoc, Nat.add_comm 1]
  · have hle : (1 : Fin (n + 2)) ≤ i.castSucc := by
      change 1 ≤ i.val
      exact Fin.pos_iff_ne_zero.mpr hi
    rw [Fin.succAbove_of_le_castSucc _ _ hle, ite_eq_right (Fin.succ_ne_zero _), ite_eq_right hi]
    simp only [Fin.val_succ]
    congr 1 <;> omega

private theorem first_column (entry : ℕ → ℕ → R) (first seam n : ℕ)
    (h : ∀ i j, j + 1 < i → entry i j = 0) :
    (intervalMatrix entry first seam (n + 1)).det =
      entry first seam * (intervalMatrix entry (seam + 1) (seam + 1) n).det +
      (-entry (seam + 1) seam) * (intervalMatrix entry first (seam + 1) n).det := by
  rw [Matrix.det_succ_column _ 0, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [show (Fin.succ (0 : Fin (n + 1))) = 1 from Fin.ext rfl,
    Fin.succAbove_zero, intervalMatrix_minor_cut, intervalMatrix_minor_join]
  have hz (i : Fin n) : entry (seam + (i.val + 1 + 1)) seam = 0 :=
    h _ _ (by omega)
  simp [intervalMatrix, hz]

/-- Splitting on the first available seam gives the cut term and the join term. -/
theorem interval_sum_succ (entry : ℕ → ℕ → R) (first seam n : ℕ) :
    (∑ S : Fin (n + 1) → Bool, intervalTerm entry first seam S) =
      entry first seam * (∑ S : Fin n → Bool, intervalTerm entry (seam + 1) (seam + 1) S) -
        entry (seam + 1) seam * (∑ S : Fin n → Bool, intervalTerm entry first (seam + 1) S) := by
  classical
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have he := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
    (fun S : Fin (n + 1) → Bool => intervalTerm entry first seam S)
  rw [← he, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro S _
  simp [Fin.consEquiv, intervalTerm, Function.comp_def, sub_eq_add_neg, add_comm]

/-- The determinant is the sum of the products over all seam masks, including the no-cut
and all-cut masks. In each product the indices of the interval corners are unchanged. -/
theorem intervalMatrix_det_eq_sum (entry : ℕ → ℕ → R)
    (h : ∀ i j, j + 1 < i → entry i j = 0) (first seam n : ℕ) :
    (intervalMatrix entry first seam n).det =
      ∑ S : Fin n → Bool, intervalTerm entry first seam S := by
  classical
  induction n generalizing first seam with
  | zero => simp [intervalMatrix, intervalTerm]
  | succ n ih =>
    rw [first_column entry first seam n h, ih, ih, interval_sum_succ, neg_mul, sub_eq_add_neg]

/-- Extend a Hessenberg matrix by zero outside its index range, so the interval formula uses
ordinary natural row and column numbers. -/
def indexedEntry {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j : ℕ) : R :=
  if hi : i < n then if hj : j < n then M ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- The Hessenberg determinant with rows and columns numbered from zero. -/
theorem hessenberg_det_eq_interval_sum {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hM : IsUpperHessenberg M) :
    M.det = ∑ S : Fin n → Bool, intervalTerm (indexedEntry M) 0 0 S := by
  have h : ∀ i j, j + 1 < i → indexedEntry M i j = 0 := by
    intro i j hij
    unfold indexedEntry
    split_ifs with hi hj
    · exact hM ⟨i, hi⟩ ⟨j, hj⟩ hij
    all_goals rfl
  have he : intervalMatrix (indexedEntry M) 0 0 n = M := by
    ext i j
    simp only [intervalMatrix, Matrix.of_apply, zero_add]
    by_cases hi : i = 0
    · subst i; simp [indexedEntry, j.isLt]
    · simp [hi, indexedEntry, i.isLt, j.isLt]
  exact (congrArg Matrix.det he).symm.trans (intervalMatrix_det_eq_sum _ h 0 0 n)

/-- The corner index of a block is its sum of row lengths minus its internal gaps. -/
theorem jtMatrix_interval_index {n : ℕ} (P : Profile n) (i j : Fin (n + 1)) (hij : i ≤ j) :
    P.xi i - P.zeta j =
      (P.r i : ℤ) + ∑ k : Fin n, if i.val ≤ k.val ∧ k.val < j.val then
        ((P.r k.succ : ℤ) - P.g k) else 0 := by
  have he : P.xi i - P.zeta j = (P.r i : ℤ) + (P.zeta i - P.zeta j) := by
    unfold Profile.xi
    ring
  rw [he]
  congr 1
  unfold Profile.zeta
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : i.val ≤ k.val <;> by_cases h2 : j.val ≤ k.val
  · simp [h1, h2, not_lt_of_ge h2]
  · simp [h1, h2, lt_of_not_ge h2]
  · exact False.elim (h1 ((Fin.le_def.mp hij).trans h2))
  · simp [h1, h2]

/-- Every interval has positive corner index, including a one-row block. -/
theorem jtMatrix_interval_index_pos {n : ℕ} (P : Profile n) (i j : Fin (n + 1))
    (hij : i ≤ j) : 0 < P.xi i - P.zeta j := by
  have h1 := P.zeta_strictAnti.antitone hij
  have h2 := P.r_pos i
  unfold Profile.xi
  omega

/-- The interval expansion of the actual skew Schur function of a discrete profile. The
seam entries are `jtMatrix_subdiag` and the positive corner indices are
`jtMatrix_interval_index` and `jtMatrix_interval_index_pos`. -/
theorem discrete_profile_interval_expansion {n : ℕ} (P : Profile n)
    (hD : DiscreteInterior P.cells) :
    cellSchur P.cells =
      ∑ S : Fin n → Bool, intervalTerm (indexedEntry (jtMatrix P.xi P.zeta)) 0 0 S := by
  rw [cellSchur_cells, schur_eq_det_jtMatrix]
  exact hessenberg_det_eq_interval_sum _ ((discreteInterior_cells_iff_hessenberg P).mp hD).2

/-- The interval expansion for any connected skew diagram with discrete southeast interior. -/
theorem discrete_interval_expansion {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) :
    cellSchur D = ∑ S : Fin (cellProfile D).1 → Bool,
      intervalTerm (indexedEntry (jtMatrix (cellProfile D).2.xi (cellProfile D).2.zeta)) 0 0 S := by
  rw [cellSchur_of_isConnectedSkew hD, schur_eq_det_jtMatrix]
  exact hessenberg_det_eq_interval_sum _ ((discreteInterior_iff_profile hD).mp hI).2

end SkewGluing
