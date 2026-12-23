-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/Border.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/Border.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/Border.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.GroupTheory.Perm.Fin
import SkewRibbonPeriod.Contacts.WeakSign

/-!
# Bordered boards and the sorting sign of one inserted label

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-anchor-forcing`, `eq:contact-cramer-signs`).

A forcing coefficient `A_z = c - m D⁻¹ b` is the quotient of the bordered determinant
`det [[c, m], [b, D]]` by `det D` (`det_bord`).  When the border column is a unit vector the same
quotient is, up to the sign `(-1)^{k+1}`, the determinant of the board in which row `k` of `D` is
replaced by the row `m` (`det_bord_unit`).  Moving the new label from the front to its sorted
position multiplies the determinant by `(-1)^p`, `p` the number of labels above it
(`det_board_cons_cons`, `det_board_cons_left`, `det_board_cons_right`).

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Matrix

/-- The matrix `[[c, m], [b, D]]`, the new row and column placed first. -/
def bord {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (b m : Fin n → ℝ) (c : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.cases (Fin.cases c m j) (fun i' => Fin.cases (b i') (fun j' => D i' j') j) i

theorem bord_transpose {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (b m : Fin n → ℝ) (c : ℝ) :
    (bord D b m c)ᵀ = bord Dᵀ m b c := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [bord]

/-- `det [[c, m], [b, D]] = det D (c - m D⁻¹ b)`. -/
theorem det_bord {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.det ≠ 0) (b m : Fin n → ℝ)
    (c : ℝ) : (bord D b m c).det = D.det * (c - m ⬝ᵥ (D⁻¹ *ᵥ b)) := by
  classical
  have hu : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  let e : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} := (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit.{0, 0} _)
  have hb : (bord D b m c).submatrix e.symm e.symm =
      Matrix.fromBlocks D (Matrix.of fun i _ => b i) (Matrix.of fun _ j => m j)
        (Matrix.of fun _ _ => c) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [e, Equiv.optionEquivSumPUnit, bord, Matrix.fromBlocks]
  have h1 := Matrix.det_submatrix_equiv_self e.symm (bord D b m c)
  rw [hb, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv] at h1
  rw [← h1]
  congr 1
  rw [Matrix.det_unique (n := PUnit.{1})]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

theorem board_cons_cons (h : ℤ → ℝ) {n : ℕ} (z t : ℤ) (u v : Fin n → ℤ) :
    board h (Fin.cons z u : Fin (n + 1) → ℤ) (Fin.cons t v : Fin (n + 1) → ℤ) =
      bord (board h u v) (fun i => h (u i - t)) (fun j => h (z - v j)) (h (z - t)) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [board, bord]

/-- Moving a row label from the front to position `p`. -/
theorem det_board_cons_left (h : ℤ → ℝ) {n : ℕ} (z : ℤ) (u : Fin n → ℤ) (w : Fin (n + 1) → ℤ)
    (p : Fin (n + 1)) :
    (board h (Fin.cons z u : Fin (n + 1) → ℤ) w).det =
      (-1) ^ (p : ℕ) * (board h (p.insertNth z u) w).det := by
  have e : board h (Fin.cons z u : Fin (n + 1) → ℤ) w =
      (board h (p.insertNth z u) w).submatrix p.cycleRange.symm id := by
    ext i j
    simp [board, Fin.insertNth_apply_cycleRange_symm]
  rw [e, Matrix.det_permute]
  simp [Equiv.Perm.sign_symm, Fin.sign_cycleRange]

/-- Moving a column label from the front to position `q`. -/
theorem det_board_cons_right (h : ℤ → ℝ) {n : ℕ} (t : ℤ) (v : Fin n → ℤ) (u : Fin (n + 1) → ℤ)
    (q : Fin (n + 1)) :
    (board h u (Fin.cons t v : Fin (n + 1) → ℤ)).det =
      (-1) ^ (q : ℕ) * (board h u (q.insertNth t v)).det := by
  have e : board h u (Fin.cons t v : Fin (n + 1) → ℤ) =
      (board h u (q.insertNth t v)).submatrix id q.cycleRange.symm := by
    ext i j
    simp [board, Fin.insertNth_apply_cycleRange_symm]
  rw [e, Matrix.det_permute']
  simp [Equiv.Perm.sign_symm, Fin.sign_cycleRange]

theorem det_board_cons_cons (h : ℤ → ℝ) {n : ℕ} (z t : ℤ) (u v : Fin n → ℤ)
    (p q : Fin (n + 1)) :
    (board h (Fin.cons z u : Fin (n + 1) → ℤ) (Fin.cons t v : Fin (n + 1) → ℤ)).det =
      (-1) ^ ((p : ℕ) + (q : ℕ)) * (board h (p.insertNth z u) (q.insertNth t v)).det := by
  rw [det_board_cons_left h z u _ p, det_board_cons_right h t v _ q, pow_add]
  ring

/-- The border column is the unit vector at `k`: the quotient is a board with row `k` replaced. -/
theorem det_bord_unit {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin (n + 1))
    (m : Fin (n + 1) → ℝ) :
    (bord D (Pi.single k 1) m 0).det =
      (-1) ^ ((k : ℕ) + 1) *
        (Matrix.of (Fin.cons m (fun s : Fin n => D (k.succAbove s)) :
          Fin (n + 1) → Fin (n + 1) → ℝ)).det := by
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single k.succ]
  · have e : (bord D (Pi.single k 1) m 0).submatrix (k.succ).succAbove Fin.succ =
        Matrix.of (Fin.cons m (fun s : Fin n => D (k.succAbove s)) :
          Fin (n + 1) → Fin (n + 1) → ℝ) := by
      ext r j
      refine Fin.cases ?_ (fun s => ?_) r
      · simp [bord]
      · simp [bord, Fin.succ_succAbove_succ]
    rw [e]
    simp [bord, Fin.val_succ, pow_succ]
  · intro i _ hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [bord]
    · have : i' ≠ k := fun h => hi (by rw [h])
      simp [bord, this]
  · simp

end Contacts

end SkewRibbonPeriod
