/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralActualDiagonals

/-!
# Low support of the complete original central diagonal

The reindexing uses the equality of the two actual flag ranks from the
inverse equations. The embedded inverse and both true gauge factors
belong to the same low subfield, including all weak unit records.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

private theorem physical_board_inverse_low {d p : ℕ} (hp : d + 1 ≤ p)
    (B : OrdinaryGapBoard (physicalRawMatrix (d + 1))) :
    ∀ i j, B.physicalInverse i j ∈ letterField p := by
  classical
  let r : ↥B.rows ↪ Fin (d + 1) := ⟨Subtype.val, Subtype.val_injective⟩
  let c : ↥B.cols ↪ Fin (d + 1) := ⟨Subtype.val, Subtype.val_injective⟩
  let H := physicalRawMatrix (d + 1)
  let A := H.submatrix r c
  have hAB : A * B.inverse = 1 := B.raw_mul_inverse
  have hBA : B.inverse * A = 1 := B.inverse_mul_raw
  have hcards : Fintype.card ↥B.rows = Fintype.card ↥B.cols := by
    have h := Matrix.trace_mul_comm A B.inverse
    rw [hAB, hBA, Matrix.trace_one, Matrix.trace_one] at h
    exact_mod_cast h
  let e : ↥B.rows ≃ ↥B.cols := Fintype.equivOfCardEq hcards
  let W := A.submatrix (Equiv.refl _) e
  let X := B.inverse.submatrix e (Equiv.refl _)
  have hWX : W * X = 1 := by
    change A.submatrix (Equiv.refl _) e * B.inverse.submatrix e (Equiv.refl _) = 1
    rw [Matrix.submatrix_mul_equiv, hAB, Matrix.submatrix_one_equiv]
  have hX : W⁻¹ = X := Matrix.inv_eq_right_inv hWX
  have hW (i j : ↥B.rows) : W i j ∈ letterField p := by
    change physicalRawMatrix (d + 1) (r i) (c (e j)) ∈ letterField p
    exact raw_short_mem _ _ ((Nat.sub_le _ _).trans_lt ((r i).isLt.trans_le hp))
  have hXlow := subfield_inverse_entries (letterField p) W hW
  rw [hX] at hXlow
  intro i j
  change embeddedNegativeInverse r c B.inverse i j ∈ letterField p
  by_cases hi : i ∈ Set.range c
  · by_cases hj : j ∈ Set.range r
    · obtain ⟨i', rfl⟩ := hi
      obtain ⟨j', rfl⟩ := hj
      rw [embedded_entry_at_flags]
      apply (letterField p).neg_mem
      have h := hXlow (e.symm i') j'
      change B.inverse (e (e.symm i')) j' ∈ letterField p at h
      rwa [e.apply_symm_apply] at h
    · rw [embedded_entry_zero _ _ _ _ _ (Or.inr hj)]
      exact (letterField p).zero_mem
  · rw [embedded_entry_zero _ _ _ _ _ (Or.inl hi)]
    exact (letterField p).zero_mem

private theorem matrix_product_mem_low {I J K : Type*} [Fintype J] {p : ℕ}
    (A : Matrix I J CohField) (B : Matrix J K CohField)
    (hA : ∀ i j, A i j ∈ letterField p) (hB : ∀ i j, B i j ∈ letterField p) :
    ∀ i j, (A * B) i j ∈ letterField p := by
  intro i j
  rw [Matrix.mul_apply]
  exact (letterField p).sum_mem fun k _ => (letterField p).mul_mem (hA i k) (hB k j)

/-- A complete original central diagonal belongs to the physical low field.
The actual whole prefix supplies the forward gauge; the local inverse
factor is the exact inverse of its restriction. -/
theorem CentralReadingBoard.diagonal_low {D : Diagram} {n a d p : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : a + (d + 1) ≤ n + 1) (B : CentralReadingBoard hTop hw) (hp : d + 1 ≤ p)
    (hLow : ∀ k < p, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k ∈ letterField p) :
    ∀ i j : Fin (d + 1), (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized
      (strideWindow hw i) (strideWindow hw j) ∈ letterField p := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
  have hlower : (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]
  let G := regularWindowGauge hw C.gauge hlower
  let V := (G : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField)
  let U := (↑G⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField)
  have hV (i j : Fin (d + 1)) : V i j ∈ letterField p := by
    change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j) ∈
      letterField p
    rw [Shields.toeplitzLower_apply]
    change (if a + j.val ≤ a + i.val then C.coefficients (a + i.val - (a + j.val)) else 0) ∈
      letterField p
    by_cases h : a + j.val ≤ a + i.val
    · rw [ite_eq_left h, Nat.add_sub_add_left]
      exact hLow _ ((Nat.sub_le _ _).trans_lt (i.isLt.trans_le hp))
    · rw [ite_eq_right h]
      exact (letterField p).zero_mem
  have hVU : V * U = 1 := G.val_inv
  have hInv : V⁻¹ = U := Matrix.inv_eq_right_inv hVU
  have hU := subfield_inverse_entries (letterField p) V hV
  rw [hInv] at hU
  have hP := physical_board_inverse_low hp B.board
  have hlow := matrix_product_mem_low (U * B.board.physicalInverse) V
    (matrix_product_mem_low U B.board.physicalInverse hU hP) hV
  intro i j
  have he := congrArg (fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) CohField => A i j) B.diagonal
  change C.normalized (strideWindow hw i) (strideWindow hw j) = (U * B.board.physicalInverse * V) i j
    at he
  rw [he]
  exact hlow i j

end SkewRestorationClock
