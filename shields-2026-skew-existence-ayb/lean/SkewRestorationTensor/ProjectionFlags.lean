/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ProjectionFlags.lean (cited tensor)
import SkewRestorationClock.Domino.WordCut
import SkewRestorationTensor.WindowFlags
import Mathlib.Tactic.NoncommRing

/-!
# The two flag gauges of the actual proper projection

The image flag test for `P` and the kernel flag test for `1-P` in `lem:windows-test`.
The respective lower triangular gauges are multiplication by the reciprocals of the two unit
signals; their missing rows and fixed columns follow from the selected inverse equations.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators PowerSeries
open scoped Matrix

variable {K : Type*} [Field K] {m : ℕ}
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (m + 1)) K

private theorem padded_col_identity {L M : Mat} {C I : Finset (Fin (m + 1))}
    (h : IsPaddedInverse M L C I) {i : Fin (m + 1)} (hi : i ∈ C) (j : Fin (m + 1)) :
    (L * M) j i = (1 : Mat) j i := by
  classical
  rw [h.mul_apply_left, Matrix.one_apply]
  by_cases hj : j ∈ C
  · exact h.left j hj i hi
  · have hne : j ≠ i := fun e => hj (e.symm ▸ hi)
    rw [ite_eq_right hne]
    exact Finset.sum_eq_zero fun k _ => by rw [h.row_eq_zero j hj k, zero_mul]

private theorem padded_row_identity {L M : Mat} {C I : Finset (Fin (m + 1))}
    (h : IsPaddedInverse M L C I) {i : Fin (m + 1)} (hi : i ∈ I) (j : Fin (m + 1)) :
    (M * L) i j = (1 : Mat) i j := by
  classical
  rw [h.mul_apply_right, Matrix.one_apply]
  by_cases hj : j ∈ I
  · exact h.right i hi j hj
  · have hne : i ≠ j := fun e => hj (e ▸ hi)
    rw [ite_eq_right hne]
    exact Finset.sum_eq_zero fun k _ => by rw [h.col_eq_zero k j hj, mul_zero]

private theorem toeplitz_diag (f : K⟦X⟧) (i : Fin (m + 1)) :
    mulMat m f i i = constantCoeff f := by
  simp [mulMat_apply]

/-- The two row-span tests of a padded projection detect the selected input columns and the
unselected output rows, respectively. -/
theorem padded_projection_flag_tests {H : K⟦X⟧} {L : Mat} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C)
    (hH : constantCoeff H = 1) (i : Fin (m + 1)) :
    let Q := projOp m L H
    (rowSuffix i (Q i) ∉ priorRows Q i ↔ i ∈ C) ∧
      (rowSuffix i ((1 - Q) i) ∉ priorRows (1 - Q) i ↔ i ∉ I) := by
  let U := unitU m L H
  let V := valueV m L H
  let B := mulMat m V
  let A := mulMat m U⁻¹
  let Q := projOp m L H
  have hQ : Q = A * L * B := rfl
  have hU : constantCoeff U = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  have hV : constantCoeff V = 1 := by
    change constantCoeff (H * U) = 1
    simp [hH, hU]
  have hVA : B * A = mulMat m H := mulMat_mul_inv_mul H U (hU ▸ one_ne_zero)
  have hUA : mulMat m U * A = 1 := mulMat_mul_inv (hU ▸ one_ne_zero)
  have lower (f : K⟦X⟧) {r c : Fin (m + 1)} (h : r < c) :
      mulMat m f r c = 0 := by simp [mulMat_apply, not_le.mpr h]
  have diagnz (f : K⟦X⟧) (hf : constantCoeff f ≠ 0) : mulMat m f i i ≠ 0 := by
    rw [toeplitz_diag]; exact hf
  change (rowSuffix i (Q i) ∉ priorRows Q i ↔ i ∈ C) ∧
    (rowSuffix i ((1 - Q) i) ∉ priorRows (1 - Q) i ↔ i ∉ I)
  constructor
  · apply row_not_mem_priorRows_iff_seat (U := mulMat m U) (G := A)
    · intro j hj; exact lower U hj
    · exact diagnz U (hU ▸ one_ne_zero)
    · intro j hj; exact lower U⁻¹ hj
    · intro _; apply diagnz U⁻¹; simp [hU]
    · intro hi c
      rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA, one_mul, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hL.row_eq_zero i hi k, zero_mul]
    · intro hi j
      have e : Q * A = A * (L * mulMat m H) := by
        rw [hQ, Matrix.mul_assoc (A * L), hVA, Matrix.mul_assoc]
      rw [e, Matrix.mul_apply]
      simp only [padded_col_identity hL hi, Matrix.one_apply]
      simp
  · apply row_not_mem_priorRows_iff_seat (U := B) (G := mulMat m V⁻¹)
    · intro j hj; exact lower V hj
    · exact diagnz V (hV ▸ one_ne_zero)
    · intro j hj; exact lower V⁻¹ hj
    · intro _; apply diagnz V⁻¹; simp [hV]
    · intro hi c
      have hi' : i ∈ I := not_not.mp hi
      have e : B * (1 - Q) = (1 - mulMat m H * L) * B := by
        rw [hQ, ← hVA]; noncomm_ring
      rw [e, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.sub_apply, padded_row_identity hL hi', sub_self, zero_mul]
    · intro hi j
      have hBV : B * mulMat m V⁻¹ = 1 := mulMat_mul_inv (hV ▸ one_ne_zero)
      have e : (1 - Q) * mulMat m V⁻¹ = mulMat m V⁻¹ - A * L := by
        rw [hQ, sub_mul, one_mul, Matrix.mul_assoc (A * L), hBV, mul_one]
      rw [e, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero, sub_zero]
      intro k _
      rw [hL.col_eq_zero k i hi, mul_zero]

/-- Specialization of the flag tests to the actual proper Jacobi--Trudi square. -/
theorem proper_projection_flag_tests {n : ℕ} (P : Profile n) (i : Fin (Prof.span P + 1)) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    (rowSuffix i (Q i) ∉ priorRows Q i ↔ i ∈ Finset.univ.image (Prof.properCol P)) ∧
      (rowSuffix i ((1 - Q) i) ∉ priorRows (1 - Q) i ↔ i ∉ Finset.univ.image (Prof.properRow P)) :=
  padded_projection_flag_tests (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_zero_notMem P) constantCoeff_jtSeries i

section ProfileCut

open SkewRestorationClock.Domino SkewRestorationClock.Words

/-- The two rank tests recover exactly the occupied boundary labels at internal positions. -/
theorem proper_projection_word_flags {n : ℕ} (P : Profile n) (i : Fin (Prof.span P + 1))
    (hi : i ≠ 0) (hi' : (i : ℕ) < Prof.span P) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    (rowSuffix i (Q i) ∉ priorRows Q i ↔ wordY P.cells i = 1) ∧
      (rowSuffix i ((1 - Q) i) ∉ priorRows (1 - Q) i ↔ wordX P.cells i = 0) := by
  have hlast : i ≠ Fin.last (Prof.span P) := by
    intro e
    rw [e, Fin.val_last] at hi'
    exact (Nat.lt_irrefl _) hi'
  have hn : (i : ℕ) ≤ span P.cells := by
    have hs := P.span_cells
    have hpos := P.xi_pos 0
    have he : span P.cells = Prof.span P := by
      rw [Prof.span, ← hs, Int.toNat_natCast]
    omega
  obtain ⟨hX, _⟩ := (closedWord_wordX_wordY P.isConnectedSkew_cells).binary_le hn
  obtain ⟨hC, hI⟩ := proper_projection_flag_tests P i
  constructor
  · exact hC.trans ((mem_properCol_iff P i).trans (and_iff_left hi))
  · rw [hI, mem_properRow_iff, and_iff_left hlast]
    rcases hX with h | h <;> simp [h]

/-- A cut of a proper square, detected by a height-one diagonal, survives in the gauged
projection. The lower-left block is not asserted to vanish. -/
theorem proper_proj_crossing_zero {n p : ℕ} (P : Profile n)
    (hp : p < Prof.span P) (hcut : heightB P.cells p = 1)
    {r c : Fin (Prof.span P + 1)} (hr : (r : ℕ) ≤ p) (hc : p < (c : ℕ)) :
    projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c = 0 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have htri (i j : Fin (Prof.span P + 1)) (h : (i : ℕ) < j) :
      mulMat (Prof.span P) jtSeries i j = 0 := by
    rw [mulMat_apply]
    exact ite_eq_right (by omega)
  have hk := (cut_iff_heightB P hp).mpr hcut
  have raw (i j : Fin (Prof.span P + 1)) (hi : (i : ℕ) ≤ p) (hj : p < (j : ℕ)) :
      Prof.properPaddedInverse P i j = 0 := by
    by_cases hC : i ∈ Finset.univ.image (Prof.properCol P)
    · by_cases hI : j ∈ Finset.univ.image (Prof.properRow P)
      · exact padded_inverse_cut hL htri hk hC hi hI hj
      · exact hL.col_eq_zero i j hI
    · exact hL.row_eq_zero i hC j
  rw [projOp_eq, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : (c : ℕ) ≤ j
  · have e : ((mulMat (Prof.span P) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)⁻¹ *
          Prof.properPaddedInverse P) r j) = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : (i : ℕ) ≤ p
      · rw [raw i j hi (by omega), mul_zero]
      · rw [mulMat_apply, ite_eq_right (by omega), zero_mul]
    rw [e, zero_mul]
  · rw [mulMat_apply, ite_eq_right hj, mul_zero]

end ProfileCut

end SkewRestorationTensor
