/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeHeads
import SkewRestorationBash.InverseDerivative
import SkewRestorationBash.PhysicalRawShift

/-!
# The mixed second derivative of an embedded negative inverse

`a18local:three-band` differentiates the original whole in two physical raws.  Its algebraic
core is the second derivative of a negative inverse `P` of a matrix `H` whose entries are
affine in the raws: with `H_a = ∂_a H`,
`∂_a ∂_b P = P H_a P H_b P + P H_b P H_a P + P (∂_a ∂_b H) P`, and the last term is zero when
the entries are single raws.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {ι : Type*}

/-- The second derivative of a matrix `P` whose first derivatives are the `P`-sandwiches of those
of `H`. -/
theorem matrix_second_derivative_sandwich [Fintype ι] [DecidableEq ι]
    (d₁ d₂ : Derivation R K K) (P H : Matrix ι ι K)
    (h₁ : matrixDerivative d₁ P = P * matrixDerivative d₁ H * P)
    (h₂ : matrixDerivative d₂ P = P * matrixDerivative d₂ H * P) :
    matrixDerivative d₁ (matrixDerivative d₂ P) =
      P * matrixDerivative d₁ H * P * matrixDerivative d₂ H * P +
        P * matrixDerivative d₂ H * P * matrixDerivative d₁ H * P +
        P * matrixDerivative d₁ (matrixDerivative d₂ H) * P := by
  rw [h₂, matrix_derivative_mul, matrix_derivative_mul, h₁]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- The mixed second derivative of the actual embedded negative inverse of a board. -/
theorem embedded_negative_inverse_second_derivative {I C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (d₁ d₂ : Derivation R K K) (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1) :
    let P := embeddedNegativeInverse rows cols B
    matrixDerivative d₁ (matrixDerivative d₂ P) =
      P * matrixDerivative d₁ H * P * matrixDerivative d₂ H * P +
        P * matrixDerivative d₂ H * P * matrixDerivative d₁ H * P +
        P * matrixDerivative d₁ (matrixDerivative d₂ H) * P := by
  intro P
  exact matrix_second_derivative_sandwich d₁ d₂ P H
    (embedded_negative_inverse_derivative d₁ rows cols H B hAB hBA)
    (embedded_negative_inverse_derivative d₂ rows cols H B hAB hBA)

/-- When the entries of `H` are affine in the raws, the mixed derivative of `H` vanishes and the
mixed symbol is the sum of the two ordered sandwiches. -/
theorem embedded_negative_inverse_mixed_symbol {I C : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (d₁ d₂ : Derivation R K K) (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K)
    (B : Matrix C I K) (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1)
    (hlin : ∀ i j, d₁ (d₂ (H i j)) = 0) :
    let P := embeddedNegativeInverse rows cols B
    matrixDerivative d₁ (matrixDerivative d₂ P) =
      P * matrixDerivative d₁ H * P * matrixDerivative d₂ H * P +
        P * matrixDerivative d₂ H * P * matrixDerivative d₁ H * P := by
  intro P
  have h := embedded_negative_inverse_second_derivative d₁ d₂ rows cols H B hAB hBA
  have hz : matrixDerivative d₁ (matrixDerivative d₂ H) = 0 := by
    ext i j
    exact hlin i j
  simp only [hz, Matrix.mul_zero, Matrix.zero_mul, add_zero] at h
  exact h

open SkewCoframeRigidity.Coframe (CohField cohLetters letterOf)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_one letterDeriv_apply_letter)

/-- The mixed second derivative of every entry of the physical raw matrix in two raws is zero:
each entry is a single raw, a unit or zero. -/
theorem physical_raw_matrix_mixed_zero {N : ℕ} (u t : ℕ) (i j : Fin N) :
    rawLetterDerivation u (rawLetterDerivation t (physicalRawMatrix N i j)) = 0 := by
  rw [physical_raw_matrix_apply]
  have hconst : ∀ x : CohField, (x = 0 ∨ x = 1) → rawLetterDerivation u x = 0 := by
    rintro x (rfl | rfl)
    · exact map_zero _
    · simp only [raw_letter_derivation_apply]
      exact letterDeriv_one u
  apply hconst
  simp only [raw_letter_derivation_apply, letterOf]
  split_ifs with h1
  · left; exact map_zero _
  · by_cases h0 : (((i.val : ℤ) - (j.val : ℤ)).toNat) = 0
    · left
      simp only [physicalLetters, h0, ite_true]
      exact letterDeriv_one t
    · simp only [physicalLetters, h0, ite_false]
      rw [letterDeriv_apply_letter]
      split_ifs
      · right; rfl
      · left; rfl

/-- The mixed symbol of the actual embedded negative inverse of any board of the physical raw
matrix, differentiated in two physical raws.  This is the algebraic core of
`a18local:three-band`; the cut hypotheses that localize it to the blocks at grids `s`, `t`,
`m = s + t` are separate. -/
theorem physical_board_mixed_symbol {N : ℕ} {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] (u t : ℕ) (rows : I ↪ Fin N) (cols : C ↪ Fin N)
    (B : Matrix C I CohField)
    (hAB : (physicalRawMatrix N).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix N).submatrix rows cols = 1) :
    let P := embeddedNegativeInverse rows cols B
    matrixDerivative (rawLetterDerivation u) (matrixDerivative (rawLetterDerivation t) P) =
      P * matrixDerivative (rawLetterDerivation u) (physicalRawMatrix N) * P *
          matrixDerivative (rawLetterDerivation t) (physicalRawMatrix N) * P +
        P * matrixDerivative (rawLetterDerivation t) (physicalRawMatrix N) * P *
          matrixDerivative (rawLetterDerivation u) (physicalRawMatrix N) * P :=
  embedded_negative_inverse_mixed_symbol _ _ rows cols _ B hAB hBA
    (fun i j => physical_raw_matrix_mixed_zero u t i j)

open Matrix in
/-- The inverse of a block triangular matrix is block triangular for the same blocks. -/
theorem cells_inverse_blockTriangular {n : ℕ} {α : Type*} [LinearOrder α]
    {A B : Matrix (Fin n) (Fin n) CohField} (hAB : A * B = 1) (hBA : B * A = 1)
    (b : Fin n → α) (hA : A.BlockTriangular b) : B.BlockTriangular b := by
  have hinv : Invertible A := ⟨B, hBA, hAB⟩
  have hB : B = A⁻¹ := (Matrix.inv_eq_right_inv hAB).symm
  rw [hB]
  exact Matrix.blockTriangular_inv_of_blockTriangular hA

/-- A square cut makes the physical Toeplitz board block triangular, and so its inverse:
the entries of the inverse from the late flags to the early flags vanish. -/
theorem cells_cut_inverse_vanishes {n N L : ℕ} (rows cols : Fin n ↪ Fin N)
    (ρ γ : Fin n → ℕ) (hr : ∀ i, (rows i).val = ρ i) (hc : ∀ i, (cols i).val = γ i)
    (hcut : ∀ i, ρ i < L ↔ γ i < L)
    (B : Matrix (Fin n) (Fin n) CohField)
    (hAB : (physicalRawMatrix N).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix N).submatrix rows cols = 1) :
    ∀ j i : Fin n, γ j < L → L ≤ γ i → B j i = 0 := by
  let b : Fin n → Nat := fun i => if γ i < L then 1 else 0
  have hA : ((physicalRawMatrix N).submatrix rows cols).BlockTriangular b := by
    intro i j hij
    simp only [b] at hij
    have hi : γ i < L := by
      by_contra h
      simp [h] at hij
    have hj : ¬ γ j < L := by
      by_contra h
      simp [h, hi] at hij
    have hri : ρ i < L := (hcut i).mpr hi
    simp only [Matrix.submatrix_apply, physical_raw_matrix_apply, letterOf]
    rw [hr i, hc j, if_pos]
    omega
  have hBt := cells_inverse_blockTriangular hAB hBA b hA
  intro j i hj hi
  apply hBt
  simp only [b]
  simp [hj, not_lt.mpr hi]

/-- The derivative of the physical raw matrix in the raw `h_u`, `u > 0`, is the 0/1 shift
pattern of the diagonal `i - j = u`; the fixed unit has no derivative. -/
theorem physical_raw_matrix_derivative_apply {N : ℕ} (u : ℕ) (hu : 0 < u) (i j : Fin N) :
    matrixDerivative (rawLetterDerivation u) (physicalRawMatrix N) i j =
      if (i : ℤ) - j = u then 1 else 0 := by
  change rawLetterDerivation u (physicalRawMatrix N i j) = _
  rw [physical_raw_matrix_apply]
  simp only [raw_letter_derivation_apply, letterOf]
  split_ifs with h1 h2 h2
  · exact absurd h2 (by omega)
  · exact map_zero _
  · have hk : ((i.val : ℤ) - (j.val : ℤ)).toNat = u := by omega
    simp only [physicalLetters, hk, if_neg (by omega : u ≠ 0)]
    rw [letterDeriv_apply_letter]
    simp
  · have hk : ((i.val : ℤ) - (j.val : ℤ)).toNat ≠ u := by omega
    by_cases h0 : ((i.val : ℤ) - (j.val : ℤ)).toNat = 0
    · simp only [physicalLetters, h0, if_true]
      exact letterDeriv_one u
    · simp only [physicalLetters, h0, if_false]
      rw [letterDeriv_apply_letter]
      simp only [hk, if_false]

end SkewRestorationBash
