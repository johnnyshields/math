/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/InverseDerivative.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel
import SkewRestorationClock.EmbeddedInverse

/-!
# Derivatives of physical embedded inverses

The entries of all matrices are differentiated by the same scalar derivation.
Restricting or embedding a matrix does not create independent entry variables.
The inverse, creation, and moving-gauge identities are proved with an arbitrary derivative of the raw matrix.
The specialization to a particular physical shift and the identification of
the moving multiplier with Toeplitz multiplication are separate inputs.
-/

open scoped Matrix

namespace SkewRestorationClock

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
variable {ι I J L : Type*}

/-- Apply the same scalar derivation at every matrix entry. -/
def matrixDerivative (d : Derivation R K K) (A : Matrix I J K) : Matrix I J K := A.map d

private theorem derivative_mul_apply (d : Derivation R K K) (x y : K) :
    d (x * y) = d x * y + x * d y := by
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y (d x), add_comm]

/-- The entrywise Leibniz rule for rectangular matrices. -/
theorem matrix_derivative_mul [Fintype J] (d : Derivation R K K)
    (A : Matrix I J K) (B : Matrix J L K) :
    matrixDerivative d (A * B) = matrixDerivative d A * B + A * matrixDerivative d B := by
  ext i l
  simp only [matrixDerivative, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    map_sum, derivative_mul_apply, Finset.sum_add_distrib]

@[simp] theorem matrix_derivative_one [DecidableEq I] (d : Derivation R K K) :
    matrixDerivative d (1 : Matrix I I K) = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [matrixDerivative, hij]

@[simp] theorem matrix_derivative_neg (d : Derivation R K K) (A : Matrix I J K) :
    matrixDerivative d (-A) = -matrixDerivative d A := by
  ext i j
  exact map_neg d (A i j)

@[simp] theorem matrix_derivative_transpose (d : Derivation R K K) (A : Matrix I J K) :
    matrixDerivative d A.transpose = (matrixDerivative d A).transpose := rfl

@[simp] theorem matrix_derivative_submatrix (d : Derivation R K K) (A : Matrix I J K)
    {I' J' : Type*} (i : I' → I) (j : J' → J) :
    matrixDerivative d (A.submatrix i j) = (matrixDerivative d A).submatrix i j := rfl

/-- Differentiate a two-sided inverse of a matrix whose two index types can be different. -/
theorem matrix_inverse_derivative [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (d : Derivation R K K) (A : Matrix I J K) (B : Matrix J I K)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    matrixDerivative d B = -(B * matrixDerivative d A * B) := by
  have h : matrixDerivative d B * A + B * matrixDerivative d A = 0 := by
    rw [← matrix_derivative_mul, hBA, matrix_derivative_one]
  have h' : matrixDerivative d B * A = -(B * matrixDerivative d A) := by
    calc
      _ = (matrixDerivative d B * A + B * matrixDerivative d A) - B * matrixDerivative d A :=
        (add_sub_cancel_right _ _).symm
      _ = _ := by rw [h, zero_sub]
  calc
    _ = (matrixDerivative d B * A) * B := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    _ = _ := by rw [h', Matrix.neg_mul]

section Flags

variable {C : Type*} [Fintype ι] [DecidableEq ι]

private theorem identity_submatrix_sandwich (rows : I ↪ ι) (cols : C ↪ ι) (H : Matrix ι ι K) :
    (1 : Matrix ι ι K).submatrix rows id * H *
      ((1 : Matrix ι ι K).submatrix cols id).transpose = H.submatrix rows cols := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (cols j)]
  · simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single (rows i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Differentiate the actual negative inverse on its retained row and column coordinates.
The two inclusions and their zero padding remain fixed. -/
theorem embedded_negative_inverse_derivative [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] (d : Derivation R K K) (rows : I ↪ ι) (cols : C ↪ ι)
    (H : Matrix ι ι K) (B : Matrix C I K)
    (hAB : H.submatrix rows cols * B = 1) (hBA : B * H.submatrix rows cols = 1) :
    matrixDerivative d (embeddedNegativeInverse rows cols B) =
      embeddedNegativeInverse rows cols B * matrixDerivative d H *
        embeddedNegativeInverse rows cols B := by
  let U : Matrix ι C K := ((1 : Matrix ι ι K).submatrix cols id).transpose
  let V : Matrix I ι K := (1 : Matrix ι ι K).submatrix rows id
  let T := matrixDerivative d H
  have hU : matrixDerivative d U = 0 := by simp [U]
  have hV : matrixDerivative d V = 0 := by simp [V]
  have hT : V * T * U = T.submatrix rows cols := identity_submatrix_sandwich rows cols T
  have hB : matrixDerivative d B = -(B * T.submatrix rows cols * B) := by
    simpa only [T, matrix_derivative_submatrix] using
      matrix_inverse_derivative d (H.submatrix rows cols) B hAB hBA
  change matrixDerivative d (-(U * B * V)) = (-(U * B * V)) * T * (-(U * B * V))
  rw [matrix_derivative_neg, matrix_derivative_mul, matrix_derivative_mul,
    hU, hV, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, hB]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  calc
    _ = U * B * (V * T * U) * B * V := by
      rw [hT]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end Flags

/-- Apply the same scalar derivation to the entries of a column vector. -/
def columnDerivative (d : Derivation R K K) (v : I → K) : I → K := fun i => d (v i)

theorem column_derivative_add (d : Derivation R K K) (u v : I → K) :
    columnDerivative d (u + v) = columnDerivative d u + columnDerivative d v := by
  funext i
  exact map_add d (u i) (v i)

/-- The entrywise product rule for a matrix acting on a column. -/
theorem column_derivative_mulVec [Fintype J] (d : Derivation R K K)
    (A : Matrix I J K) (v : J → K) :
    columnDerivative d (A *ᵥ v) = matrixDerivative d A *ᵥ v + A *ᵥ columnDerivative d v := by
  funext i
  simp only [columnDerivative, Matrix.mulVec, dotProduct, matrixDerivative, Matrix.map_apply,
    Pi.add_apply, map_sum, derivative_mul_apply, Finset.sum_add_distrib]

/-- A basis column has zero derivative, since its entries are zero or one. -/
theorem column_derivative_basis [DecidableEq I] (d : Derivation R K K) (i : I) :
    columnDerivative d (Pi.single i (1 : K)) = 0 := by
  funext j
  by_cases h : j = i <;> simp [columnDerivative, h]

/-- The creation-column derivative is `P * (∂H) * g`. -/
theorem creation_column_derivative [Fintype ι] (d : Derivation R K K)
    (P H : Matrix ι ι K) (e₀ : ι → K) (he : columnDerivative d e₀ = 0)
    (hP : matrixDerivative d P = P * matrixDerivative d H * P) :
    columnDerivative d (creationColumn P H e₀) =
      P *ᵥ (matrixDerivative d H *ᵥ creationColumn P H e₀) := by
  simp only [creationColumn, column_derivative_add, column_derivative_mulVec, he,
    Matrix.mulVec_zero, zero_add, add_zero, hP, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, add_comm]

section MovingGauge

variable [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι K

/-- The normalized creation derivative is the normalized inverse applied to `(∂H) * e₀`.
To read `Q eₜ`, specialize `(∂H) * e₀` to the actual shifted basis column. -/
theorem normalized_creation_column_derivative (d : Derivation R K K) (G : Matˣ)
    (P H : Mat) (e₀ : ι → K) (he : columnDerivative d e₀ = 0)
    (hP : matrixDerivative d P = P * matrixDerivative d H * P)
    (hG : (↑G : Mat) *ᵥ e₀ = creationColumn P H e₀)
    (hComm : Commute (G : Mat) (matrixDerivative d H)) :
    (↑G⁻¹ : Mat) *ᵥ columnDerivative d (creationColumn P H e₀) =
      normalizedInverse G P *ᵥ (matrixDerivative d H *ᵥ e₀) := by
  have h : (↑G : Mat) *ᵥ (matrixDerivative d H *ᵥ e₀) =
      matrixDerivative d H *ᵥ creationColumn P H e₀ := by
    rw [Matrix.mulVec_mulVec, hComm.eq, ← Matrix.mulVec_mulVec, hG]
  rw [creation_column_derivative d P H e₀ he hP, ← h]
  simp only [normalizedInverse, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Differentiation of a moving conjugation retains both terms of the commutator.
Here the connection is the actual matrix `G⁻¹ * ∂G`, not an independently supplied
matrix derivative. -/
theorem normalized_inverse_derivative (d : Derivation R K K) (G : Matˣ) (P : Mat) :
    matrixDerivative d (normalizedInverse G P) =
      normalizedInverse G (matrixDerivative d P) +
        (normalizedInverse G P * ((↑G⁻¹ : Mat) * matrixDerivative d (↑G : Mat)) -
          ((↑G⁻¹ : Mat) * matrixDerivative d (↑G : Mat)) * normalizedInverse G P) := by
  let S : Mat := ↑G⁻¹
  let U : Mat := ↑G
  have hUS : U * S = 1 := G.mul_inv
  have hSU : S * U = 1 := G.inv_mul
  have hS : matrixDerivative d S = -(S * matrixDerivative d U * S) :=
    matrix_inverse_derivative d U S hUS hSU
  have hpos : (S * P * U) * (S * matrixDerivative d U) = S * P * matrixDerivative d U := by
    calc
      _ = (S * P) * (U * S) * matrixDerivative d U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUS, Matrix.mul_one]
  change matrixDerivative d (S * P * U) = S * matrixDerivative d P * U +
    ((S * P * U) * (S * matrixDerivative d U) - (S * matrixDerivative d U) * (S * P * U))
  rw [hpos, matrix_derivative_mul, matrix_derivative_mul, hS, Matrix.add_mul]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- The normalized formula with the actual raw insertion `∂H`, assuming it commutes
with the supplied gauge. A concrete Toeplitz development can identify the connection
`G⁻¹ * ∂G` with multiplication by the normalized creation derivative. -/
theorem normalized_inverse_derivative_from_raw (d : Derivation R K K) (G : Matˣ) (P H : Mat)
    (hP : matrixDerivative d P = P * matrixDerivative d H * P)
    (hComm : Commute (G : Mat) (matrixDerivative d H)) :
    matrixDerivative d (normalizedInverse G P) =
      normalizedInverse G P * matrixDerivative d H * normalizedInverse G P +
        (normalizedInverse G P * ((↑G⁻¹ : Mat) * matrixDerivative d (↑G : Mat)) -
          ((↑G⁻¹ : Mat) * matrixDerivative d (↑G : Mat)) * normalizedInverse G P) := by
  rw [normalized_inverse_derivative, hP]
  let S : Mat := ↑G⁻¹
  let U : Mat := ↑G
  let T := matrixDerivative d H
  have hUS : U * S = 1 := G.mul_inv
  have hUT : U * T = T * U := hComm.eq
  have h : S * (P * T * P) * U = (S * P * U) * T * (S * P * U) := by
    calc
      _ = (S * P) * T * (U * S) * P * U := by
        rw [hUS, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (S * P) * (T * U) * S * P * U := by simp only [Matrix.mul_assoc]
      _ = (S * P) * (U * T) * S * P * U := by rw [hUT]
      _ = _ := by simp only [Matrix.mul_assoc]
  exact congrArg (fun A : Mat => A + _) h

end MovingGauge

end SkewRestorationClock
