/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.InverseDerivative
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.Exit.CellsThreeBand

/-!
# The mixed derivative of the creation column

For two derivations `∂₁`, `∂₂` with `∂ᵢ P = P (∂ᵢ H) P`, `∂ᵢ e₀ = 0` and `∂₂ ∂₁ H = 0`, the
creation column `g = e₀ + P H e₀` has mixed derivative
`∂₂ ∂₁ g = (P H₂ P H₁ + P H₁ P H₂) g`, with `Hᵢ = ∂ᵢ H`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
variable {ι : Type*} [Fintype ι]

theorem creation_mixed_derivative (d₁ d₂ : Derivation R K K) (P H : Matrix ι ι K)
    (e₀ : ι → K) (he₁ : columnDerivative d₁ e₀ = 0) (he₂ : columnDerivative d₂ e₀ = 0)
    (hP₁ : matrixDerivative d₁ P = P * matrixDerivative d₁ H * P)
    (hP₂ : matrixDerivative d₂ P = P * matrixDerivative d₂ H * P)
    (hmix : matrixDerivative d₂ (matrixDerivative d₁ H) = 0) :
    columnDerivative d₂ (columnDerivative d₁ (creationColumn P H e₀)) =
      (P * matrixDerivative d₂ H * P * matrixDerivative d₁ H +
        P * matrixDerivative d₁ H * P * matrixDerivative d₂ H) *ᵥ creationColumn P H e₀ := by
  rw [creation_column_derivative d₁ P H e₀ he₁ hP₁, column_derivative_mulVec d₂ P,
    column_derivative_mulVec d₂ (matrixDerivative d₁ H),
    creation_column_derivative d₂ P H e₀ he₂ hP₂, hP₂, hmix]
  simp only [Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.mul_assoc]


section Product

variable {n : ℕ}

theorem truncated_coefficient_column_derivative (d : Derivation R K K) (x : Fin n → K) (j : ℕ) :
    truncatedCoefficient (columnDerivative d x) j = d (truncatedCoefficient x j) := by
  unfold truncatedCoefficient columnDerivative
  split_ifs <;> simp

/-- Product rule for multiplication modulo `z^n`. -/
theorem column_derivative_truncated_mul (d : Derivation R K K) (x y : Fin n → K) :
    columnDerivative d (truncatedMul x y) =
      truncatedMul (columnDerivative d x) y + truncatedMul x (columnDerivative d y) := by
  funext j
  simp only [columnDerivative, truncatedMul, Shields.convCoeff, map_sum, Pi.add_apply,
    truncated_coefficient_column_derivative, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Mixed product rule for multiplication modulo `z^n`. -/
theorem column_derivative_truncated_mul_mixed (d₁ d₂ : Derivation R K K) (x y : Fin n → K) :
    columnDerivative d₂ (columnDerivative d₁ (truncatedMul x y)) =
      (truncatedMul (columnDerivative d₂ (columnDerivative d₁ x)) y +
        truncatedMul (columnDerivative d₁ x) (columnDerivative d₂ y)) +
      (truncatedMul (columnDerivative d₂ x) (columnDerivative d₁ y) +
        truncatedMul x (columnDerivative d₂ (columnDerivative d₁ y))) := by
  rw [column_derivative_truncated_mul d₁, column_derivative_add, column_derivative_truncated_mul d₂,
    column_derivative_truncated_mul d₂]

end Product


section Caps

open SkewCoframeRigidity.Coframe (CohField)
variable {n : ℕ}

/-- The creation column of a cap is its gauge's coefficient column. -/
theorem cap_gauge_coefficients (B : PhysicalCoframeCap n) :
    coframeCoefficients B.gauge =
      creationColumn B.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1) := by
  unfold coframeCoefficients
  change Shields.toeplitzLower B.coefficients (n + 1) *ᵥ Pi.single 0 1 = _
  rw [toeplitz_lower_mulVec_first]
  funext i
  exact dite_eq_left i.isLt

/-- First derivative of the creation column of a cap in a positive raw. -/
theorem cap_creation_first (B : PhysicalCoframeCap n) {u : ℕ} (hu : 0 < u) :
    columnDerivative (rawLetterDerivation u) (coframeCoefficients B.gauge) =
      B.negativeInverse *ᵥ (physicalShift (n + 1) u *ᵥ coframeCoefficients B.gauge) := by
  have hP := physical_embedded_inverse_derivative hu B.rowEmbedding B.colEmbedding B.inverse
    B.raw_mul_inverse B.inverse_mul_raw
  have hH := matrix_derivative_physical_raw (n + 1) u hu
  rw [cap_gauge_coefficients, creation_column_derivative _ _ _ _ (column_derivative_basis _ 0)
    (by rw [hH]; exact hP), hH]

/-- Mixed second derivative of the creation column of a cap in two positive raws. -/
theorem cap_creation_mixed (B : PhysicalCoframeCap n) {u t : ℕ} (hu : 0 < u) (ht : 0 < t) :
    columnDerivative (rawLetterDerivation t)
        (columnDerivative (rawLetterDerivation u) (coframeCoefficients B.gauge)) =
      (B.negativeInverse * physicalShift (n + 1) t * B.negativeInverse * physicalShift (n + 1) u +
        B.negativeInverse * physicalShift (n + 1) u * B.negativeInverse *
          physicalShift (n + 1) t) *ᵥ coframeCoefficients B.gauge := by
  have hPu := physical_embedded_inverse_derivative hu B.rowEmbedding B.colEmbedding B.inverse
    B.raw_mul_inverse B.inverse_mul_raw
  have hPt := physical_embedded_inverse_derivative ht B.rowEmbedding B.colEmbedding B.inverse
    B.raw_mul_inverse B.inverse_mul_raw
  have hHu := matrix_derivative_physical_raw (n + 1) u hu
  have hHt := matrix_derivative_physical_raw (n + 1) t ht
  have hmix : matrixDerivative (rawLetterDerivation t)
      (matrixDerivative (rawLetterDerivation u) (physicalRawMatrix (n + 1))) = 0 := by
    ext i j
    exact physical_raw_matrix_mixed_zero t u i j
  rw [cap_gauge_coefficients]
  have := creation_mixed_derivative (rawLetterDerivation u) (rawLetterDerivation t)
    B.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1)
    (column_derivative_basis _ 0) (column_derivative_basis _ 0) (by rw [hHu]; exact hPu)
    (by rw [hHt]; exact hPt) hmix
  rw [this, hHu, hHt]

/-- The first response of a cap's creation column to the raw `u`. -/
noncomputable def capFirst (B : PhysicalCoframeCap n) (u : ℕ) : Fin (n + 1) → CohField :=
  B.negativeInverse *ᵥ (physicalShift (n + 1) u *ᵥ coframeCoefficients B.gauge)

/-- The mixed response of a cap's creation column to the raws `u` and `t`. -/
noncomputable def capMixed (B : PhysicalCoframeCap n) (u t : ℕ) : Fin (n + 1) → CohField :=
  (B.negativeInverse * physicalShift (n + 1) t * B.negativeInverse * physicalShift (n + 1) u +
    B.negativeInverse * physicalShift (n + 1) u * B.negativeInverse *
      physicalShift (n + 1) t) *ᵥ coframeCoefficients B.gauge

/-- The twice-differentiated paired product identity: if the truncated products of the creation
columns of `A, B` and of `C, D` agree, so do their mixed derivatives in two positive raws. -/
theorem cap_pair_mixed_eq (A B C D : PhysicalCoframeCap n) {u t : ℕ} (hu : 0 < u) (ht : 0 < t)
    (h : truncatedMul (coframeCoefficients A.gauge) (coframeCoefficients B.gauge) =
      truncatedMul (coframeCoefficients C.gauge) (coframeCoefficients D.gauge)) :
    (truncatedMul (capMixed A u t) (coframeCoefficients B.gauge) +
        truncatedMul (capFirst A u) (capFirst B t)) +
      (truncatedMul (capFirst A t) (capFirst B u) +
        truncatedMul (coframeCoefficients A.gauge) (capMixed B u t)) =
    (truncatedMul (capMixed C u t) (coframeCoefficients D.gauge) +
        truncatedMul (capFirst C u) (capFirst D t)) +
      (truncatedMul (capFirst C t) (capFirst D u) +
        truncatedMul (coframeCoefficients C.gauge) (capMixed D u t)) := by
  have h2 := congrArg (fun x => columnDerivative (rawLetterDerivation t)
    (columnDerivative (rawLetterDerivation u) x)) h
  simp only [column_derivative_truncated_mul_mixed] at h2
  simp only [cap_creation_mixed _ hu ht] at h2
  simp only [cap_creation_first _ hu, cap_creation_first _ ht] at h2
  exact h2

end Caps

end SkewRestorationBash
