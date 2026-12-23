/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.InverseDerivative

/-!
# The mixed second derivative of a moving conjugation

For a unit `G`, the normalized inverse `Q = G⁻¹ P G` and two derivations `∂₁`, `∂₂`, with
connections `Γᵢ = G⁻¹ ∂ᵢ G`, the mixed second derivative is expressed through the second
derivative of `P`, the first derivatives of `P`, the connections and the mixed derivative of `G`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem md_add (d : Derivation R K K) (A B : Matrix ι ι K) :
    matrixDerivative d (A + B) = matrixDerivative d A + matrixDerivative d B := by
  ext i j; simp [matrixDerivative]

omit [Fintype ι] [DecidableEq ι] in
private theorem md_sub (d : Derivation R K K) (A B : Matrix ι ι K) :
    matrixDerivative d (A - B) = matrixDerivative d A - matrixDerivative d B := by
  ext i j; simp [matrixDerivative]

/-- Derivative of a connection `G⁻¹ ∂₁ G` along a second derivation. -/
theorem connection_derivative (d₁ d₂ : Derivation R K K) (G : (Matrix ι ι K)ˣ) :
    matrixDerivative d₂ ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₁ (↑G : Matrix ι ι K)) =
      (↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₂ (matrixDerivative d₁ (↑G : Matrix ι ι K)) -
        ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₂ (↑G : Matrix ι ι K)) *
          ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₁ (↑G : Matrix ι ι K)) := by
  have hS : matrixDerivative d₂ (↑G⁻¹ : Matrix ι ι K) =
      -((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₂ (↑G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K)) :=
    matrix_inverse_derivative d₂ _ _ G.mul_inv G.inv_mul
  rw [matrix_derivative_mul, hS]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- The mixed second derivative of `G⁻¹ P G`. -/
theorem normalized_inverse_second_derivative (d₁ d₂ : Derivation R K K)
    (G : (Matrix ι ι K)ˣ) (P : Matrix ι ι K) :
    let S : Matrix ι ι K := ↑G⁻¹
    let Q := normalizedInverse G P
    let Γ₁ := S * matrixDerivative d₁ (↑G : Matrix ι ι K)
    let Γ₂ := S * matrixDerivative d₂ (↑G : Matrix ι ι K)
    let Γ₂₁ := S * matrixDerivative d₂ (matrixDerivative d₁ (↑G : Matrix ι ι K))
    matrixDerivative d₂ (matrixDerivative d₁ Q) =
      normalizedInverse G (matrixDerivative d₂ (matrixDerivative d₁ P)) +
        (normalizedInverse G (matrixDerivative d₁ P) * Γ₂ -
          Γ₂ * normalizedInverse G (matrixDerivative d₁ P)) +
        ((normalizedInverse G (matrixDerivative d₂ P) + (Q * Γ₂ - Γ₂ * Q)) * Γ₁ +
          Q * (Γ₂₁ - Γ₂ * Γ₁) -
          ((Γ₂₁ - Γ₂ * Γ₁) * Q + Γ₁ * (normalizedInverse G (matrixDerivative d₂ P) +
            (Q * Γ₂ - Γ₂ * Q)))) := by
  intro S Q Γ₁ Γ₂ Γ₂₁
  have h1 := normalized_inverse_derivative d₁ G P
  have h2 := normalized_inverse_derivative d₂ G (matrixDerivative d₁ P)
  have h3 := normalized_inverse_derivative d₂ G P
  have hc := connection_derivative d₁ d₂ G
  rw [h1, md_add, md_sub, h2,
    matrix_derivative_mul d₂ (normalizedInverse G P)
      ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₁ (↑G : Matrix ι ι K)),
    matrix_derivative_mul d₂ ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d₁ (↑G : Matrix ι ι K))
      (normalizedInverse G P), hc, h3]
end SkewRestorationBash
