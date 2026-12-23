/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Riccati.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Derivatives of proper inverses and the Riccati equations

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`
(`eq:proper`, `eq:riccati`: the proper-inverse part).

All entries of all matrices are differentiated by one scalar derivation `d` (`matrixDerivative`),
as the paper differentiates all occurrences of one generator together.  For a retained index set
`I ↪ ι`, `properInverse` is `P = -Eᵗ K⁻¹ E` of `eq:proper`, with `E` the coordinate restriction
and `K = E H Eᵗ`.  Then `P H P = -P` and `∂P = P (∂H) P`, and, for a gauge unit `G`
commuting with `H` and `∂H`, the conjugate `Q = G⁻¹ P G` satisfies `Q H Q = -Q` and
`∂Q = Q (∂H) Q + [Q, G⁻¹ ∂G]` (the last line of `eq:riccati`, with `∂H = Tᵗ` and
`G⁻¹ ∂G = M_{Q eₜ}`).  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

section Derivative

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]

/-- Apply the scalar derivation `d` to every entry. -/
def matrixDerivative {I J : Type*} (d : Derivation R K K) (A : Matrix I J K) : Matrix I J K :=
  A.map d

theorem matrixDerivative_mul {I J L : Type*} [Fintype J] (d : Derivation R K K)
    (A : Matrix I J K) (B : Matrix J L K) :
    matrixDerivative d (A * B) = matrixDerivative d A * B + A * matrixDerivative d B := by
  ext i l
  simp only [matrixDerivative, Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem matrixDerivative_one {I : Type*} [DecidableEq I] (d : Derivation R K K) :
    matrixDerivative d (1 : Matrix I I K) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [matrixDerivative, h]

theorem matrixDerivative_neg {I J : Type*} (d : Derivation R K K) (A : Matrix I J K) :
    matrixDerivative d (-A) = -matrixDerivative d A := by
  ext i j
  simp [matrixDerivative]

theorem matrixDerivative_submatrix {I J I' J' : Type*} (d : Derivation R K K)
    (A : Matrix I J K) (f : I' → I) (g : J' → J) :
    matrixDerivative d (A.submatrix f g) = (matrixDerivative d A).submatrix f g := rfl

/-- Derivative of a two-sided inverse. -/
theorem matrixDerivative_inverse {I : Type*} [Fintype I] [DecidableEq I] (d : Derivation R K K)
    (A B : Matrix I I K) (hAB : A * B = 1) (hBA : B * A = 1) :
    matrixDerivative d B = -(B * matrixDerivative d A * B) := by
  have h : matrixDerivative d B * A + B * matrixDerivative d A = 0 := by
    rw [← matrixDerivative_mul, hBA, matrixDerivative_one]
  calc matrixDerivative d B = (matrixDerivative d B * A) * B := by
        rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    _ = -(B * matrixDerivative d A * B) := by
        rw [eq_neg_of_add_eq_zero_left h, Matrix.neg_mul]

end Derivative

section Proper

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
variable {ι I : Type*} [DecidableEq ι]

/-- The coordinate restriction `E : K^ι → K^I` along `I ↪ ι`. -/
def restrict (e : I ↪ ι) : Matrix I ι K := (1 : Matrix ι ι K).submatrix e id

theorem matrixDerivative_restrict (d : Derivation R K K) (e : I ↪ ι) :
    matrixDerivative d (restrict (K := K) e) = 0 := by
  ext i j
  by_cases h : e i = j <;> simp [matrixDerivative, restrict, Matrix.one_apply, h]

variable [Fintype ι]

theorem restrict_mul_mul_transpose (e : I ↪ ι) (H : Matrix ι ι K) :
    restrict e * H * (restrict e).transpose = H.submatrix e e := by
  ext i j
  simp only [restrict, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id]
  simp [Finset.sum_ite_eq, mul_ite]

variable [Fintype I]

/-- The proper inverse `P = -Eᵗ K⁻¹ E` of `eq:proper`, for `K⁻¹ = B`. -/
def properInverse (e : I ↪ ι) (B : Matrix I I K) : Matrix ι ι K :=
  -((restrict e).transpose * B * restrict e)

variable [DecidableEq I] (d : Derivation R K K) (e : I ↪ ι) (H : Matrix ι ι K) (B : Matrix I I K)

/-- `P H P = -P`. -/
theorem properInverse_contract (hAB : H.submatrix e e * B = 1) :
    properInverse e B * H * properInverse e B = -properInverse e B := by
  have key : restrict e * (H * (restrict e).transpose) = H.submatrix e e := by
    rw [← Matrix.mul_assoc]; exact restrict_mul_mul_transpose e H
  have hBHB : B * (H.submatrix e e * B) = B := by rw [hAB, Matrix.mul_one]
  have : (restrict e).transpose * B * restrict e * H * ((restrict e).transpose * B * restrict e)
      = (restrict e).transpose * B * restrict e := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H (restrict e).transpose, ← Matrix.mul_assoc (restrict e) (H * _), key,
      ← Matrix.mul_assoc (H.submatrix e e) B, ← Matrix.mul_assoc B (H.submatrix e e * B), hBHB]
  simp only [properInverse, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [this]

/-- `∂P = P (∂H) P`, the first line of `eq:riccati`. -/
theorem matrixDerivative_properInverse (hAB : H.submatrix e e * B = 1)
    (hBA : B * H.submatrix e e = 1) :
    matrixDerivative d (properInverse e B) =
      properInverse e B * matrixDerivative d H * properInverse e B := by
  have hB := matrixDerivative_inverse d _ B hAB hBA
  have hE := matrixDerivative_restrict (K := K) d e
  have hT : matrixDerivative d (restrict (K := K) e).transpose = 0 := by
    ext i j
    simpa [matrixDerivative] using congrFun (congrFun hE j) i
  have key : restrict e * (matrixDerivative d H * (restrict e).transpose) =
      (matrixDerivative d H).submatrix e e := by
    rw [← Matrix.mul_assoc]; exact restrict_mul_mul_transpose e _
  have hsub : matrixDerivative d (H.submatrix e e) = (matrixDerivative d H).submatrix e e := rfl
  rw [hsub] at hB
  unfold properInverse
  rw [matrixDerivative_neg, matrixDerivative_mul, matrixDerivative_mul, hT, hE, hB]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixDerivative d H) (restrict e).transpose,
    ← Matrix.mul_assoc (restrict e) (matrixDerivative d H * _), key]

end Proper

section Gauge

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q = G⁻¹ P G` for a gauge unit `G`. -/
def conjugate (G : (Matrix ι ι K)ˣ) (P : Matrix ι ι K) : Matrix ι ι K :=
  (↑G⁻¹ : Matrix ι ι K) * P * (↑G : Matrix ι ι K)

/-- `Q H Q = -Q` when `G` commutes with `H`. -/
theorem conjugate_contract (G : (Matrix ι ι K)ˣ) (P H : Matrix ι ι K)
    (hGH : Commute (G : Matrix ι ι K) H) (hP : P * H * P = -P) :
    conjugate G P * H * conjugate G P = -conjugate G P := by
  have h : conjugate G P * H = conjugate G (P * H) := by
    unfold conjugate
    calc _ = ((↑G⁻¹ : Matrix ι ι K) * P) * (↑G * H) := by simp only [Matrix.mul_assoc]
      _ = ((↑G⁻¹ : Matrix ι ι K) * P) * (H * ↑G) := by rw [hGH.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h]
  unfold conjugate
  calc _ = (↑G⁻¹ : Matrix ι ι K) * (P * H * P) * ↑G := by
        have : (↑G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K) = 1 := G.mul_inv
        calc _ = ((↑G⁻¹ : Matrix ι ι K) * (P * H)) *
                ((↑G : Matrix ι ι K) * (↑G⁻¹ : Matrix ι ι K)) * P * ↑G := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [this]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = _ := by rw [hP]; simp

/-- Differentiation of a moving conjugation keeps both terms of the commutator. -/
theorem matrixDerivative_conjugate (d : Derivation R K K) (G : (Matrix ι ι K)ˣ)
    (P : Matrix ι ι K) :
    matrixDerivative d (conjugate G P) =
      conjugate G (matrixDerivative d P) +
        (conjugate G P * ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d (G : Matrix ι ι K)) -
          ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d (G : Matrix ι ι K)) * conjugate G P) := by
  set S : Matrix ι ι K := (↑G⁻¹ : Matrix ι ι K)
  set U : Matrix ι ι K := ↑G
  have hUS : U * S = 1 := G.mul_inv
  have hSU : S * U = 1 := G.inv_mul
  have hS : matrixDerivative d S = -(S * matrixDerivative d U * S) :=
    matrixDerivative_inverse d U S hUS hSU
  have hpos : (S * P * U) * (S * matrixDerivative d U) = S * P * matrixDerivative d U := by
    calc _ = (S * P) * (U * S) * matrixDerivative d U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUS, Matrix.mul_one]
  change matrixDerivative d (S * P * U) = S * matrixDerivative d P * U +
    ((S * P * U) * (S * matrixDerivative d U) - (S * matrixDerivative d U) * (S * P * U))
  rw [hpos, matrixDerivative_mul, matrixDerivative_mul, hS, Matrix.add_mul]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- The Riccati equation for the moving gauge: if `∂P = P (∂H) P` and `G` commutes with `∂H`,
then `∂Q = Q (∂H) Q + [Q, G⁻¹ ∂G]` (the last line of `eq:riccati`). -/
theorem matrixDerivative_conjugate_riccati (d : Derivation R K K) (G : (Matrix ι ι K)ˣ)
    (P H : Matrix ι ι K) (hP : matrixDerivative d P = P * matrixDerivative d H * P)
    (hComm : Commute (G : Matrix ι ι K) (matrixDerivative d H)) :
    matrixDerivative d (conjugate G P) =
      conjugate G P * matrixDerivative d H * conjugate G P +
        (conjugate G P * ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d (G : Matrix ι ι K)) -
          ((↑G⁻¹ : Matrix ι ι K) * matrixDerivative d (G : Matrix ι ι K)) * conjugate G P) := by
  rw [matrixDerivative_conjugate, hP]
  set S : Matrix ι ι K := (↑G⁻¹ : Matrix ι ι K)
  set U : Matrix ι ι K := ↑G
  have hUS : U * S = 1 := G.mul_inv
  have h : S * (P * matrixDerivative d H * P) * U =
      (S * P * U) * matrixDerivative d H * (S * P * U) := by
    calc _ = (S * P) * matrixDerivative d H * (U * S) * P * U := by
          rw [hUS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (S * P) * (matrixDerivative d H * U) * S * P * U := by simp only [Matrix.mul_assoc]
      _ = (S * P) * (U * matrixDerivative d H) * S * P * U := by rw [← hComm.eq]
      _ = _ := by simp only [Matrix.mul_assoc]
  exact congrArg (fun A : Matrix ι ι K => A + _) h

end Gauge

end SkewRibbonAYB
