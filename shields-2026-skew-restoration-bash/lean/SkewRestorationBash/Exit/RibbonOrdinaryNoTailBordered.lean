/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inverse of a bordered matrix

For \(A=\begin{pmatrix}A'&b\\ c^{\mathsf T}&h\end{pmatrix}\) with \(A'\) invertible and
\(\chi=h-c^{\mathsf T}A'^{-1}b\neq0\), the inverse of \(A\) is the inverse of the minor extended
by zero, plus \(\chi^{-1}\) times the rank-one tensor of the column \((-A'^{-1}b,1)\) with the
row \((-c^{\mathsf T}A'^{-1},1)\).
-/

open scoped Matrix

namespace SkewRestorationBash

noncomputable section Bordered

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [Field K]

/-- The bordered matrix on `m ⊕ Unit`. -/
def borderedMatrix (A' : Matrix m m K) (b c : m → K) (h : K) : Matrix (m ⊕ Unit) (m ⊕ Unit) K :=
  Matrix.of fun i j => match i, j with
    | .inl i, .inl j => A' i j
    | .inl i, .inr _ => b i
    | .inr _, .inl j => c j
    | .inr _, .inr _ => h

/-- The bordering column. -/
def borderColumn (A' : Matrix m m K) (b : m → K) : m ⊕ Unit → K :=
  Sum.elim (fun i => -((A'⁻¹).mulVec b) i) (fun _ => 1)

/-- The bordering row. -/
def borderRow (A' : Matrix m m K) (c : m → K) : m ⊕ Unit → K :=
  Sum.elim (fun j => -(Matrix.vecMul c A'⁻¹) j) (fun _ => 1)

/-- The Schur complement of the corner. -/
def borderSchur (A' : Matrix m m K) (b c : m → K) (h : K) : K :=
  h - c ⬝ᵥ ((A'⁻¹).mulVec b)

/-- The candidate inverse. -/
def borderedInverse (A' : Matrix m m K) (b c : m → K) (h : K) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) K :=
  Matrix.of (fun i j => match i, j with
      | .inl i, .inl j => A'⁻¹ i j
      | _, _ => 0) +
    (borderSchur A' b c h)⁻¹ • Matrix.vecMulVec (borderColumn A' b) (borderRow A' c)

/-- The bordered inverse is a right inverse. -/
theorem borderedMatrix_mul_borderedInverse (A' : Matrix m m K) (hA : IsUnit A'.det)
    (b c : m → K) (h : K) (hχ : borderSchur A' b c h ≠ 0) :
    borderedMatrix A' b c h * borderedInverse A' b c h = 1 := by
  have hI : A' * A'⁻¹ = 1 := Matrix.mul_nonsing_inv A' hA
  have hAu : ∀ i, ∑ k, A' i k * (-((A'⁻¹).mulVec b) k) = - b i := by
    intro i
    have := congrFun (show A'.mulVec (fun k => -((A'⁻¹).mulVec b) k) = -b by
      rw [show (fun k => -((A'⁻¹).mulVec b) k) = -((A'⁻¹).mulVec b) from rfl, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, hI, Matrix.one_mulVec]) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hcu : ∑ k, c k * (-((A'⁻¹).mulVec b) k) + h = borderSchur A' b c h := by
    simp only [borderSchur, dotProduct, mul_neg, Finset.sum_neg_distrib]; ring
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, borderedMatrix, borderedInverse,
      Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      borderColumn, borderRow, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  · have e1 : ∑ x, A' i x * A'⁻¹ x j = (1 : Matrix m m K) i j := by
      rw [← Matrix.mul_apply, hI]
    have e2 : ∑ a, A' i a * ((borderSchur A' b c h)⁻¹ *
        (-((A'⁻¹).mulVec b) a * -(Matrix.vecMul c A'⁻¹) j)) =
        (borderSchur A' b c h)⁻¹ * (-(Matrix.vecMul c A'⁻¹) j) * (-b i) := by
      rw [← hAu i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e3 : (1 : Matrix (m ⊕ Unit) (m ⊕ Unit) K) (Sum.inl i) (Sum.inl j) =
        (1 : Matrix m m K) i j := by simp [Matrix.one_apply]
    rw [e1, e2, e3]; ring
  · have e2 : ∑ a, A' i a * ((borderSchur A' b c h)⁻¹ * (-((A'⁻¹).mulVec b) a * 1)) =
        (borderSchur A' b c h)⁻¹ * (-b i) := by
      rw [← hAu i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e3 : (1 : Matrix (m ⊕ Unit) (m ⊕ Unit) K) (Sum.inl i) (Sum.inr j) = 0 := by
      simp [Matrix.one_apply]
    rw [e2, e3]; simp; ring
  · have e1 : ∑ x, c x * A'⁻¹ x j = Matrix.vecMul c A'⁻¹ j := by
      simp [Matrix.vecMul, dotProduct]
    have e2 : ∑ a, c a * ((borderSchur A' b c h)⁻¹ *
        (-((A'⁻¹).mulVec b) a * -(Matrix.vecMul c A'⁻¹) j)) =
        (borderSchur A' b c h)⁻¹ * (-(Matrix.vecMul c A'⁻¹) j) *
          (∑ k, c k * (-((A'⁻¹).mulVec b) k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e3 : (1 : Matrix (m ⊕ Unit) (m ⊕ Unit) K) (Sum.inr i) (Sum.inl j) = 0 := by
      simp [Matrix.one_apply]
    have hs : ∑ k, c k * (-((A'⁻¹).mulVec b) k) = borderSchur A' b c h - h := by
      rw [← hcu]; ring
    rw [e1, e2, e3, hs]
    field_simp
    ring
  · have hs : ∑ k, c k * (-((A'⁻¹).mulVec b) k) = borderSchur A' b c h - h := by
      rw [← hcu]; ring
    have e2 : ∑ a, c a * ((borderSchur A' b c h)⁻¹ * (-((A'⁻¹).mulVec b) a * 1)) =
        (borderSchur A' b c h)⁻¹ * (borderSchur A' b c h - h) := by
      rw [← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e3 : (1 : Matrix (m ⊕ Unit) (m ⊕ Unit) K) (Sum.inr i) (Sum.inr j) = 1 := by
      have : i = j := Subsingleton.elim _ _
      simp [Matrix.one_apply, this]
    rw [e2, e3]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    field_simp
    ring

/-- The bordered inverse is also a left inverse. -/
theorem borderedInverse_mul_borderedMatrix (A' : Matrix m m K) (hA : IsUnit A'.det)
    (b c : m → K) (h : K) (hχ : borderSchur A' b c h ≠ 0) :
    borderedInverse A' b c h * borderedMatrix A' b c h = 1 :=
  mul_eq_one_comm.mp (borderedMatrix_mul_borderedInverse A' hA b c h hχ)

/-- The inverse of the bordered matrix. -/
theorem borderedMatrix_inv (A' : Matrix m m K) (hA : IsUnit A'.det)
    (b c : m → K) (h : K) (hχ : borderSchur A' b c h ≠ 0) :
    (borderedMatrix A' b c h)⁻¹ = borderedInverse A' b c h :=
  Matrix.inv_eq_right_inv (borderedMatrix_mul_borderedInverse A' hA b c h hχ)

end Bordered

section Jacobi

variable {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
  {K : Type*} [Field K]

/-- The minor inverse read off an inverse with a nonzero corner: if \(A\) and \(X\) are mutually
inverse and the corner of \(X\) is nonzero, then \(X_{11}-x_{22}^{-1}X_{12}X_{21}\) is a two-sided
inverse of the minor \(A_{11}\). -/
theorem minor_inverse_of_corner_ne_zero
    (A : Matrix (m₁ ⊕ Unit) (m₂ ⊕ Unit) K) (X : Matrix (m₂ ⊕ Unit) (m₁ ⊕ Unit) K)
    (hAX : A * X = 1) (hXA : X * A = 1) (hx : X (Sum.inr ()) (Sum.inr ()) ≠ 0) :
    A.toBlocks₁₁ * (X.toBlocks₁₁ - (X (Sum.inr ()) (Sum.inr ()))⁻¹ •
        (X.toBlocks₁₂ * X.toBlocks₂₁)) = 1 ∧
      (X.toBlocks₁₁ - (X (Sum.inr ()) (Sum.inr ()))⁻¹ • (X.toBlocks₁₂ * X.toBlocks₂₁)) *
        A.toBlocks₁₁ = 1 := by
  set a := X (Sum.inr ()) (Sum.inr ()) with ha
  have hX22 : X.toBlocks₂₂ = a • (1 : Matrix Unit Unit K) := by
    ext i j
    cases i; cases j
    simp [Matrix.toBlocks₂₂, a, Matrix.one_apply]
  have eA : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks A).symm
  have eX : X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks X).symm
  have h1 := hAX
  have h2 := hXA
  rw [eA, eX, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1 h2
  obtain ⟨h11, h12, -, -⟩ := h1
  obtain ⟨g11, -, g21, -⟩ := h2
  rw [hX22, Matrix.mul_smul, Matrix.mul_one] at h12
  rw [hX22, Matrix.smul_mul, Matrix.one_mul] at g21
  have k1 : A.toBlocks₁₁ * X.toBlocks₁₂ = -(a • A.toBlocks₁₂) := eq_neg_of_add_eq_zero_left h12
  have k2 : X.toBlocks₂₁ * A.toBlocks₁₁ = -(a • A.toBlocks₂₁) := eq_neg_of_add_eq_zero_left g21
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, k1, Matrix.neg_mul,
      Matrix.smul_mul, smul_neg, smul_smul, inv_mul_cancel₀ hx, one_smul, sub_neg_eq_add]
    exact h11
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, k2, Matrix.mul_neg, Matrix.mul_smul,
      smul_neg, smul_smul, inv_mul_cancel₀ hx, one_smul, sub_neg_eq_add]
    exact g11

end Jacobi

end SkewRestorationBash
