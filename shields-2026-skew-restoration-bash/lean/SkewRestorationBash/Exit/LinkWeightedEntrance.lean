/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LinkQuotient

/-!
# The weighted entrance of the original link (`a25tangent:weighted-entrance`)

Two actual links with the same coframes `g, c` and matched quotients have equal Hessians
(`link_hessian`).  Subtracting them, with `R = P_B - P_C` and `K = C G⁻¹`, the invertible outer
factors cancel and the relation is `K R + R* K = 0` with `R* = J Rᵗ J`.  Lower triangular Toeplitz
matrices commute and are persymmetric, which is what turns `Kᵗ J R + Rᵗ J K = 0` into this form.
-/

open MvPolynomial Matrix

namespace SkewRestorationBash

section Toeplitz

variable {K : Type*} [Field K] {d : ℕ}

theorem reflectOn_mul_apply (X : Matrix (Fin d) (Fin d) K) (a b : Fin d) :
    ((reflectOn d : Matrix (Fin d) (Fin d) K) * X) a b = X (Fin.rev a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev a)]
  · simp [reflectOn]
  · intro x _ hx; simp [reflectOn, hx]
  · simp

theorem mul_reflectOn_apply (X : Matrix (Fin d) (Fin d) K) (a b : Fin d) :
    (X * (reflectOn d : Matrix (Fin d) (Fin d) K)) a b = X a (Fin.rev b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
  · simp [reflectOn]
  · intro x _ hx
    have : b ≠ Fin.rev x := fun h => hx (by rw [h, Fin.rev_rev])
    simp [reflectOn, this]
  · simp

theorem reflectOn_mul_self : (reflectOn d : Matrix (Fin d) (Fin d) K) * reflectOn d = 1 := by
  ext a b
  rw [reflectOn_mul_apply]
  by_cases h : a = b
  · subst h; simp [reflectOn]
  · have : b ≠ a := fun e => h e.symm
    simp [reflectOn, h, this]

theorem reflectOn_transpose : (reflectOn d : Matrix (Fin d) (Fin d) K)ᵀ = reflectOn d := by
  ext a b
  simp only [Matrix.transpose_apply, reflectOn]
  by_cases h : b = Fin.rev a
  · subst h; simp
  · have : a ≠ Fin.rev b := fun e => h (by rw [e, Fin.rev_rev])
    simp [h, this]

/-- A lower triangular Toeplitz matrix is persymmetric. -/
theorem toeplitzOn_persymmetric (c : ℕ → K) :
    reflectOn d * (toeplitzOn d c)ᵀ * reflectOn d = toeplitzOn d c := by
  ext a b
  rw [mul_reflectOn_apply, reflectOn_mul_apply]
  simp only [Matrix.transpose_apply, toeplitzOn, Fin.val_rev]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : (b : ℕ) ≤ a
  · rw [if_pos h, if_pos (by omega)]
    congr 1; omega
  · rw [if_neg h, if_neg (by omega)]

theorem toeplitzOn_comm (g c : ℕ → K) :
    toeplitzOn d g * toeplitzOn d c = toeplitzOn d c * toeplitzOn d g := by
  have key : ∀ g c : ℕ → K, ∀ a b : Fin d,
      (toeplitzOn d g * toeplitzOn d c) a b =
        ∑ k ∈ Finset.Icc (b : ℕ) a, g (a - k) * c (k - b) := by
    intro g c a b
    rw [Matrix.mul_apply]
    have h1 : ∀ k : Fin d, toeplitzOn d g a k * toeplitzOn d c k b =
        (fun k : ℕ => (if k ≤ (a : ℕ) then g (a - k) else 0) *
          (if (b : ℕ) ≤ k then c (k - b) else 0)) k := fun k => rfl
    rw [Finset.sum_congr rfl (fun k _ => h1 k)]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (if k ≤ (a : ℕ) then g (a - k) else 0) *
          (if (b : ℕ) ≤ k then c (k - b) else 0)) d]
    have ha := a.isLt
    have hsub : Finset.Icc (b : ℕ) a ⊆ Finset.range d := by
      intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    have hzero : ∀ k ∈ Finset.range d, k ∉ Finset.Icc (b : ℕ) a →
        (fun k : ℕ => (if k ≤ (a : ℕ) then g (a - k) else 0) *
          (if (b : ℕ) ≤ k then c (k - b) else 0)) k = 0 := by
      intro k _ hk
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      by_cases h : k ≤ (a : ℕ)
      · have h2 : k < (b : ℕ) := by omega
        simp [not_le.mpr h2]
      · simp [h]
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    simp [hk.1, hk.2]
  ext a b
  rw [key, key]
  refine Finset.sum_nbij' (fun k => (a : ℕ) + b - k) (fun k => (a : ℕ) + b - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have e1 : (a : ℕ) - k = ((a : ℕ) + b - k) - b := by omega
    have e2 : (a : ℕ) + b - k - (a : ℕ) = (k : ℕ) - b - (k - b) + 0 := by omega
    rw [mul_comm]
    congr 2 <;> omega

theorem toeplitzOn_det (g : ℕ → K) (hg : g 0 ≠ 0) : (toeplitzOn d g).det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [toeplitzOn, hg]
  · intro i j hij
    simp only [toeplitzOn]
    have : ¬ (j : ℕ) ≤ i := by
      have := Fin.lt_def.mp (show i < j from hij); omega
    simp [this]

end Toeplitz


section Entrance

variable {K : Type*} [Field K] {d : ℕ}

/-- Persymmetry passes to the inverse. -/
theorem persymmetric_inv (X : Matrix (Fin d) (Fin d) K) (hX : IsUnit X.det)
    (h : reflectOn d * Xᵀ * reflectOn d = X) :
    reflectOn d * (X⁻¹)ᵀ * reflectOn d = X⁻¹ := by
  have hJ := (reflectOn_mul_self : (reflectOn d : Matrix (Fin d) (Fin d) K) * reflectOn d = 1)
  have hXJ : X * reflectOn d = reflectOn d * Xᵀ := by
    calc X * reflectOn d = (reflectOn d * Xᵀ * reflectOn d) * reflectOn d := by rw [h]
      _ = reflectOn d * Xᵀ := by rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc X * (reflectOn d * (X⁻¹)ᵀ * reflectOn d)
      = (X * reflectOn d) * (X⁻¹)ᵀ * reflectOn d := by simp only [Matrix.mul_assoc]
    _ = reflectOn d * (Xᵀ * (X⁻¹)ᵀ) * reflectOn d := by rw [hXJ]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hX, Matrix.transpose_one,
        Matrix.mul_one, hJ]

/-- **`a25tangent:weighted-entrance`, matrix form.**  If `Cᵗ J R G + Gᵗ Rᵗ J C = 0` for the lower
triangular Toeplitz matrices `G, C` of two coframes with `g 0 ≠ 0`, then `K R + R* K = 0` with
`K = C G⁻¹`, `R* = J Rᵗ J`. -/
theorem weighted_entrance_matrix (g c : ℕ → K) (hg : g 0 ≠ 0) (Δ : Matrix (Fin d) (Fin d) K)
    (h : (toeplitzOn d c)ᵀ * reflectOn d * Δ * toeplitzOn d g +
      (toeplitzOn d g)ᵀ * Δᵀ * reflectOn d * toeplitzOn d c = 0) :
    (toeplitzOn d c * (toeplitzOn d g)⁻¹) * Δ +
      (reflectOn d * Δᵀ * reflectOn d) * (toeplitzOn d c * (toeplitzOn d g)⁻¹) = 0 := by
  set G := toeplitzOn d g with hGdef
  set Cm := toeplitzOn d c with hCdef
  set J : Matrix (Fin d) (Fin d) K := reflectOn d with hJdef
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr (toeplitzOn_det g hg)
  have hJJ : J * J = 1 := reflectOn_mul_self
  have hJt : Jᵀ = J := reflectOn_transpose
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hGu
  have hGG' : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hGu
  set Kk := Cm * G⁻¹ with hK
  have hCK : Cm = Kk * G := by rw [hK, Matrix.mul_assoc, hGG', Matrix.mul_one]
  have hcomm : Cm * G = G * Cm := (toeplitzOn_comm c g)
  have hJl : ∀ M : Matrix (Fin d) (Fin d) K, J * (J * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hGinvC : G⁻¹ * Cm = Cm * G⁻¹ := by
    calc G⁻¹ * Cm = G⁻¹ * (Cm * (G * G⁻¹)) := by rw [hGG, Matrix.mul_one]
      _ = G⁻¹ * (G * (Cm * G⁻¹)) := by
          rw [← Matrix.mul_assoc Cm G G⁻¹, hcomm, Matrix.mul_assoc]
      _ = Cm * G⁻¹ := by rw [← Matrix.mul_assoc, hGG', Matrix.one_mul]
  have hPG : J * Gᵀ * J = G := toeplitzOn_persymmetric g
  have hPC : J * Cmᵀ * J = Cm := toeplitzOn_persymmetric c
  have hPGi : J * (G⁻¹)ᵀ * J = G⁻¹ := persymmetric_inv G hGu hPG
  have hconj : ∀ A B : Matrix (Fin d) (Fin d) K,
      J * (A * B) * J = (J * A * J) * (J * B * J) := fun A B => by
    simp only [Matrix.mul_assoc, hJl]
  have hPK : J * Kkᵀ * J = Kk := by
    rw [hK, Matrix.transpose_mul, hconj, hPGi, hPC, hGinvC]
  have h2 : Gᵀ * (Kkᵀ * J * Δ + Δᵀ * J * Kk) * G = 0 := by
    have : Gᵀ * (Kkᵀ * J * Δ + Δᵀ * J * Kk) * G =
        (Kk * G)ᵀ * J * Δ * G + Gᵀ * Δᵀ * J * (Kk * G) := by
      rw [Matrix.transpose_mul Kk G]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, ← hCK]; exact h
  have hGt : (G⁻¹)ᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGG, Matrix.transpose_one]
  have h3 : Kkᵀ * J * Δ + Δᵀ * J * Kk = 0 := by
    calc Kkᵀ * J * Δ + Δᵀ * J * Kk
        = ((G⁻¹)ᵀ * Gᵀ) * (Kkᵀ * J * Δ + Δᵀ * J * Kk) * (G * G⁻¹) := by
          rw [hGt, hGG, Matrix.one_mul, Matrix.mul_one]
      _ = (G⁻¹)ᵀ * (Gᵀ * (Kkᵀ * J * Δ + Δᵀ * J * Kk) * G) * G⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2]; simp
  have h4 : J * (Kkᵀ * J * Δ + Δᵀ * J * Kk) = 0 := by rw [h3, Matrix.mul_zero]
  have h5 : Kk * Δ + (J * Δᵀ * J) * Kk = J * (Kkᵀ * J * Δ + Δᵀ * J * Kk) := by
    rw [Matrix.mul_add]
    congr 1
    · calc Kk * Δ = (J * Kkᵀ * J) * Δ := by rw [hPK]
        _ = J * (Kkᵀ * J * Δ) := by simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
  rw [h5, h4]

end Entrance

section Match

variable {K : Type*} [Field K] {d : ℕ}

/-- **`a25tangent:weighted-entrance`.**  Two actual links with the same coframes `g, c` and equal
quotients, with embedded negative inverses `P_B = -Minv_B` and `P_C = -Minv_C`, satisfy
`K R + R* K = 0` for `R = P_B - P_C`, `K = C G⁻¹`, `R* = J Rᵗ J`.  The two raw families `hhB`, `hhC`
are arbitrary beyond the shape of their window: the raws `h_{tp+w+1+a}` are the coordinates and every
other raw is a constant. -/
theorem weighted_entrance_of_match {p t w : ℕ} (hp : p = w + 1 + d) (ht : 1 ≤ t)
    (hhB hhC : ℕ → MvPolynomial (Fin d) K)
    (hhXB : ∀ a : Fin d, hhB (t * p + w + 1 + a) = X a)
    (hhCB : ∀ n, (∀ a : Fin d, n ≠ t * p + w + 1 + a) → ∃ k : K, hhB n = C k)
    (hhXC : ∀ a : Fin d, hhC (t * p + w + 1 + a) = X a)
    (hhCC : ∀ n, (∀ a : Fin d, n ≠ t * p + w + 1 + a) → ∃ k : K, hhC n = C k)
    (g c : ℕ → K) (hg : g 0 ≠ 0) (MinvB MinvC : Matrix (Fin d) (Fin d) K)
    (hmatch : linkQuotient p t w hhB g c MinvB = linkQuotient p t w hhC g c MinvC) :
    (toeplitzOn d c * (toeplitzOn d g)⁻¹) * ((-MinvB) - (-MinvC)) +
      (reflectOn d * ((-MinvB) - (-MinvC))ᵀ * reflectOn d) *
        (toeplitzOn d c * (toeplitzOn d g)⁻¹) = 0 := by
  have hJt : (reflectOn d : Matrix (Fin d) (Fin d) K)ᵀ = reflectOn d := reflectOn_transpose
  have hQ : linkQuadraticMatrix d g c MinvB + (linkQuadraticMatrix d g c MinvB)ᵀ =
      linkQuadraticMatrix d g c MinvC + (linkQuadraticMatrix d g c MinvC)ᵀ := by
    ext u v
    have h := congrArg (fun f => pderiv u (pderiv v f)) hmatch
    simp only [link_hessian hp ht hhB hhXB hhCB g c MinvB u v,
      link_hessian hp ht hhC hhXC hhCC g c MinvC u v] at h
    have := MvPolynomial.C_injective (Fin d) K h
    simpa [Matrix.add_apply, Matrix.transpose_apply] using this
  rw [linkQuadraticMatrix_eq, linkQuadraticMatrix_eq] at hQ
  apply weighted_entrance_matrix g c hg
  have hexp : (toeplitzOn d c)ᵀ * reflectOn d * ((-MinvB) - (-MinvC)) * toeplitzOn d g +
      (toeplitzOn d g)ᵀ * ((-MinvB) - (-MinvC))ᵀ * reflectOn d * toeplitzOn d c =
      ((toeplitzOn d c)ᵀ * reflectOn d * (-MinvB) * toeplitzOn d g +
        ((toeplitzOn d c)ᵀ * reflectOn d * (-MinvB) * toeplitzOn d g)ᵀ) -
      ((toeplitzOn d c)ᵀ * reflectOn d * (-MinvC) * toeplitzOn d g +
        ((toeplitzOn d c)ᵀ * reflectOn d * (-MinvC) * toeplitzOn d g)ᵀ) := by
    simp only [Matrix.transpose_mul, hJt, Matrix.transpose_transpose, Matrix.transpose_sub,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hexp, hQ, sub_self]

end Match

end SkewRestorationBash
