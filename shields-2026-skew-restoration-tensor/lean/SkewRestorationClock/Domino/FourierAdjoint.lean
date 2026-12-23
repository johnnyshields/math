/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/FourierAdjoint.lean (neutral strip)
import SkewRestorationClock.Domino.FourierMat
import SkewRestorationClock.Domino.Adjoint
import SkewRestorationClock.Domino.AdjointPhase

/-!
# The adjoint in the Fourier basis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`): "apart from the factor `s^{-w}/p`, the pairing is diagonal with unit weights".

The adjoint `dag σ u X = G⁻¹ Xᵀ G` for the monomial Gram matrix `G_{i, σ i} = u_i`
(`dag_eq_conj`).  With `Λ = Fᵀ G F` (the Gram matrix in the Fourier basis) one has, exactly,
`Λ · transform (dag X) = (transform X)ᵀ · Λ` (`weighted_adjoint`): the transform turns the adjoint
into the transpose, up to the weights `Λ`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix

variable {L : Type*} [Field L] {p : ℕ}

/-- The monomial Gram matrix `G_{i, σ i} = u_i`. -/
def gram (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) : Matrix (Fin p) (Fin p) L :=
  Matrix.of fun i j => if j = σ i then (u i : L) else 0

/-- Its inverse. -/
def gramInv (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) : Matrix (Fin p) (Fin p) L :=
  Matrix.of fun a c => if c = σ.symm a then ((u (σ.symm a))⁻¹ : Lˣ) else 0

theorem gram_mul_gramInv (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) :
    (gram σ u : Matrix (Fin p) (Fin p) L) * gramInv σ u = 1 := by
  ext a b
  simp only [gram, gramInv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ a)]
  · simp only [ite_true, Equiv.symm_apply_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro c _ hc; simp [hc]
  · simp

theorem dag_eq_conj (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) (X : Matrix (Fin p) (Fin p) L) :
    dag σ u X = gramInv σ u * Xᵀ * gram σ u := by
  ext a b
  simp only [dag, Matrix.of_apply, gram, gramInv, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Units.val_inv_eq_inv_val, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (σ.symm b)]
  · simp only [Equiv.apply_symm_apply, ite_true]; ring
  · intro x _ hx
    have : b ≠ σ x := fun e => hx (by rw [e]; simp)
    simp [this]
  · simp

/-- The Gram matrix of the pairing in the Fourier basis, `Λ = Fᵀ G F`. -/
noncomputable def weights (ζ s : L) (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) :
    Matrix (Fin p) (Fin p) L :=
  (fourier p ζ s)ᵀ * gram σ u * fourier p ζ s

/-- **The transform turns the adjoint into the transpose, up to the weights `Λ`.** -/
theorem weighted_adjoint {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) (X : Matrix (Fin p) (Fin p) L) :
    weights ζ s σ u * transform ζ s (dag σ u X) = (transform ζ s X)ᵀ * weights ζ s σ u := by
  have hF := fourier_mul_fourierInv hζ hp hpL hs
  have hG := gram_mul_gramInv σ u (L := L)
  rw [dag_eq_conj]
  unfold weights transform
  calc (fourier p ζ s)ᵀ * gram σ u * fourier p ζ s *
        (fourierInv p ζ s * (gramInv σ u * Xᵀ * gram σ u) * fourier p ζ s)
      = (fourier p ζ s)ᵀ * (gram σ u * (fourier p ζ s * fourierInv p ζ s) * gramInv σ u) * Xᵀ *
          gram σ u * fourier p ζ s := by simp only [Matrix.mul_assoc]
    _ = (fourier p ζ s)ᵀ * Xᵀ * gram σ u * fourier p ζ s := by
        rw [hF, Matrix.mul_one, hG, Matrix.mul_one]
    _ = (fourierInv p ζ s * X * fourier p ζ s)ᵀ *
          ((fourier p ζ s)ᵀ * gram σ u * fourier p ζ s) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [show (fourierInv p ζ s)ᵀ * ((fourier p ζ s)ᵀ * (gram σ u * fourier p ζ s)) =
          gram σ u * fourier p ζ s by
          rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hF, Matrix.transpose_one,
            Matrix.one_mul]]

/-- The Gram matrix of the pairing in the evaluation basis, `Λ = F⁻ᵀ G F⁻¹`. -/
noncomputable def weightsE (ζ s : L) (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) :
    Matrix (Fin p) (Fin p) L :=
  (fourierInv p ζ s)ᵀ * gram σ u * fourierInv p ζ s

/-- **In the evaluation basis the adjoint is the transpose, up to the weights `Λ`.** -/
theorem weighted_adjointE {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) (σ : Equiv.Perm (Fin p)) (u : Fin p → Lˣ) (X : Matrix (Fin p) (Fin p) L) :
    weightsE ζ s σ u * transformE ζ s (dag σ u X) = (transformE ζ s X)ᵀ * weightsE ζ s σ u := by
  have hF := fourierInv_mul_fourier hζ hp hpL hs
  have hF' := fourier_mul_fourierInv hζ hp hpL hs
  have hG := gram_mul_gramInv σ u (L := L)
  rw [dag_eq_conj]
  unfold weightsE transformE
  calc (fourierInv p ζ s)ᵀ * gram σ u * fourierInv p ζ s *
        (fourier p ζ s * (gramInv σ u * Xᵀ * gram σ u) * fourierInv p ζ s)
      = (fourierInv p ζ s)ᵀ * (gram σ u * (fourierInv p ζ s * fourier p ζ s) * gramInv σ u) *
          Xᵀ * gram σ u * fourierInv p ζ s := by simp only [Matrix.mul_assoc]
    _ = (fourierInv p ζ s)ᵀ * Xᵀ * gram σ u * fourierInv p ζ s := by
        rw [hF, Matrix.mul_one, hG, Matrix.mul_one]
    _ = (fourier p ζ s * X * fourierInv p ζ s)ᵀ *
          ((fourierInv p ζ s)ᵀ * gram σ u * fourierInv p ζ s) := by
        have hT : (fourier p ζ s)ᵀ * (fourierInv p ζ s)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]
        have h2 : ∀ M : Matrix (Fin p) (Fin p) L,
            (fourier p ζ s)ᵀ * ((fourierInv p ζ s)ᵀ * M) = M := fun M => by
          rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc, h2]

theorem reflect_add_carry {p w : ℕ} (hw : w < p) (a : Fin p) :
    (a : ℕ) + ((reflect p w hw a : Fin p) : ℕ) = w + p * carry w a := by
  have := a.2
  simp only [reflect_apply, reflectFun, carry]
  split_ifs <;> omega

/-- The term of the diagonal weights. -/
theorem weight_term {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) {w : ℕ} (hw : w < p) (i j a : Fin p) :
    fourierInv p ζ s a i * (s ^ (p * carry w a) : L) * fourierInv p ζ s (reflect p w hw a) j =
      (s ^ w)⁻¹ * (p : L)⁻¹ * (p : L)⁻¹ * (ζ ^ ((j : ℕ) * w))⁻¹ *
        (ζ ^ ((a : ℕ) * j) * (ζ ^ ((a : ℕ) * i))⁻¹) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have hσ := reflect_add_carry hw a
  set σa : ℕ := ((reflect p w hw a : Fin p) : ℕ) with hσa
  have e1 : s ^ (a : ℕ) * s ^ σa = s ^ w * s ^ (p * carry w a) := by
    rw [← pow_add, ← pow_add, hσ]
  have e2 : ζ ^ ((j : ℕ) * σa) * ζ ^ ((j : ℕ) * a) = ζ ^ ((j : ℕ) * w) := by
    rw [← pow_add, ← mul_add, add_comm σa, hσ, mul_add, pow_add]
    have : ζ ^ ((j : ℕ) * (p * carry w a)) = 1 := by
      rw [show (j : ℕ) * (p * carry w a) = p * ((j : ℕ) * carry w a) by ring, pow_mul,
        hζ.pow_eq_one, one_pow]
    rw [this, mul_one]
  simp only [fourierInv, Matrix.of_apply]
  have hs1 : s ^ (a : ℕ) ≠ 0 := pow_ne_zero _ hs
  have hs2 : s ^ σa ≠ 0 := pow_ne_zero _ hs
  have hs3 : s ^ (p * carry w a) ≠ 0 := pow_ne_zero _ hs
  have hs4 : s ^ w ≠ 0 := pow_ne_zero _ hs
  have hz1 : ζ ^ ((i : ℕ) * a) ≠ 0 := pow_ne_zero _ hζ0
  have hz2 : ζ ^ ((j : ℕ) * σa) ≠ 0 := pow_ne_zero _ hζ0
  have hz3 : ζ ^ ((j : ℕ) * a) ≠ 0 := pow_ne_zero _ hζ0
  have hz4 : ζ ^ ((j : ℕ) * w) ≠ 0 := pow_ne_zero _ hζ0
  have hz5 : ζ ^ ((a : ℕ) * i) ≠ 0 := pow_ne_zero _ hζ0
  have hz6 : ζ ^ ((a : ℕ) * j) ≠ 0 := pow_ne_zero _ hζ0
  rw [mul_comm (a : ℕ) j, mul_comm (a : ℕ) i, mul_comm (i : ℕ) a]
  field_simp
  linear_combination (-(ζ ^ ((j : ℕ) * σa) * ζ ^ ((j : ℕ) * a))) * e1 +
    (-(s ^ w * s ^ (p * carry w a))) * e2

/-- **The weights are diagonal.**  For `u_a = s^{p e_a}` (the units `t^{e_a}` of the Gram matrix),
`Λ = F⁻ᵀ G F⁻¹ = diag((s^{-w} / p) ζ^{-iw})`. -/
theorem weightsE_apply {ζ s : L} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hpL : (p : L) ≠ 0)
    (hs : s ≠ 0) {w : ℕ} (hw : w < p) (i j : Fin p) :
    weightsE ζ s (reflect p w hw) (fun a => Units.mk0 (s ^ (p * carry w a)) (pow_ne_zero _ hs))
        i j = if i = j then (s ^ w)⁻¹ * (ζ ^ ((i : ℕ) * w))⁻¹ * (p : L)⁻¹ else 0 := by
  unfold weightsE
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gram, Matrix.of_apply, Units.val_mk0,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun a _ => weight_term hζ hp hpL hs hw i j a]
  rw [← Finset.mul_sum, sum_pow_orth hζ hp i j]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    field_simp
  · simp [h]

end SkewRestorationClock.Domino
