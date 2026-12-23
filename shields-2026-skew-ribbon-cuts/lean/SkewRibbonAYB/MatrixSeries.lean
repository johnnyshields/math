/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/MatrixSeries.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import Mathlib
import Shields.LinearAlgebra.Matrix.ToeplitzLower
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal
import SkewRibbonAYB.Riccati

/-!
# Truncated series as coefficient columns

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The proper inverse at the fixed unit" (the conventions: series modulo `z^{N+1}`, the shift `T`,
the multiplication matrices `M_g = ∑ g_j T^j`).

A series modulo `z^{N+1}` is its coefficient column `Fin (N + 1) → K`.  `mulMat v` is the matrix
`M_v` of multiplication by `v` (the lower Toeplitz matrix of `v`, `Shields.toeplitzLower`),
`unitVec t` is `e_t`, `shiftMat t = M_{e_t}` is `T^t`, and `serMul u v = M_u v` is the product
of series.  `mulMat_mul` says `M_{u v} = M_u M_v`, so the matrices `M_v` commute
(`mulMat_comm`) and `M_v e_t = T^t v` (`mulMat_mulVec_unitVec`); if `v₀ = 1` then `M_v` is a unit
with inverse of the same form (`gauge`).  `Jm` is the reversal `J_{ij} = 1_{i + j = N}` and
`dag Z = J Zᵗ J`; every `M_v` is `dag`-fixed (`dag_mulMat`).  The coefficient of `z^{N-t}` of a
product is `(T^t x) · (J y)` (`serMul_rev`).  The scalar derivation `d` acts entrywise on vectors
and matrices, and commutes with `mulMat`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset

/-- Square matrices indexed by the coefficient positions `0, …, N` of a series modulo `z^{N+1}`. -/
abbrev Mat (N : ℕ) (K : Type*) := Matrix (Fin (N + 1)) (Fin (N + 1)) K

section Series

variable {K : Type*} [CommRing K] {N : ℕ}

/-- The extension by zero of a coefficient column to a sequence on `ℕ`. -/
def serExt (v : Fin (N + 1) → K) (m : ℕ) : K := if hm : m < N + 1 then v ⟨m, hm⟩ else 0

@[simp] theorem serExt_fin (v : Fin (N + 1) → K) (i : Fin (N + 1)) : serExt v i = v i := by
  simp [serExt, i.isLt]

theorem serExt_of_lt (v : Fin (N + 1) → K) {m : ℕ} (hm : m < N + 1) :
    serExt v m = v ⟨m, hm⟩ := by simp [serExt, hm]

/-- `M_v`: the matrix of multiplication by the series with coefficient column `v`. -/
def mulMat (v : Fin (N + 1) → K) : Mat N K :=
  Shields.toeplitzLower (serExt v) (N + 1)

theorem mulMat_apply (v : Fin (N + 1) → K) (i j : Fin (N + 1)) :
    mulMat v i j = if (j : ℕ) ≤ i then v ⟨(i : ℕ) - j, by omega⟩ else 0 := by
  unfold mulMat
  rw [Shields.toeplitzLower_apply]
  split_ifs with h
  · rw [serExt_of_lt v (by omega)]
  · rfl

theorem mulMat_apply_of_le (v : Fin (N + 1) → K) {i j : Fin (N + 1)} (h : (j : ℕ) ≤ i) :
    mulMat v i j = v ⟨(i : ℕ) - j, by omega⟩ := by rw [mulMat_apply, ite_eq_left h]

theorem mulMat_apply_of_lt (v : Fin (N + 1) → K) {i j : Fin (N + 1)} (h : (i : ℕ) < j) :
    mulMat v i j = 0 := by rw [mulMat_apply, ite_eq_right (by omega)]

theorem mulMat_apply_self (v : Fin (N + 1) → K) (i : Fin (N + 1)) : mulMat v i i = v 0 := by
  rw [mulMat_apply_of_le v le_rfl]
  congr 1
  ext; simp

/-- The product of series, `u v = M_u v`. -/
def serMul (u v : Fin (N + 1) → K) : Fin (N + 1) → K := mulMat u *ᵥ v

/-- `e_t`. -/
def unitVec (t : Fin (N + 1)) : Fin (N + 1) → K := Pi.single t 1

/-- `T^t = M_{e_t}`, multiplication by `z^t`. -/
def shiftMat (t : Fin (N + 1)) : Mat N K := mulMat (unitVec t)

theorem shiftMat_apply (t i j : Fin (N + 1)) :
    (shiftMat t : Mat N K) i j = if (i : ℕ) = j + t then 1 else 0 := by
  unfold shiftMat
  rw [mulMat_apply]
  by_cases h : (j : ℕ) ≤ i
  · rw [ite_eq_left h]
    unfold unitVec
    by_cases h2 : (i : ℕ) = j + t
    · rw [ite_eq_left h2]
      have : (⟨(i : ℕ) - j, by omega⟩ : Fin (N + 1)) = t := by ext; simp; omega
      rw [this]; simp
    · rw [ite_eq_right h2]
      have : (⟨(i : ℕ) - j, by omega⟩ : Fin (N + 1)) ≠ t := by
        intro h3; apply h2; have := congrArg Fin.val h3; simp at this; omega
      simp [this]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem mulMat_unitVec_zero : mulMat (unitVec 0 : Fin (N + 1) → K) = 1 := by
  ext i j
  rw [mulMat_apply, Matrix.one_apply]
  unfold unitVec
  by_cases h : (j : ℕ) ≤ i
  · rw [ite_eq_left h]
    by_cases h2 : i = j
    · subst h2
      have : (⟨(i : ℕ) - i, by omega⟩ : Fin (N + 1)) = 0 := by ext; simp
      rw [this]; simp
    · have : (⟨(i : ℕ) - j, by omega⟩ : Fin (N + 1)) ≠ 0 := by
        intro h3; apply h2; have := congrArg Fin.val h3; simp at this; ext; omega
      simp [this, h2]
  · have : i ≠ j := fun h' => h (by rw [h'])
    rw [ite_eq_right h, ite_eq_right this]

@[simp] theorem shiftMat_zero : (shiftMat 0 : Mat N K) = 1 := mulMat_unitVec_zero

theorem mulMat_mulVec_unitVec_zero (v : Fin (N + 1) → K) :
    mulMat v *ᵥ unitVec 0 = v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, unitVec]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · rw [mulMat_apply_of_le v (by simp)]
    simp
  · intro j _ hj
    simp [hj]
  · simp

theorem serMul_unitVec_zero_right (v : Fin (N + 1) → K) : serMul v (unitVec 0) = v :=
  mulMat_mulVec_unitVec_zero v

theorem serMul_unitVec_zero_left (v : Fin (N + 1) → K) : serMul (unitVec 0) v = v := by
  unfold serMul; rw [mulMat_unitVec_zero, Matrix.one_mulVec]

theorem mulMat_injective : Function.Injective (mulMat : (Fin (N + 1) → K) → Mat N K) := by
  intro u v h
  have := congrArg (fun A : Mat N K => A *ᵥ unitVec 0) h
  simpa [mulMat_mulVec_unitVec_zero] using this

theorem mulMat_mulVec_eq_conv (u v : Fin (N + 1) → K) (i : Fin (N + 1)) :
    (mulMat u *ᵥ v) i = Shields.convCoeff (serExt u) (serExt v) i := by
  have h := congrFun (congrFun (Shields.toeplitzLower_mul (serExt u) (serExt v) (N + 1)) i) 0
  rw [Matrix.mul_apply] at h
  have h1 : (Shields.toeplitzLower (Shields.convCoeff (serExt u) (serExt v)) (N + 1)) i 0 =
      Shields.convCoeff (serExt u) (serExt v) i := by
    simp [Shields.toeplitzLower_apply]
  rw [h1] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, mulMat]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Shields.toeplitzLower_apply]

/-- `M_u M_v = M_{u v}`: Cauchy convolution is matrix multiplication. -/
theorem mulMat_mul (u v : Fin (N + 1) → K) : mulMat u * mulMat v = mulMat (serMul u v) := by
  have h := Shields.toeplitzLower_mul (serExt u) (serExt v) (N + 1)
  unfold mulMat
  rw [h]
  apply toeplitzLower_congr'
  intro m hm
  rw [serExt_of_lt _ hm]
  exact (mulMat_mulVec_eq_conv u v ⟨m, hm⟩).symm
  where
  toeplitzLower_congr' {a b : ℕ → K} {n : ℕ} (h : ∀ m < n, a m = b m) :
      Shields.toeplitzLower a n = Shields.toeplitzLower b n := by
    ext i j
    simp only [Shields.toeplitzLower_apply]
    split_ifs with hji
    · exact h _ (by omega)
    · rfl

theorem convCoeff_comm (a b : ℕ → K) (n : ℕ) :
    Shields.convCoeff a b n = Shields.convCoeff b a n := by
  unfold Shields.convCoeff
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [mul_comm]
  have : n + 1 - 1 - m = n - m := by omega
  rw [this, show n - (n - m) = m by omega]

theorem serMul_comm (u v : Fin (N + 1) → K) : serMul u v = serMul v u := by
  ext i
  unfold serMul
  rw [mulMat_mulVec_eq_conv, mulMat_mulVec_eq_conv, convCoeff_comm]

theorem mulMat_comm (u v : Fin (N + 1) → K) : mulMat u * mulMat v = mulMat v * mulMat u := by
  rw [mulMat_mul, mulMat_mul, serMul_comm]

theorem serMul_assoc (u v w : Fin (N + 1) → K) :
    serMul (serMul u v) w = serMul u (serMul v w) := by
  apply mulMat_injective
  rw [← mulMat_mul, ← mulMat_mul, ← mulMat_mul, ← mulMat_mul, Matrix.mul_assoc]

theorem mulMat_serMul (u v : Fin (N + 1) → K) : mulMat (serMul u v) = mulMat u * mulMat v :=
  (mulMat_mul u v).symm

theorem mulMat_mulVec (u v : Fin (N + 1) → K) : mulMat u *ᵥ v = serMul u v := rfl

/-- `M_v e_t = T^t v`. -/
theorem mulMat_mulVec_unitVec (v : Fin (N + 1) → K) (t : Fin (N + 1)) :
    mulMat v *ᵥ unitVec t = shiftMat t *ᵥ v := by
  have h : mulMat v * mulMat (unitVec t) = mulMat (unitVec t) * mulMat v := mulMat_comm _ _
  have e : mulMat v *ᵥ unitVec t = (mulMat v * mulMat (unitVec t)) *ᵥ unitVec 0 := by
    rw [← Matrix.mulVec_mulVec, mulMat_mulVec_unitVec_zero]
  rw [e, h, ← Matrix.mulVec_mulVec, mulMat_mulVec_unitVec_zero]
  rfl

theorem shiftMat_mulVec_unitVec_zero (t : Fin (N + 1)) :
    (shiftMat t : Mat N K) *ᵥ unitVec 0 = unitVec t :=
  mulMat_mulVec_unitVec_zero _

/-- `M_v` is additive in `v`. -/
theorem mulMat_add (u v : Fin (N + 1) → K) : mulMat (u + v) = mulMat u + mulMat v := by
  ext i j
  simp only [mulMat_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

theorem mulMat_sub (u v : Fin (N + 1) → K) : mulMat (u - v) = mulMat u - mulMat v := by
  ext i j
  simp only [mulMat_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> simp

theorem mulMat_zero : mulMat (0 : Fin (N + 1) → K) = 0 := by
  ext i j
  simp only [mulMat_apply, Matrix.zero_apply, Pi.zero_apply]
  split_ifs <;> rfl

theorem mulMat_smul (c : K) (u : Fin (N + 1) → K) : mulMat (c • u) = c • mulMat u := by
  ext i j
  simp only [mulMat_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem serMul_add_right (u v w : Fin (N + 1) → K) :
    serMul u (v + w) = serMul u v + serMul u w := Matrix.mulVec_add _ _ _

theorem serMul_add_left (u v w : Fin (N + 1) → K) :
    serMul (u + v) w = serMul u w + serMul v w := by
  unfold serMul; rw [mulMat_add, Matrix.add_mulVec]

/-- The reciprocal of a series with constant term one. -/
def recipVec (u : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => Shields.recipCoeff (serExt u) i

theorem mulMat_recipVec {u : Fin (N + 1) → K} (hu : u 0 = 1) :
    mulMat u * mulMat (recipVec u) = 1 := by
  have h0 : serExt u 0 = 1 := by rw [serExt_of_lt u (by omega)]; exact hu
  have h := Shields.toeplitzLower_mul (serExt u) (Shields.recipCoeff (serExt u)) (N + 1)
  rw [Shields.convCoeff_recipCoeff h0, Shields.toeplitzLower_one] at h
  unfold mulMat
  have : Shields.toeplitzLower (serExt (recipVec u)) (N + 1) =
      Shields.toeplitzLower (Shields.recipCoeff (serExt u)) (N + 1) := by
    ext i j
    simp only [Shields.toeplitzLower_apply]
    split_ifs with hji
    · rw [serExt_of_lt _ (by omega)]; rfl
    · rfl
  rw [this]; exact h

/-- The multiplication matrix of a series with constant term one, as a unit. -/
def gauge (u : Fin (N + 1) → K) (hu : u 0 = 1) : (Mat N K)ˣ :=
  ⟨mulMat u, mulMat (recipVec u), mulMat_recipVec hu,
    by rw [mulMat_comm]; exact mulMat_recipVec hu⟩

@[simp] theorem gauge_val (u : Fin (N + 1) → K) (hu : u 0 = 1) :
    ((gauge u hu : (Mat N K)ˣ) : Mat N K) = mulMat u := rfl

@[simp] theorem gauge_inv_val (u : Fin (N + 1) → K) (hu : u 0 = 1) :
    (((gauge u hu)⁻¹ : (Mat N K)ˣ) : Mat N K) = mulMat (recipVec u) := rfl

theorem gauge_inv_mul_mulMat (u : Fin (N + 1) → K) (hu : u 0 = 1) :
    (mulMat (recipVec u) : Mat N K) * mulMat u = 1 := by
  rw [mulMat_comm]; exact mulMat_recipVec hu

end Series

section AntiTranspose

variable {K : Type*} {N : ℕ}

/-- The anti-transpose `Z^† (i, j) = Z (n-1-j, n-1-i)` of a square matrix on `Fin n`. -/
def adag {n : ℕ} (Z : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => Z j.rev i.rev

@[simp] theorem adag_apply {n : ℕ} (Z : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    adag Z i j = Z j.rev i.rev := rfl

/-- The anti-transpose `Z^† = J Zᵗ J`. -/
def dag (Z : Mat N K) : Mat N K := adag Z

theorem dag_apply (Z : Mat N K) (i j : Fin (N + 1)) : dag Z i j = Z j.rev i.rev := rfl

end AntiTranspose

section Reversal

variable {K : Type*} [CommRing K] {N : ℕ}

/-- `J_{ij} = 1_{i + j = N}`, the reversal of the coefficient positions. -/
def Jm : Mat N K := (1 : Mat N K).submatrix Fin.rev id

theorem Jm_apply (i j : Fin (N + 1)) : (Jm : Mat N K) i j = if i.rev = j then 1 else 0 := by
  simp [Jm, Matrix.one_apply]

theorem Jm_mul_apply (A : Mat N K) (i j : Fin (N + 1)) :
    ((Jm : Mat N K) * A) i j = A i.rev j := by
  simp [Matrix.mul_apply, Jm_apply]

theorem mul_Jm_apply (A : Mat N K) (i j : Fin (N + 1)) :
    (A * (Jm : Mat N K)) i j = A i j.rev := by
  simp only [Matrix.mul_apply, Jm_apply]
  rw [Finset.sum_eq_single j.rev]
  · simp
  · intro b _ hb
    have : ¬ (b.rev = j) := fun h => hb (by rw [← h]; simp)
    simp [this]
  · simp

theorem Jm_mulVec (x : Fin (N + 1) → K) : Jm *ᵥ x = fun i => x i.rev := by
  ext i
  simp [Matrix.mulVec, dotProduct, Jm_apply]

theorem Jm_transpose : (Jm : Mat N K)ᵀ = Jm := by
  ext i j
  simp only [Matrix.transpose_apply, Jm_apply]
  by_cases h : j.rev = i
  · rw [ite_eq_left h, ite_eq_left (by rw [← h]; simp)]
  · rw [ite_eq_right h, ite_eq_right (by intro h'; apply h; rw [← h']; simp)]

theorem Jm_mul_Jm : (Jm : Mat N K) * Jm = 1 := by
  ext i j
  rw [Jm_mul_apply, Jm_apply, Matrix.one_apply]
  simp only [Fin.rev_rev]

theorem Jm_mulVec_unitVec (t : Fin (N + 1)) : (Jm : Mat N K) *ᵥ unitVec t = unitVec t.rev := by
  rw [Jm_mulVec]
  ext i
  simp only [unitVec, Pi.single_apply]
  congr 1
  apply propext
  rw [Fin.rev_eq_iff, eq_comm]

theorem adag_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : adag (A * B) = adag B * adag A := by
  ext i j
  simp only [adag_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

theorem adag_one {n : ℕ} : adag (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  rw [adag_apply, Matrix.one_apply, Matrix.one_apply]
  simp [Fin.rev_inj, eq_comm]

theorem dag_eq (Z : Mat N K) : dag Z = Jm * Zᵀ * Jm := by
  ext i j
  simp [dag, Jm_mul_apply, mul_Jm_apply]

theorem dag_mul (A B : Mat N K) : dag (A * B) = dag B * dag A := adag_mul A B

theorem dag_mulMat (v : Fin (N + 1) → K) : dag (mulMat v) = mulMat v := by
  ext i j
  rw [dag_apply]
  by_cases h : (j : ℕ) ≤ i
  · rw [mulMat_apply_of_le v h, mulMat_apply_of_le v (by simp; omega)]
    congr 1
    ext; simp; omega
  · rw [mulMat_apply_of_lt v (by simp; omega), mulMat_apply_of_lt v (by omega)]

theorem mulMat_transpose (v : Fin (N + 1) → K) : (mulMat v)ᵀ = Jm * mulMat v * Jm := by
  have h := dag_mulMat v
  rw [dag_eq] at h
  calc (mulMat v)ᵀ = Jm * (Jm * (mulMat v)ᵀ * Jm) * Jm := by
        simp only [← Matrix.mul_assoc]
        rw [Jm_mul_Jm, Matrix.one_mul]
        simp only [Matrix.mul_assoc]; rw [Jm_mul_Jm, Matrix.mul_one]
    _ = _ := by rw [h]

end Reversal

section Coefficients

variable {K : Type*} [CommRing K] {N : ℕ}

theorem shiftMat_mulVec_apply (t : Fin (N + 1)) (x : Fin (N + 1) → K) (a : Fin (N + 1)) :
    (shiftMat t *ᵥ x) a = if (t : ℕ) ≤ a then x ⟨(a : ℕ) - t, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shiftMat_apply]
  by_cases h : (t : ℕ) ≤ a
  · rw [ite_eq_left h, Finset.sum_eq_single ⟨(a : ℕ) - t, by omega⟩]
    · simp only [ite_eq_left (show (a : ℕ) = ((⟨(a : ℕ) - t, by omega⟩ : Fin (N + 1)) : ℕ) + t by
        simp; omega), one_mul]
    · intro b _ hb
      have : ¬ ((a : ℕ) = b + t) := by
        intro h2; apply hb; ext; simp; omega
      simp [this]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    have : ¬ ((a : ℕ) = b + t) := by omega
    simp [this]

/-- The coefficient of `z^{N-t}` of a product of series: `(T^t x) · (J y)`. -/
theorem serMul_rev (x y : Fin (N + 1) → K) (t : Fin (N + 1)) :
    serMul x y t.rev = (shiftMat t *ᵥ x) ⬝ᵥ (Jm *ᵥ y) := by
  rw [Jm_mulVec]
  simp only [serMul, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp Fin.revPerm (fun a => (mulMat x) t.rev a * y a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := shiftMat_mulVec_apply t x a
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [h1, Fin.revPerm_apply]
  by_cases h : (t : ℕ) ≤ a
  · rw [ite_eq_left h, mulMat_apply_of_le x (by simp; omega)]
    congr 2
    ext; simp; omega
  · rw [ite_eq_right h, mulMat_apply_of_lt x (by simp; omega)]

/-- The top coefficient of a product: `(x y)_N = x · (J y)`. -/
theorem serMul_last (x y : Fin (N + 1) → K) :
    serMul x y (Fin.last N) = x ⬝ᵥ (Jm *ᵥ y) := by
  have := serMul_rev x y 0
  simpa [shiftMat_zero] using this

theorem mulMat_row_zero (v : Fin (N + 1) → K) (j : Fin (N + 1)) :
    mulMat v 0 j = if j = 0 then v 0 else 0 := by
  rw [mulMat_apply]
  by_cases h : j = 0
  · subst h; simp
  · rw [ite_eq_right (by intro h'; apply h; ext; simpa using h'), ite_eq_right h]

theorem mulMat_mul_row_zero (v : Fin (N + 1) → K) (A : Mat N K) (j : Fin (N + 1)) :
    (mulMat v * A) 0 j = v 0 * A 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [mulMat_row_zero]; simp
  · intro b _ hb
    rw [mulMat_row_zero, ite_eq_right hb, zero_mul]
  · simp

theorem mulMat_mulVec_unitVec_last (v : Fin (N + 1) → K) :
    mulMat v *ᵥ unitVec (Fin.last N) = fun i => if i = Fin.last N then v 0 else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, unitVec]
  rw [Finset.sum_eq_single (Fin.last N)]
  · simp only [Pi.single_eq_same, mul_one]
    by_cases hi : i = Fin.last N
    · subst hi; simp [mulMat_apply_self]
    · rw [ite_eq_right hi, mulMat_apply_of_lt]
      simpa using Fin.val_lt_last hi
  · intro b _ hb; simp [hb]
  · simp

end Coefficients


section Derivative

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K] {N : ℕ}

/-- Apply the scalar derivation entrywise to a vector. -/
def vecDerivative {I : Type*} (d : Derivation R K K) (v : I → K) : I → K := fun i => d (v i)

theorem vecDerivative_mulVec {I J : Type*} [Fintype J] (d : Derivation R K K)
    (A : Matrix I J K) (v : J → K) :
    vecDerivative d (A *ᵥ v) = matrixDerivative d A *ᵥ v + A *ᵥ vecDerivative d v := by
  ext i
  simp only [vecDerivative, Matrix.mulVec, dotProduct, matrixDerivative, Matrix.map_apply,
    Pi.add_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem vecDerivative_dotProduct {I : Type*} [Fintype I] (d : Derivation R K K) (x y : I → K) :
    d (x ⬝ᵥ y) = vecDerivative d x ⬝ᵥ y + x ⬝ᵥ vecDerivative d y := by
  simp only [dotProduct, vecDerivative, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem vecDerivative_add {I : Type*} (d : Derivation R K K) (x y : I → K) :
    vecDerivative d (x + y) = vecDerivative d x + vecDerivative d y := by
  ext i; simp [vecDerivative]

theorem vecDerivative_unitVec (d : Derivation R K K) (t : Fin (N + 1)) :
    vecDerivative d (unitVec t : Fin (N + 1) → K) = 0 := by
  ext i
  simp only [vecDerivative, unitVec, Pi.single_apply, Pi.zero_apply]
  split_ifs <;> simp

theorem matrixDerivative_mulMat (d : Derivation R K K) (v : Fin (N + 1) → K) :
    matrixDerivative d (mulMat v) = mulMat (vecDerivative d v) := by
  ext i j
  simp only [matrixDerivative, Matrix.map_apply, mulMat_apply, vecDerivative]
  split_ifs <;> simp

theorem vecDerivative_serMul (d : Derivation R K K) (u v : Fin (N + 1) → K) :
    vecDerivative d (serMul u v) = serMul (vecDerivative d u) v + serMul u (vecDerivative d v) := by
  unfold serMul
  rw [vecDerivative_mulVec, matrixDerivative_mulMat]

theorem matrixDerivative_Jm (d : Derivation R K K) : matrixDerivative d (Jm : Mat N K) = 0 := by
  unfold Jm
  rw [matrixDerivative_submatrix, matrixDerivative_one]
  rfl

end Derivative

end SkewRibbonAYB
