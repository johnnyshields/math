-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/PolyphaseInverse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/PolyphaseInverse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/PolyphaseInverse.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The polyphase homomorphism and the Jacobi complementary-minor identity

Formalizes the passage of `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` and
`ph:ordinary-two-copy`, from the response series `D(u) = (∑_n h_{n r + b - c} u^n)` to the square
baseline of `n` copies: a power-series matrix `D` acts on `n` copies as the block lower-triangular
Toeplitz matrix `ψ_n(D)((i, b), (j, c)) = [u^{i - j}] D(b, c)` for `j ≤ i`, and `0` otherwise.

* `polyMat`: the matrix `ψ_n(D)`.
* `polyMat_mul`, `polyMat_one`: `ψ_n` is a ring homomorphism.
* `polyMat_inv`: `ψ_n(D⁻¹) = ψ_n(D)⁻¹` when `D` is invertible.
* `jacobi_complement`: for an invertible matrix `T` and an index set `S`, the principal submatrix
  `T[Sᶜ, Sᶜ]`, when invertible, has inverse the Schur complement of the `S`-block in `T⁻¹`:
  `T[Sᶜ, Sᶜ]⁻¹ = N[Sᶜ, Sᶜ] - N[Sᶜ, S] N[S, S]⁻¹ N[S, Sᶜ]`, `N = T⁻¹`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries

section Polyphase

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The block lower-triangular Toeplitz matrix of a power-series matrix on `n` copies. -/
noncomputable def polyMat (n : ℕ) (D : Matrix (Fin k) (Fin k) (PowerSeries R)) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) R :=
  Matrix.of fun x y => if y.1 ≤ x.1 then coeff (x.1.val - y.1.val) (D x.2 y.2) else 0

theorem toeplitz_sum (n : ℕ) (f g : ℕ → R) (i j : Fin n) :
    ∑ m : Fin n, (if m ≤ i then f (i.val - m.val) else 0) * (if j ≤ m then g (m.val - j.val) else 0) =
      if j ≤ i then ∑ p ∈ Finset.antidiagonal (i.val - j.val), f p.1 * g p.2 else 0 := by
  classical
  have h1 : ∑ m : Fin n, (if m ≤ i then f (i.val - m.val) else 0) *
      (if j ≤ m then g (m.val - j.val) else 0) =
      ∑ m ∈ Finset.range n, (if m ≤ i.val then f (i.val - m) else 0) *
        (if j.val ≤ m then g (m - j.val) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => (if m ≤ i.val then f (i.val - m) else 0) *
        (if j.val ≤ m then g (m - j.val) else 0))]
    rfl
  rw [h1]
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    have hji' : j.val ≤ i.val := hji
    have hsub : Finset.Ico j.val (i.val + 1) ⊆ Finset.range n := fun m hm => by
      have := Finset.mem_Ico.mp hm; have := i.isLt
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_Ico_eq_sum_range]
      have : i.val + 1 - j.val = (i.val - j.val) + 1 := by omega
      have hs : ∑ p ∈ Finset.antidiagonal (i.val - j.val), f p.1 * g p.2 =
          ∑ p ∈ Finset.antidiagonal (i.val - j.val), g p.1 * f p.2 := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        exact Finset.sum_congr rfl (fun p _ => by simp [mul_comm])
      rw [this, hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.mem_range.mp hq
      simp only
      rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
        show i.val - (j.val + q) = i.val - j.val - q by omega]
      ring
    · intro m hm hm'
      have hm1 := Finset.mem_range.mp hm
      have hm2 : ¬ (j.val ≤ m ∧ m < i.val + 1) := fun h => hm' (Finset.mem_Ico.mpr h)
      by_cases h1 : m ≤ i.val
      · have : ¬ j.val ≤ m := fun h2 => hm2 ⟨h2, by omega⟩
        simp [this]
      · simp [h1]
  · rw [if_neg hji]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases h1 : m ≤ i.val
    · by_cases h2 : j.val ≤ m
      · exact absurd (show j ≤ i from Fin.le_def.mpr (le_trans h2 h1)) hji
      · simp [h2]
    · simp [h1]

theorem polyMat_mul (n : ℕ) (D E : Matrix (Fin k) (Fin k) (PowerSeries R)) :
    polyMat n (D * E) = polyMat n D * polyMat n E := by
  classical
  ext ⟨i, b⟩ ⟨j, c⟩
  simp only [polyMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases hji : j ≤ i
  · rw [if_pos hji, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [coeff_mul]
    exact ((toeplitz_sum n (fun p => coeff p (D b e)) (fun p => coeff p (E e c)) i j).trans
      (if_pos hji)).symm
  · rw [if_neg hji]
    exact (Finset.sum_eq_zero fun e _ =>
      (toeplitz_sum n (fun p => coeff p (D b e)) (fun p => coeff p (E e c)) i j).trans
        (if_neg hji)).symm

theorem polyMat_one (n : ℕ) : polyMat n (1 : Matrix (Fin k) (Fin k) (PowerSeries R)) = 1 := by
  classical
  ext ⟨i, b⟩ ⟨j, c⟩
  simp only [polyMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hbc : b = c
  · subst hbc
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hji : j ≤ i
      · have : i.val - j.val ≠ 0 := fun h => hij (Fin.ext (by have := Fin.le_def.mp hji; omega))
        simp [hij, hji, coeff_one, this]
      · simp [hij, hji]
  · simp [hbc]

/-- **The polyphase homomorphism commutes with inverses.** -/
theorem polyMat_inv {K : Type*} [Field K] (n : ℕ) (D : Matrix (Fin k) (Fin k) (PowerSeries K))
    (hD : IsUnit D.det) : polyMat n D⁻¹ = (polyMat n D)⁻¹ := by
  have h1 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD
  have h2 : polyMat n D * polyMat n D⁻¹ = 1 := by rw [← polyMat_mul, h1, polyMat_one]
  exact (Matrix.inv_eq_right_inv h2).symm

/-- The entries of the inverse of the polyphase matrix are the coefficients of `D⁻¹`: for
`j ≤ i`, `(ψ_n(D))⁻¹ ((i, b), (j, c)) = [u^{i - j}] D⁻¹ b c`, and `0` otherwise. -/
theorem polyMat_inv_apply {K : Type*} [Field K] (n : ℕ) (D : Matrix (Fin k) (Fin k) (PowerSeries K))
    (hD : IsUnit D.det) (i j : Fin n) (b c : Fin k) :
    (polyMat n D)⁻¹ (i, b) (j, c) =
      if j ≤ i then coeff (i.val - j.val) (D⁻¹ b c) else 0 := by
  rw [← polyMat_inv n D hD]
  simp [polyMat]

end Polyphase

section Jacobi

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The Schur complement of the `S`-block of the inverse is the inverse of the complementary
block.**  If `T N = 1` with `T = [[A, B], [C, D]]`, `N = [[N₁₁, N₁₂], [N₂₁, N₂₂]]` and `A`
invertible, then `N₂₂` is invertible and `A⁻¹ = N₁₁ - N₁₂ N₂₂⁻¹ N₂₁`. -/
theorem schur_inv_blocks (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (N₁₁ : Matrix m m K) (N₁₂ : Matrix m n K) (N₂₁ : Matrix n m K)
    (N₂₂ : Matrix n n K) (hTN : fromBlocks A B C D * fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ = 1)
    (hNT : fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ * fromBlocks A B C D = 1) (hA : IsUnit A.det) :
    IsUnit N₂₂.det ∧ A⁻¹ = N₁₁ - N₁₂ * N₂₂⁻¹ * N₂₁ := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hTN hNT
  obtain ⟨e11, e12, e21, e22⟩ := hTN
  obtain ⟨f11, f12, f21, f22⟩ := hNT
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hN12 : N₁₂ = -(A⁻¹ * B * N₂₂) := by
    have : A⁻¹ * (A * N₁₂ + B * N₂₂) = 0 := by rw [e12, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hAA', Matrix.one_mul, ← Matrix.mul_assoc] at this
    rw [eq_neg_iff_add_eq_zero]
    simpa [Matrix.mul_assoc] using this
  have hN21 : N₂₁ = -(N₂₂ * C * A⁻¹) := by
    have : (N₂₁ * A + N₂₂ * C) * A⁻¹ = 0 := by rw [f21, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_assoc, hAA, Matrix.mul_one] at this
    rw [eq_neg_iff_add_eq_zero]
    simpa [Matrix.mul_assoc] using this
  have hS : N₂₂ * (D - C * A⁻¹ * B) = 1 := by
    rw [hN21] at f22
    have : N₂₂ * (D - C * A⁻¹ * B) = -(N₂₂ * C * A⁻¹) * B + N₂₂ * D := by
      simp only [Matrix.mul_sub, Matrix.mul_assoc, Matrix.neg_mul]; abel
    rw [this]; exact f22
  have hU : IsUnit N₂₂.det := by
    exact Matrix.isUnit_det_of_right_inverse hS
  refine ⟨hU, ?_⟩
  have hinv : N₂₂⁻¹ = D - C * A⁻¹ * B := Matrix.inv_eq_right_inv hS
  have h22 : N₂₂ * N₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv N₂₂ hU
  have step : N₁₁ - N₁₂ * N₂₂⁻¹ * N₂₁ = N₁₁ + A⁻¹ * B * N₂₁ := by
    rw [hN12, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc (A⁻¹ * B) N₂₂,
      h22, Matrix.mul_one]
  rw [step]
  have : A⁻¹ * (A * N₁₁ + B * N₂₁) = A⁻¹ := by rw [e11, Matrix.mul_one]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hAA', Matrix.one_mul, ← Matrix.mul_assoc] at this
  exact this.symm

/-- **The Schur complement of the `S`-block of the inverse is the inverse of the principal
submatrix on the complement.**  `T N = N T = 1`, `q` the kept index set, `S = ¬q` deleted:
`N[S, S]` is invertible and `T[q, q]⁻¹ = N[q, q] - N[q, S] N[S, S]⁻¹ N[S, q]`.

The matrices are indexed by the subtypes `{i // q i}` and `{i // ¬ q i}`. -/
theorem jacobi_principal {ι : Type*} [Fintype ι] [DecidableEq ι] (T N : Matrix ι ι K)
    (q : ι → Prop) [DecidablePred q] (hTN : T * N = 1) (hNT : N * T = 1)
    (hA : IsUnit (T.submatrix (Subtype.val : {i // q i} → ι) Subtype.val).det) :
    IsUnit (N.submatrix (Subtype.val : {i // ¬ q i} → ι) Subtype.val).det ∧
      (T.submatrix (Subtype.val : {i // q i} → ι) Subtype.val)⁻¹ =
        N.submatrix (Subtype.val : {i // q i} → ι) Subtype.val -
          N.submatrix (Subtype.val : {i // q i} → ι) (Subtype.val : {i // ¬ q i} → ι) *
            (N.submatrix (Subtype.val : {i // ¬ q i} → ι) Subtype.val)⁻¹ *
            N.submatrix (Subtype.val : {i // ¬ q i} → ι) (Subtype.val : {i // q i} → ι) := by
  classical
  set e := Equiv.sumCompl q with he
  have hT' : (T.submatrix e e).toBlocks₁₁ = T.submatrix (Subtype.val : {i // q i} → ι) Subtype.val :=
    rfl
  have h1 : T.submatrix e e * N.submatrix e e = 1 := by
    have := Matrix.submatrix_mul_equiv T N e e e
    rw [hTN, Matrix.submatrix_one_equiv] at this
    exact this
  have h2 : N.submatrix e e * T.submatrix e e = 1 := by
    have := Matrix.submatrix_mul_equiv N T e e e
    rw [hNT, Matrix.submatrix_one_equiv] at this
    exact this
  rw [← fromBlocks_toBlocks (T.submatrix e e), ← fromBlocks_toBlocks (N.submatrix e e)] at h1 h2
  exact schur_inv_blocks _ _ _ _ _ _ _ _ h1 h2 hA

end Jacobi


end SkewRibbonRecognition
