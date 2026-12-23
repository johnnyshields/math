/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Adjoint.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Form
import SkewRestorationClock.Operators.Truncated

/-!
# The adjoint for the residue form and the references of `eq:UV`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:UV`) and the adjoint star of `eq:form`.

For a symmetric invertible Gram matrix `G` the adjoint of `X` is `G⁻¹ Xᵀ G`
(`adj`): an anti-multiplicative involution.  For the form `(x, y) = ρ(xy)` on `K[z]/z^{w+1}` the
Gram matrix is `gram w W` (entry `[z^{w-i-j}] W`); it is symmetric, and every truncated
multiplication `M_u` is self-adjoint (`gram_mulMat_symm`).  For zero-corner references `A`,
`B = A^*`, with `D = A - B`, `U_u = M_u D + M_{Du}`, `V_u = D M_u - M_{Du}` one gets `D^* = -D`
and `U_u^* = -V_u` (`adj_D`, `adj_U`).

`adj_mulMat` assumes `IsUnit (gram w W).det`, which holds for `W(0) ≠ 0` (`isUnit_det_gram`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

section Abstract

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
  (G : Matrix n n K)

/-- The adjoint with respect to the bilinear form with Gram matrix `G`. -/
noncomputable def adj (X : Matrix n n K) : Matrix n n K := G⁻¹ * X.transpose * G

variable {G}

theorem adj_add (X Y : Matrix n n K) : adj G (X + Y) = adj G X + adj G Y := by
  simp [adj, Matrix.mul_add, Matrix.add_mul]

theorem adj_neg (X : Matrix n n K) : adj G (-X) = -adj G X := by
  simp [adj]

theorem adj_sub (X Y : Matrix n n K) : adj G (X - Y) = adj G X - adj G Y := by
  simp [adj, Matrix.mul_sub, Matrix.sub_mul]

theorem adj_mul (hG : IsUnit G.det) (X Y : Matrix n n K) :
    adj G (X * Y) = adj G Y * adj G X := by
  unfold adj
  have : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG
  calc G⁻¹ * (X * Y).transpose * G = G⁻¹ * Y.transpose * (G * G⁻¹) * X.transpose * G := by
        rw [this, Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = G⁻¹ * Y.transpose * G * (G⁻¹ * X.transpose * G) := by simp only [Matrix.mul_assoc]

/-- The adjoint is an involution for a symmetric invertible Gram matrix. -/
theorem adj_adj (hG : IsUnit G.det) (hs : G.transpose = G) (X : Matrix n n K) :
    adj G (adj G X) = X := by
  unfold adj
  have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hG
  have h2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG
  have h3 : (G⁻¹).transpose = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hs]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, h3, hs, Matrix.transpose_transpose]
  calc G⁻¹ * (G * (X * G⁻¹)) * G = (G⁻¹ * G) * X * (G⁻¹ * G) := by
        simp only [Matrix.mul_assoc]
    _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- `D = A - A^*` is anti-self-adjoint: `D^* = -D`. -/
theorem adj_D (hG : IsUnit G.det) (hs : G.transpose = G) (A : Matrix n n K) :
    adj G (A - adj G A) = -(A - adj G A) := by
  rw [adj_sub, adj_adj hG hs]; abel

/-- `U_u^* = -V_u` for self-adjoint `M_u`, `M_{Du}` and `D^* = -D`. -/
theorem adj_U (hG : IsUnit G.det) (D T T' : Matrix n n K) (hD : adj G D = -D)
    (hT : adj G T = T) (hT' : adj G T' = T') :
    adj G (T * D + T') = -(D * T - T') := by
  rw [adj_add, adj_mul hG, hD, hT, hT', Matrix.neg_mul]
  abel

end Abstract

section Gram

variable {K : Type*} [Field K] {w : ℕ}

/-- The Gram matrix of `(x, y) = ρ(xy)` in the monomial basis: entry `[z^{w-i-j}] W`. -/
noncomputable def gram (w : ℕ) (W : K⟦X⟧) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  Matrix.of fun i j => if (i : ℕ) + j ≤ w then coeff (w - i - j) W else 0

theorem gram_symm (W : K⟦X⟧) : (gram w W).transpose = gram w W := by
  ext i j
  simp only [Matrix.transpose_apply, gram, Matrix.of_apply]
  rw [add_comm (j : ℕ) i, show w - (j : ℕ) - i = w - i - j by omega]

theorem gram_mul_mulMat (W u : K⟦X⟧) (i j : Fin (w + 1)) :
    (gram w W * mulMat w u) i j = if (i : ℕ) + j ≤ w then coeff (w - i - j) (W * u) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : (i : ℕ) + j ≤ w
  · rw [if_pos h, mul_comm W u, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    set g : ℕ → K := fun k =>
      (if i + k ≤ w then coeff (w - i - k) W else 0) * (if j ≤ k then coeff (k - j) u else 0)
      with hg
    have e1 : ∑ k : Fin (w + 1), gram w W i k * mulMat w u k j = ∑ k ∈ Finset.range (w + 1), g k := by
      rw [← Fin.sum_univ_eq_sum_range g (w + 1)]
      exact Finset.sum_congr rfl fun k _ => by simp [gram, mulMat_apply, hg]
    have e2 : ∑ k ∈ Finset.range (w + 1), g k = ∑ k ∈ Finset.Ico (j : ℕ) (w - i + 1), g k := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        simp only [Finset.mem_range]; omega
      · intro k hk hk2
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk2
        simp only [hg]
        rcases hk2 with h2 | h2
        · rw [if_neg (by omega : ¬ (j : ℕ) ≤ k), mul_zero]
        · rw [if_neg (by omega : ¬ i + k ≤ w), zero_mul]
    rw [e1, e2, Finset.sum_Ico_eq_sum_range]
    have e3 : w - i + 1 - (j : ℕ) = (w - i - j) + 1 := by omega
    rw [e3]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at hb
    simp only [hg]
    rw [if_pos (by omega), if_pos (by omega), show w - (i : ℕ) - (j + b) = w - i - j - b by omega,
      show (j : ℕ) + b - j = b by omega]
    ring
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [gram, mulMat_apply, Matrix.of_apply]
    by_cases hk : (j : ℕ) ≤ k
    · rw [if_neg (by omega), zero_mul]
    · rw [if_neg hk, mul_zero]

theorem gram_mul_mulMat_symm (W u : K⟦X⟧) :
    (gram w W * mulMat w u).transpose = gram w W * mulMat w u := by
  ext i j
  rw [Matrix.transpose_apply, gram_mul_mulMat, gram_mul_mulMat, add_comm (j : ℕ) i,
    show w - (j : ℕ) - i = w - i - j by omega]

/-- Every truncated multiplication is self-adjoint for the residue form. -/
theorem adj_mulMat {W : K⟦X⟧} (hG : IsUnit (gram w W).det) (u : K⟦X⟧) :
    adj (gram w W) (mulMat w u) = mulMat w u := by
  have h := gram_mul_mulMat_symm (w := w) W u
  rw [Matrix.transpose_mul, gram_symm] at h
  unfold adj
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.one_mul]

theorem gram_eq_submatrix (W : K⟦X⟧) : gram w W = (mulMat w W).submatrix Fin.rev id := by
  ext i j
  simp only [gram, Matrix.of_apply, Matrix.submatrix_apply, id, mulMat_apply, Fin.val_rev]
  have hi := i.2
  by_cases h : (i : ℕ) + j ≤ w
  · rw [if_pos h, if_pos (by omega), show w + 1 - (↑i + 1) - (j : ℕ) = w - i - j by omega]
  · rw [if_neg h, if_neg (by omega)]

/-- **The Gram matrix of the residue form is invertible when `W(0) ≠ 0`.** -/
theorem isUnit_det_gram {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) : IsUnit (gram w W).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := (mulMat w W⁻¹).submatrix id Fin.rev)
  rw [gram_eq_submatrix]
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have := congrFun (congrFun (mulMat_mul_inv (m := w) hW) (Fin.rev i)) (Fin.rev k)
  rw [Matrix.mul_apply] at this
  rw [this]
  simp [Matrix.one_apply]

end Gram

end SkewRestorationClock.Operators
