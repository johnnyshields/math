/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Flag reconstruction from the upper triangle

Let `H` be lower triangular and let `P` solve `H P = -1` on the rows of an input flag set `R`,
`P H = -1` on the columns of an output flag set `C`, with `P` supported on `C × R`.  Then `R` is the
set of columns of `P` with a nonzero entry on or above the diagonal, `C` is the set of rows with a
nonzero entry on or above the diagonal, and `P` itself is determined by those two sets.  So two
such solutions that agree on and above the diagonal are equal.

The paper (`rs:interior-cap-separation`): "undoing the common own gauges and using the exact
upper/diagonal inverse support returns their complete actual flag lists".  The paper does not
display the passage from equality on and above the diagonal to full equality; this module states it
as `flag_reconstruction`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {d : ℕ}

/-- A solution of the flag equations: supported on `C × R`, with `H P = -1` on the rows of `R` and
`P H = -1` on the columns of `C`. -/
structure FlagSolution (H P : Matrix (Fin d) (Fin d) K) (R C : Set (Fin d)) : Prop where
  support : ∀ i j, P i j ≠ 0 → i ∈ C ∧ j ∈ R
  rows : ∀ r ∈ R, ∀ j, (H * P) r j = -(1 : Matrix (Fin d) (Fin d) K) r j
  cols : ∀ c ∈ C, ∀ i, (P * H) i c = -(1 : Matrix (Fin d) (Fin d) K) i c

/-- Every input flag has a nonzero entry on or above the diagonal in its column. -/
theorem FlagSolution.input_upper {H P : Matrix (Fin d) (Fin d) K} {R C : Set (Fin d)}
    (hP : FlagSolution H P R C) (hlow : ∀ i j : Fin d, i < j → H i j = 0) {r : Fin d} (hr : r ∈ R) :
    ∃ i, i ≤ r ∧ P i r ≠ 0 := by
  by_contra hne
  push Not at hne
  have h := hP.rows r hr r
  rw [Matrix.mul_apply] at h
  rw [Finset.sum_eq_zero] at h
  · simp at h
  · intro k _
    by_cases hk : k ≤ r
    · rw [hne k hk, mul_zero]
    · rw [hlow r k (not_le.mp hk), zero_mul]

/-- Every output flag has a nonzero entry on or above the diagonal in its row. -/
theorem FlagSolution.output_upper {H P : Matrix (Fin d) (Fin d) K} {R C : Set (Fin d)}
    (hP : FlagSolution H P R C) (hlow : ∀ i j : Fin d, i < j → H i j = 0) {c : Fin d} (hc : c ∈ C) :
    ∃ j, c ≤ j ∧ P c j ≠ 0 := by
  by_contra hne
  push Not at hne
  have h := hP.cols c hc c
  rw [Matrix.mul_apply] at h
  rw [Finset.sum_eq_zero] at h
  · simp at h
  · intro k _
    by_cases hk : c ≤ k
    · rw [hne k hk, zero_mul]
    · rw [hlow k c (not_le.mp hk), mul_zero]

/-- **Flag reconstruction.**  Two solutions of the flag equations that agree on and above the
diagonal are equal, and their flag sets coincide. -/
theorem flag_reconstruction {H P₁ P₂ : Matrix (Fin d) (Fin d) K} {R₁ C₁ R₂ C₂ : Set (Fin d)}
    (hlow : ∀ i j : Fin d, i < j → H i j = 0) (h₁ : FlagSolution H P₁ R₁ C₁)
    (h₂ : FlagSolution H P₂ R₂ C₂) (hup : ∀ i j : Fin d, i ≤ j → P₁ i j = P₂ i j) :
    P₁ = P₂ ∧ R₁ = R₂ ∧ C₁ = C₂ := by
  have hR : R₁ = R₂ := by
    ext r
    constructor
    · intro hr
      obtain ⟨i, hi, hne⟩ := h₁.input_upper hlow hr
      rw [hup i r hi] at hne
      exact (h₂.support i r hne).2
    · intro hr
      obtain ⟨i, hi, hne⟩ := h₂.input_upper hlow hr
      rw [← hup i r hi] at hne
      exact (h₁.support i r hne).2
  have hC : C₁ = C₂ := by
    ext c
    constructor
    · intro hc
      obtain ⟨j, hj, hne⟩ := h₁.output_upper hlow hc
      rw [hup c j hj] at hne
      exact (h₂.support c j hne).1
    · intro hc
      obtain ⟨j, hj, hne⟩ := h₂.output_upper hlow hc
      rw [← hup c j hj] at hne
      exact (h₁.support c j hne).1
  subst hR hC
  refine ⟨?_, rfl, rfl⟩
  set Δ := P₁ - P₂ with hΔ
  have hsupp : ∀ i j, i ∉ C₁ → Δ i j = 0 := by
    intro i j hi
    simp only [hΔ, Matrix.sub_apply]
    have a1 : P₁ i j = 0 := by
      by_contra h; exact hi (h₁.support i j h).1
    have a2 : P₂ i j = 0 := by
      by_contra h; exact hi (h₂.support i j h).1
    rw [a1, a2, sub_zero]
  have hHΔ : ∀ k ∈ R₁, ∀ j, (H * Δ) k j = 0 := by
    intro k hk j
    simp only [hΔ, Matrix.mul_sub, Matrix.sub_apply]
    rw [h₁.rows k hk j, h₂.rows k hk j, sub_self]
  have h1 : P₁ * (H * Δ) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ R₁
    · rw [hHΔ k hk j, mul_zero]
    · have : P₁ i k = 0 := by
        by_contra h; exact hk (h₁.support i k h).2
      rw [this, zero_mul]
  have h2 : (P₁ * H) * Δ = -Δ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.neg_apply]
    have : ∀ k, (P₁ * H) i k * Δ k j = -((1 : Matrix (Fin d) (Fin d) K) i k * Δ k j) := by
      intro k
      by_cases hk : k ∈ C₁
      · rw [h₁.cols k hk i, neg_mul]
      · rw [hsupp k j hk, mul_zero, mul_zero, neg_zero]
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_neg_distrib]
    congr 1
    have h3 := congrFun (congrFun (Matrix.one_mul Δ) i) j
    rw [Matrix.mul_apply] at h3
    exact h3
  have h4 : (P₁ * H) * Δ = 0 := by rw [Matrix.mul_assoc, h1]
  rw [h4] at h2
  have : Δ = 0 := by
    have := congrArg Neg.neg h2
    simpa using this.symm
  exact sub_eq_zero.mp this

/-- A flag solution exists and the reconstruction applies: at `d = 2`, `H = [[1, 0], [1, 1]]`, one
input flag `1` and one output flag `0`, the solution is `P = [[0, -1], [0, 0]]`, and its entry above
the diagonal recovers both flags. -/
example : ∃ P : Matrix (Fin 2) (Fin 2) ℚ, FlagSolution !![1, 0; 1, 1] P {1} {0} ∧ P 0 1 = -1 := by
  refine ⟨!![0, -1; 0, 0], ⟨?_, ?_, ?_⟩, by simp⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro r hr j
    obtain rfl : r = 1 := hr
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro c hc i
    obtain rfl : c = 0 := hc
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

end SkewRestorationBash
