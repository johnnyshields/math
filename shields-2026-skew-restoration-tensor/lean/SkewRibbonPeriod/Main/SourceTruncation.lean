-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/SourceTruncation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/SourceTruncation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/SourceTruncation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The source coframes through the return bands

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "Both actual return corrections", `eq:base-residuals` and
`eq:source-truncations`).

The whole source system `A_S u = b`, `A_S = JT(I, C)`, is solved in two triangular stages.  A row
below a threshold `t` against a column at or above `t` carries a negative label, so the rows below
`t` see only the columns below `t`.  At `t = a` this is the closed base system of the first
`a`-diagonal window; at `t = m + 1` the base system together with the return system on the rows
and columns in `[a, m]`, whose right-hand side is the base residual
`P_i = h_i - ∑_{j < a} h_{i-j} u⁰_j`.

* `block_restrict`, `block_unique`, `block_two_stage`: the two-stage solve for any matrix with
  this zero pattern; `kernel_trivial_of_det` supplies the uniqueness from a nonvanishing square
  block.
* `srcU_two_stage`: on every column `C j ≤ m`, the source solution `u = A_S⁻¹ b` is the base
  solution `u⁰` below `a` and the return solution `ρ` on `[a, m]`.
* `srcR_coeff_truncation` is the right half of `eq:source-truncations`: through degree `m`,
  `R_S = R⁰ - ∑_{a ≤ C j ≤ m} ρ_j z^{C j}` with `R⁰ = 1 - ∑_{C j < a} u⁰_j z^{C j}`.
* `srcV_two_stage`, `srcL_coeff_truncation`: the left half, by transposition, with the base rows
  `I i > N - a` and the return rows `N - m ≤ I i ≤ N - a`.
* `coeff_mul_truncation`, `rightTail_coeff`, `leftTail_coeff`: both return tails start at `a`, so
  for `m < 2a` their product contributes nothing through degree `m`, and
  `R_S L_S ≡ R⁰ L⁰ - R_t L⁰ - R⁰ L_t`.

**Differs from the paper's route.**  The columns are absolute labels rather than the relative
return indices `a + j`, `j ∈ [0, c]`, and the return systems are stated as equations with a trivial
kernel rather than through `B_R⁻¹`, `B_L⁻¹`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response Matrix Finset

section Block

variable {ι K : Type*} [Fintype ι] [Field K] (M : Matrix ι ι K)

/-- **The closed lower system.**  If the rows `P` vanish off the columns `Q`, a solution of the
whole system solves the `(P, Q)` block. -/
theorem block_restrict {u b : ι → K} (h : M *ᵥ u = b) (P Q : ι → Prop) [DecidablePred Q]
    (hz : ∀ i j, P i → ¬ Q j → M i j = 0) (i : ι) (hi : P i) :
    ∑ j ∈ univ.filter Q, M i j * u j = b i := by
  rw [← h, mulVec, dotProduct, ← sum_filter_add_sum_filter_not univ Q]
  rw [sum_eq_zero (s := univ.filter fun j => ¬ Q j) fun j hj => by
    rw [hz i j hi (mem_filter.mp hj).2, zero_mul], add_zero]

/-- A nonvanishing square block on the rows `P` and the columns `Q` has trivial kernel. -/
theorem kernel_trivial_of_det [DecidableEq ι] (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (e : {i // P i} ≃ {j // Q j})
    (hdet : (Matrix.of fun a b : {i // P i} => M a (e b)).det ≠ 0)
    (y : ι → K) (hy : ∀ i, P i → ∑ j ∈ univ.filter Q, M i j * y j = 0) :
    ∀ j, Q j → y j = 0 := by
  set y' : {i // P i} → K := fun b => y (e b)
  have hmv : (Matrix.of fun a b : {i // P i} => M a (e b)) *ᵥ y' = 0 := by
    funext a
    simp only [mulVec, dotProduct, of_apply, y', Pi.zero_apply]
    rw [Equiv.sum_comp e (fun j : {j // Q j} => M a j * y j), ← hy a a.2,
      sum_subtype (univ.filter Q) (p := Q) (fun x => by simp) (fun j => M a j * y j)]
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  intro j hj
  have := congrFun h0 (e.symm ⟨j, hj⟩)
  simpa [y'] using this

/-- **Uniqueness on the block.** -/
theorem block_unique {u b : ι → K} (h : M *ᵥ u = b) (P Q : ι → Prop) [DecidablePred Q]
    (hz : ∀ i j, P i → ¬ Q j → M i j = 0)
    (hker : ∀ y : ι → K, (∀ i, P i → ∑ j ∈ univ.filter Q, M i j * y j = 0) → ∀ j, Q j → y j = 0)
    (x : ι → K) (hx : ∀ i, P i → ∑ j ∈ univ.filter Q, M i j * x j = b i) :
    ∀ j, Q j → u j = x j := by
  intro j hj
  have := hker (u - x) (fun i hi => by
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, hx i hi, block_restrict M h P Q hz i hi,
      sub_self]) j hj
  rwa [Pi.sub_apply, sub_eq_zero] at this

/-- **The two-stage solve.**  The rows `P₁ ⊆ P₂` vanish off the columns `Q₁ ⊆ Q₂` respectively.
If `u⁰` solves the `(P₁, Q₁)` block and `ρ` solves the remaining rows of `P₂` on the columns
`Q₂ ∖ Q₁` against the residual of `u⁰`, then the whole solution is `u⁰` on `Q₁` and `ρ` on
`Q₂ ∖ Q₁`. -/
theorem block_two_stage {u b : ι → K} (h : M *ᵥ u = b) (P₁ P₂ Q₁ Q₂ : ι → Prop)
    [DecidablePred Q₁] [DecidablePred Q₂] (hQ : ∀ j, Q₁ j → Q₂ j)
    (hz₁ : ∀ i j, P₁ i → ¬ Q₁ j → M i j = 0) (hz₂ : ∀ i j, P₂ i → ¬ Q₂ j → M i j = 0)
    (hker : ∀ y : ι → K, (∀ i, P₂ i → ∑ j ∈ univ.filter Q₂, M i j * y j = 0) →
      ∀ j, Q₂ j → y j = 0)
    (u₀ ρ : ι → K) (h₀ : ∀ i, P₁ i → ∑ j ∈ univ.filter Q₁, M i j * u₀ j = b i)
    (hρ : ∀ i, P₂ i → ¬ P₁ i → ∑ j ∈ univ.filter (fun j => Q₂ j ∧ ¬ Q₁ j), M i j * ρ j =
      b i - ∑ j ∈ univ.filter Q₁, M i j * u₀ j) :
    ∀ j, Q₂ j → u j = if Q₁ j then u₀ j else ρ j := by
  refine block_unique M h P₂ Q₂ hz₂ hker _ fun i hi => ?_
  have hsplit : ∑ j ∈ univ.filter Q₂, M i j * (if Q₁ j then u₀ j else ρ j) =
      ∑ j ∈ univ.filter Q₁, M i j * u₀ j +
        ∑ j ∈ univ.filter (fun j => Q₂ j ∧ ¬ Q₁ j), M i j * ρ j := by
    rw [← sum_filter_add_sum_filter_not (univ.filter Q₂) Q₁, filter_filter, filter_filter]
    have e1 : univ.filter (fun j => Q₂ j ∧ Q₁ j) = univ.filter Q₁ := by
      ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.right, fun h => ⟨hQ j h, h⟩⟩
    rw [e1]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_filter.mp hj).2]
    · exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_filter.mp hj).2.2]
  rw [hsplit]
  by_cases h1 : P₁ i
  · rw [h₀ i h1, sum_eq_zero fun j hj => by rw [hz₁ i j h1 (mem_filter.mp hj).2.2, zero_mul],
      add_zero]
  · rw [hρ i hi h1]; ring

end Block

section Source

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

theorem srcMat_apply (i j : Fin n) : srcMat I C i j = iota (hh (I i - C j)) := by
  simp [srcMat, jtMatrix]

/-- A row below `t` against a column at or above `t` carries a negative label. -/
theorem srcMat_lower_zero (t : ℤ) (i j : Fin n) (hi : I i < t) (hj : ¬ C j < t) :
    srcMat I C i j = 0 := by
  rw [srcMat_apply, hh_of_neg (by omega), map_zero]

theorem srcMat_mulVec_srcU (hκ : (jtMatrix I C).det ≠ 0) :
    srcMat I C *ᵥ srcU I C = srcB I := by
  rw [srcU, mulVec_mulVec, mul_nonsing_inv _ (srcMat_unit I C hκ), one_mulVec]

/-- **`eq:source-truncations`, the solution.**  With thresholds `a ≤ m + 1`, the base solution `u⁰`
of the rows and columns below `a`, and the return solution `ρ` of the rows and columns in `[a, m]`
against the base residual `P_i = h_i - ∑_{C j < a} h_{I i - C j} u⁰_j`, the source solution is `u⁰`
below `a` and `ρ` on `[a, m]`. -/
theorem srcU_two_stage (hκ : (jtMatrix I C).det ≠ 0) (a m : ℤ) (ham : a ≤ m + 1)
    (hker : ∀ y : Fin n → LamK, (∀ i, I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m), srcMat I C i j * y j = 0) →
      ∀ j, C j ≤ m → y j = 0)
    (u₀ ρ : Fin n → LamK)
    (h₀ : ∀ i, I i < a → ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * u₀ j = srcB I i)
    (hρ : ∀ i, a ≤ I i → I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), srcMat I C i j * ρ j =
        srcB I i - ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * u₀ j) :
    ∀ j, C j ≤ m → srcU I C j = if C j < a then u₀ j else ρ j :=
  block_two_stage (srcMat I C) (srcMat_mulVec_srcU I C hκ) (fun i => I i < a) (fun i => I i ≤ m)
    (fun j => C j < a) (fun j => C j ≤ m) (fun j h => by omega)
    (fun i j hi hj => srcMat_lower_zero I C a i j hi hj)
    (fun i j hi hj => srcMat_lower_zero I C (m + 1) i j (by omega) (by omega))
    hker u₀ ρ h₀ (fun i h2 h1 => hρ i (not_lt.mp h1) h2)

/-- **`eq:source-truncations`, right coframe.**  Through degree `m`,
`R_S = R⁰ - ∑_{a ≤ C j ≤ m} ρ_j z^{C j}` with the base coframe
`R⁰ = 1 - ∑_{C j < a} u⁰_j z^{C j}`. -/
theorem srcR_coeff_truncation (hκ : (jtMatrix I C).det ≠ 0)
    (a m : ℤ) (ham : a ≤ m + 1)
    (hker : ∀ y : Fin n → LamK, (∀ i, I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m), srcMat I C i j * y j = 0) →
      ∀ j, C j ≤ m → y j = 0)
    (u₀ ρ : Fin n → LamK)
    (h₀ : ∀ i, I i < a → ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * u₀ j = srcB I i)
    (hρ : ∀ i, a ≤ I i → I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), srcMat I C i j * ρ j =
        srcB I i - ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * u₀ j)
    (k : ℕ) (hk : (k : ℤ) ≤ m) :
    (srcR I C).coeff k =
      (1 - ∑ j ∈ univ.filter (fun j => C j < a),
          Polynomial.C (u₀ j) * Polynomial.X ^ (C j).toNat -
        ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
          Polynomial.C (ρ j) * Polynomial.X ^ (C j).toNat).coeff k := by
  have hU := srcU_two_stage I C hκ a m ham hker u₀ ρ h₀ hρ
  simp only [srcR, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [sub_sub]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (fun j => C j ≤ m)]
  rw [sum_eq_zero (s := univ.filter fun j => ¬ C j ≤ m) fun j hj => by
    have := (mem_filter.mp hj).2
    rw [ite_eq_right (by omega)], add_zero,
    ← sum_filter_add_sum_filter_not (univ.filter fun j => C j ≤ m) (fun j => C j < a),
    filter_filter, filter_filter]
  have e1 : univ.filter (fun j => C j ≤ m ∧ C j < a) = univ.filter (fun j => C j < a) := by
    ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [e1]
  congr 1
  · exact sum_congr rfl fun j hj => by
      have := (mem_filter.mp hj).2
      rw [hU j (by omega), ite_eq_left this]
  · exact sum_congr rfl fun j hj => by
      have := (mem_filter.mp hj).2
      rw [hU j this.1, ite_eq_right this.2]

/-- The transposed source system: `v A_S = w`. -/
theorem srcMat_transpose_mulVec_srcV (hκ : (jtMatrix I C).det ≠ 0) :
    (srcMat I C)ᵀ *ᵥ srcV I C N = srcW C N := by
  rw [mulVec_transpose, srcV, vecMul_vecMul, nonsing_inv_mul _ (srcMat_unit I C hκ), vecMul_one]

/-- **`eq:source-truncations`, the left solution.**  The left coframe `L_S` carries `v_i` at the
degree `N - I i`.  With the base solution `v⁰` on the rows and columns above `N - a` and the return
solution `ζ` on the rows and columns in `[N - m, N - a]` against the base residual, the source
solution is `v⁰` above `N - a` and `ζ` on `[N - m, N - a]`. -/
theorem srcV_two_stage (hκ : (jtMatrix I C).det ≠ 0) (a m : ℤ) (ham : a ≤ m + 1)
    (hker : ∀ y : Fin n → LamK, (∀ j, N - m ≤ C j →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i), srcMat I C i j * y i = 0) →
      ∀ i, N - m ≤ I i → y i = 0)
    (v₀ ζ : Fin n → LamK)
    (h₀ : ∀ j, N - a < C j →
      ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i = srcW C N j)
    (hζ : ∀ j, N - m ≤ C j → C j ≤ N - a →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i), srcMat I C i j * ζ i =
        srcW C N j - ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i) :
    ∀ i, N - m ≤ I i → srcV I C N i = if N - a < I i then v₀ i else ζ i :=
  block_two_stage (srcMat I C)ᵀ (srcMat_transpose_mulVec_srcV I C N hκ)
    (fun j => N - a < C j) (fun j => N - m ≤ C j) (fun i => N - a < I i) (fun i => N - m ≤ I i)
    (fun i h => by omega)
    (fun j i hj hi => by
      rw [transpose_apply, srcMat_apply, hh_of_neg (by omega), map_zero])
    (fun j i hj hi => by
      rw [transpose_apply, srcMat_apply, hh_of_neg (by omega), map_zero])
    (fun y hy => hker y fun j hj => by simpa only [transpose_apply] using hy j hj) v₀ ζ
    (fun j hj => by simpa only [transpose_apply] using h₀ j hj)
    (fun j h2 h1 => by simpa only [transpose_apply] using hζ j h2 (not_lt.mp h1))

/-- **`eq:source-truncations`, left coframe.**  Through degree `m`,
`L_S = L⁰ - ∑_{N - m ≤ I i ≤ N - a} ζ_i z^{N - I i}` with the base coframe
`L⁰ = 1 - ∑_{I i > N - a} v⁰_i z^{N - I i}`. -/
theorem srcL_coeff_truncation (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N)
    (a m : ℤ) (ham : a ≤ m + 1)
    (hker : ∀ y : Fin n → LamK, (∀ j, N - m ≤ C j →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i), srcMat I C i j * y i = 0) →
      ∀ i, N - m ≤ I i → y i = 0)
    (v₀ ζ : Fin n → LamK)
    (h₀ : ∀ j, N - a < C j →
      ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i = srcW C N j)
    (hζ : ∀ j, N - m ≤ C j → C j ≤ N - a →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i), srcMat I C i j * ζ i =
        srcW C N j - ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i)
    (k : ℕ) (hk : (k : ℤ) ≤ m) :
    (srcL I C N).coeff k =
      (1 - ∑ i ∈ univ.filter (fun i => N - a < I i),
          Polynomial.C (v₀ i) * Polynomial.X ^ (N - I i).toNat -
        ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
          Polynomial.C (ζ i) * Polynomial.X ^ (N - I i).toNat).coeff k := by
  have hV := srcV_two_stage I C N hκ a m ham hker v₀ ζ h₀ hζ
  simp only [srcL, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [sub_sub]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (fun i => N - m ≤ I i)]
  rw [sum_eq_zero (s := univ.filter fun i => ¬ N - m ≤ I i) fun i hi => by
    have := (mem_filter.mp hi).2
    have := hI i
    rw [ite_eq_right (by omega)], add_zero,
    ← sum_filter_add_sum_filter_not (univ.filter fun i => N - m ≤ I i) (fun i => N - a < I i),
    filter_filter, filter_filter]
  have e1 : univ.filter (fun i => N - m ≤ I i ∧ N - a < I i) =
      univ.filter (fun i => N - a < I i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [e1]
  congr 1
  · exact sum_congr rfl fun i hi => by
      have := (mem_filter.mp hi).2
      rw [hV i (by omega), ite_eq_left this]
  · exact sum_congr rfl fun i hi => by
      have := (mem_filter.mp hi).2
      rw [hV i this.1, ite_eq_right this.2]

end Source

section Product

variable {K : Type*} [CommRing K]

/-- Coefficients through degree `m` of a product depend only on the factors through degree `m`. -/
theorem coeff_mul_congr_le {P P' Q Q' : Polynomial K} {m : ℕ}
    (hP : ∀ k ≤ m, P.coeff k = P'.coeff k) (hQ : ∀ k ≤ m, Q.coeff k = Q'.coeff k) :
    ∀ k ≤ m, (P * Q).coeff k = (P' * Q').coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have := Finset.mem_antidiagonal.mp hx
  rw [hP x.1 (by omega), hQ x.2 (by omega)]

/-- Two tails starting at degree `a` have a product starting at degree `2a`. -/
theorem coeff_mul_tails {P Q : Polynomial K} {a : ℕ} (hP : ∀ e < a, P.coeff e = 0)
    (hQ : ∀ e < a, Q.coeff e = 0) : ∀ k < 2 * a, (P * Q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  have := Finset.mem_antidiagonal.mp hx
  rcases Nat.lt_or_ge x.1 a with h | h
  · rw [hP _ h, zero_mul]
  · rw [hQ _ (by omega), mul_zero]

/-- **The product of the corrections.**  If `R ≡ R⁰ - R_t` and `L ≡ L⁰ - L_t` through degree `m`,
with both tails starting at `a` and `m < 2a`, then `R L ≡ R⁰ L⁰ - R_t L⁰ - R⁰ L_t` through
degree `m`. -/
theorem coeff_mul_truncation {R L R₀ Rt L₀ Lt : Polynomial K} {a m : ℕ} (hm : m < 2 * a)
    (hR : ∀ k ≤ m, R.coeff k = (R₀ - Rt).coeff k) (hL : ∀ k ≤ m, L.coeff k = (L₀ - Lt).coeff k)
    (hRt : ∀ e < a, Rt.coeff e = 0) (hLt : ∀ e < a, Lt.coeff e = 0) :
    ∀ k ≤ m, (R * L).coeff k = (R₀ * L₀ - Rt * L₀ - R₀ * Lt).coeff k := by
  intro k hk
  rw [coeff_mul_congr_le hR hL k hk,
    show (R₀ - Rt) * (L₀ - Lt) = (R₀ * L₀ - Rt * L₀ - R₀ * Lt) + Rt * Lt by ring,
    Polynomial.coeff_add, coeff_mul_tails hRt hLt k (by omega), add_zero]

end Product

section SourceProduct

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The return tail of the right coframe starts at degree `a`. -/
theorem rightTail_coeff (ρ : Fin n → LamK) (a m : ℤ) (e : ℕ) (he : (e : ℤ) < a) :
    (∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
      Polynomial.C (ρ j) * Polynomial.X ^ (C j).toNat).coeff e = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have := (mem_filter.mp hj).2.2
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- The return tail of the left coframe starts at degree `a`. -/
theorem leftTail_coeff (ζ : Fin n → LamK) (a m : ℤ) (e : ℕ) (he : (e : ℤ) < a) :
    (∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
      Polynomial.C (ζ i) * Polynomial.X ^ (N - I i).toNat).coeff e = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  have := (mem_filter.mp hi).2.2
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- **`eq:source-truncations`, the product.**  Through degree `m < 2a`,
`R_S L_S ≡ R⁰ L⁰ - R_t L⁰ - R⁰ L_t`, with the return tails
`R_t = ∑_{a ≤ C j ≤ m} ρ_j z^{C j}` and `L_t = ∑_{N - m ≤ I i ≤ N - a} ζ_i z^{N - I i}`. -/
theorem srcRL_coeff_truncation (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N)
    (a m : ℤ) (ha : 0 ≤ a) (ham : a ≤ m + 1) (hm2 : m < 2 * a)
    (hkerR : ∀ y : Fin n → LamK, (∀ i, I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m), srcMat I C i j * y j = 0) →
      ∀ j, C j ≤ m → y j = 0)
    (u₀ ρ : Fin n → LamK)
    (hu₀ : ∀ i, I i < a → ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * u₀ j = srcB I i)
    (hρ : ∀ i, a ≤ I i → I i ≤ m →
      ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), srcMat I C i j * ρ j =
        srcB I i - ∑ j ∈ univ.filter (fun j => C j < a), srcMat I C i j * u₀ j)
    (hkerL : ∀ y : Fin n → LamK, (∀ j, N - m ≤ C j →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i), srcMat I C i j * y i = 0) →
      ∀ i, N - m ≤ I i → y i = 0)
    (v₀ ζ : Fin n → LamK)
    (hv₀ : ∀ j, N - a < C j →
      ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i = srcW C N j)
    (hζ : ∀ j, N - m ≤ C j → C j ≤ N - a →
      ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i), srcMat I C i j * ζ i =
        srcW C N j - ∑ i ∈ univ.filter (fun i => N - a < I i), srcMat I C i j * v₀ i)
    (k : ℕ) (hk : (k : ℤ) ≤ m) :
    (srcR I C * srcL I C N).coeff k =
      (let R₀ := 1 - ∑ j ∈ univ.filter (fun j => C j < a),
          Polynomial.C (u₀ j) * Polynomial.X ^ (C j).toNat
       let Rt := ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
          Polynomial.C (ρ j) * Polynomial.X ^ (C j).toNat
       let L₀ := 1 - ∑ i ∈ univ.filter (fun i => N - a < I i),
          Polynomial.C (v₀ i) * Polynomial.X ^ (N - I i).toNat
       let Lt := ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
          Polynomial.C (ζ i) * Polynomial.X ^ (N - I i).toNat
       R₀ * L₀ - Rt * L₀ - R₀ * Lt).coeff k := by
  have hm0 : 0 ≤ m := le_trans (by exact_mod_cast Nat.zero_le k) hk
  refine coeff_mul_truncation (a := a.toNat) (m := m.toNat) (by omega)
    (fun k hk => srcR_coeff_truncation I C hκ a m ham hkerR u₀ ρ hu₀ hρ k (by omega))
    (fun k hk => srcL_coeff_truncation I C N hκ hI a m ham hkerL v₀ ζ hv₀ hζ k (by omega))
    (fun e he => rightTail_coeff C ρ a m e (by omega))
    (fun e he => leftTail_coeff I N ζ a m e (by omega)) k (by omega)

end SourceProduct

end SkewRibbonPeriod
