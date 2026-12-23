-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/GradientConsumers2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/GradientConsumers2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/GradientConsumers2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.GradientConsumers

/-!
# The terminal coefficient of the finite endpoint argument

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`, the
finite endpoint argument after `ph:row-potential`: the cutoff equations kill the gradients of the
preceding neutral values `T₀, …, T_{M-2}` (`τ = 0`) or `T₀, …, T_{M-1}` (`τ = 1`), and the gradient
of the whole baseline `ph:ordinary-baseline` then gives `J₂ ∇T_{M-1+τ} = 0`.

The statements are over an arbitrary derivation `D` of a domain `K`, applied to each outside
derivation in turn, with `J`, `T`, `d₀`, `d₁` the Jacobi family, the neutral values and the two
alias vectors read off one outside coordinate.

* `cutoff_recursion_one`: the `τ = 1` recursion, `c_m = ∇T_m + [m = 1] d₀ + [m = 2] d₁`.
* `terminal_gradient_zero`: `τ = 0`, `∇T_{M-1} = 0`.
* `terminal_gradient_one`: `τ = 1`, `∇T_M = 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

section Terminal

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **The cutoff recursion of `ph:row-potential` at `τ = 1`.**  With `J₀ = J₁ = 0`, `J₂ ≠ 0`,
`∇J = 0` and `S_a = ∑_{m ≤ a} J_{a+2-m} T_m`, the cutoff equations `0 ≤ a ≤ M - 1` give
`∇T_n + [n = 1] d₀ + [n = 2] d₁ = 0` for `0 ≤ n ≤ M - 1`. -/
theorem cutoff_recursion_one (D : Derivation ℤ K K) (M : ℕ) (J T : ℕ → K) (d₀ d₁ : K)
    (hJ0 : J 0 = 0) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 2 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0) :
    ∀ n, n + 1 ≤ M →
      D (T n) + (if n = 1 then d₀ else 0) + (if n = 2 then d₁ else 0) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    set c : ℕ → K := fun m =>
      D (T m) + (if m = 1 then d₀ else 0) + (if m = 2 then d₁ else 0) with hc
    have hcut : ∑ m ∈ range (n + 1), J (n + 2 - m) * c m = 0 := by
      have h := heq n (by omega)
      have hD : D (∑ m ∈ range (n + 1), J (n + 2 - m) * T m) =
          ∑ m ∈ range (n + 1), J (n + 2 - m) * D (T m) := by
        rw [map_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, hDJ, smul_zero, add_zero, smul_eq_mul]
      have hs : ∑ m ∈ range (n + 1), J (n + 2 - m) * c m =
          ∑ m ∈ range (n + 1), J (n + 2 - m) * D (T m) + J (n + 1) * d₀ + J n * d₁ := by
        simp only [hc, mul_add, sum_add_distrib, mul_ite, mul_zero]
        rw [sum_ite_eq' (range (n + 1)) 1, sum_ite_eq' (range (n + 1)) 2]
        simp only [mem_range]
        rcases Nat.lt_or_ge n 2 with h2 | h2
        · rcases Nat.lt_or_ge n 1 with h1 | h1
          · have : n = 0 := by omega
            subst this
            simp [hJ0, hJ1]
          · have : n = 1 := by omega
            subst this
            simp [hJ1]
        · have e1 : n + 2 - 1 = n + 1 := by omega
          have e2 : n + 2 - 2 = n := by omega
          rw [if_pos (by omega), if_pos (by omega), e1, e2]
      rw [hs, ← hD]; exact h
    rw [sum_range_succ, show n + 2 - n = 2 by omega] at hcut
    have hz : ∑ m ∈ range n, J (n + 2 - m) * c m = 0 :=
      sum_eq_zero fun m hm => by
        have hm' := mem_range.mp hm
        rw [show c m = 0 from ih m hm' (by omega), mul_zero]
    rw [hz, zero_add] at hcut
    exact (mul_eq_zero.mp hcut).resolve_left hJ2

/-- **The terminal gradient at `τ = 0`.**  Given the cutoff equations and the gradient of the
baseline `∑_{2 ≤ n ≤ M-1} J_{M-n+1} T_n = 0`, `∇T_{M-1} = 0`, for `M ≥ 3`. -/
theorem terminal_gradient_zero (D : Derivation ℤ K K) (M : ℕ) (hM : 3 ≤ M) (J T : ℕ → K)
    (d₀ d₁ : K) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, 1 ≤ a → a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 1 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0)
    (hbase : D (∑ n ∈ Icc 2 (M - 1), J (M - n + 1) * T n) = 0) :
    D (T (M - 1)) = 0 := by
  have hrec := cutoff_recursion D M J T d₀ d₁ hJ1 hJ2 hDJ heq
  have hD : D (∑ n ∈ Icc 2 (M - 1), J (M - n + 1) * T n) =
      ∑ n ∈ Icc 2 (M - 1), J (M - n + 1) * D (T n) := by
    rw [map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [Derivation.leibniz, hDJ, smul_zero, add_zero, smul_eq_mul]
  rw [hD] at hbase
  have hsplit : Icc 2 (M - 1) = insert (M - 1) (Icc 2 (M - 2)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)] at hbase
  have hz : ∑ n ∈ Icc 2 (M - 2), J (M - n + 1) * D (T n) = 0 :=
    sum_eq_zero fun n hn => by
      have hn' := mem_Icc.mp hn
      have := hrec n (by omega)
      have e1 : ¬ n = 0 := by omega
      have e2 : ¬ n = 1 := by omega
      simp only [e1, e2, ite_false, add_zero] at this
      rw [this, mul_zero]
  rw [hz, add_zero, show M - (M - 1) + 1 = 2 by omega] at hbase
  exact (mul_eq_zero.mp hbase).resolve_left hJ2

/-- **The terminal gradient at `τ = 1`.**  Given the cutoff equations `0 ≤ a ≤ M - 1` and the
gradient of the baseline `∑_{3 ≤ n ≤ M} J_{M-n+2} T_n = 0`, `∇T_M = 0`, for `M ≥ 3`. -/
theorem terminal_gradient_one (D : Derivation ℤ K K) (M : ℕ) (hM : 3 ≤ M) (J T : ℕ → K)
    (d₀ d₁ : K) (hJ0 : J 0 = 0) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 2 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0)
    (hbase : D (∑ n ∈ Icc 3 M, J (M - n + 2) * T n) = 0) :
    D (T M) = 0 := by
  have hrec := cutoff_recursion_one D M J T d₀ d₁ hJ0 hJ1 hJ2 hDJ heq
  have hD : D (∑ n ∈ Icc 3 M, J (M - n + 2) * T n) =
      ∑ n ∈ Icc 3 M, J (M - n + 2) * D (T n) := by
    rw [map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [Derivation.leibniz, hDJ, smul_zero, add_zero, smul_eq_mul]
  rw [hD] at hbase
  have hsplit : Icc 3 M = insert M (Icc 3 (M - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)] at hbase
  have hz : ∑ n ∈ Icc 3 (M - 1), J (M - n + 2) * D (T n) = 0 :=
    sum_eq_zero fun n hn => by
      have hn' := mem_Icc.mp hn
      have := hrec n (by omega)
      have e1 : ¬ n = 1 := by omega
      have e2 : ¬ n = 2 := by omega
      simp only [e1, e2, ite_false, add_zero] at this
      rw [this, mul_zero]
  rw [hz, add_zero, show M - M + 2 = 2 by omega] at hbase
  exact (mul_eq_zero.mp hbase).resolve_left hJ2

end Terminal

end SkewRibbonRecognition
