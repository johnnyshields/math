-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplTerminal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplTerminal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplTerminal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowRecursionOne

/-!
# The terminal gradient

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the gradient of the baseline
`∑_{2 ≤ n ≤ M-1} J_{M-n+1} T_n = 0` (`τ = 0`), respectively
`∑_{3 ≤ n ≤ M} J_{M-n+2} T_n = 0` (`τ = 1`), gives `J_2 ∇T_{M-1} = 0`, respectively
`J_2 ∇T_M = 0`, after the recursion has killed `∇T_n` below.  These are the terminal gradient
theorems over a general base ring.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {R K : Type*} [CommRing R] [CommRing K] [IsDomain K] [Algebra R K]

/-- **The terminal gradient at `τ = 0`.** -/
theorem splTerminalZero (D : Derivation R K K) (M : ℕ) (hM : 3 ≤ M) (J T : ℕ → K)
    (d₀ d₁ : K) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, 1 ≤ a → a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 1 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0)
    (hbase : D (∑ n ∈ Icc 2 (M - 1), J (M - n + 1) * T n) = 0) :
    D (T (M - 1)) = 0 := by
  have hrec := splCutoffRecursion D M J T d₀ d₁ hJ1 hJ2 hDJ heq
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

/-- **The terminal gradient at `τ = 1`.** -/
theorem splTerminalOne (D : Derivation R K K) (M : ℕ) (hM : 3 ≤ M) (J T : ℕ → K)
    (d₀ d₁ : K) (hJ0 : J 0 = 0) (hJ1 : J 1 = 0) (hJ2 : J 2 ≠ 0) (hDJ : ∀ a, D (J a) = 0)
    (heq : ∀ a, a ≤ M - 1 →
      D (∑ m ∈ range (a + 1), J (a + 2 - m) * T m) + J (a + 1) * d₀ + J a * d₁ = 0)
    (hbase : D (∑ n ∈ Icc 3 M, J (M - n + 2) * T n) = 0) :
    D (T M) = 0 := by
  have hrec := splCutoffRecursionOne D M J T d₀ d₁ hJ0 hJ1 hJ2 hDJ heq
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

end SkewRibbonRecognition.Comparison
