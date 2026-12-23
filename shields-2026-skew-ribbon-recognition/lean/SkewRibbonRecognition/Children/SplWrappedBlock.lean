/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.MixedReindex

/-!
# The block sum at a positive shift

`block_sum_eq_antidiagonal` needs `N ≤ 0`, the case where the wave support premise holds.  At a
positive shift `N` (a wrapped wave contact, `M + τ' > ℓ + k₀`) the sum over the retained indices
is the antidiagonal sum minus the initial segment `∑_{n < N} a(J + N - n) g(n)`
(`block_sum_pos`): the explicit extra term of the wrapped identity.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {K : Type*} [CommRing K]

theorem block_sum_pos (a g : ℕ → K) (M J N : ℕ) (hJ : J ≤ M) :
    ∑ j' ∈ range (M + 1), (if j' ≤ J then a (J - j') * shiftedLetter g ((N : ℤ) + j') else 0) =
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (J + N), a x.1 * g x.2) -
        ∑ n ∈ range N, a (J + N - n) * g n := by
  classical
  have h1 : ∑ j' ∈ range (M + 1), (if j' ≤ J then a (J - j') * shiftedLetter g ((N : ℤ) + j')
      else 0) = ∑ j' ∈ range (J + 1), a (J - j') * g (N + j') := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (M + 1)) (fun j' => j' ≤ J)]
    have e1 : (range (M + 1)).filter (fun j' => j' ≤ J) = range (J + 1) := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [e1, Finset.sum_eq_zero (s := (range (M + 1)).filter (fun j' => ¬ j' ≤ J))]
    · rw [add_zero]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have : j' ≤ J := by have := mem_range.mp hj'; omega
      rw [if_pos this]
      simp only [shiftedLetter, if_pos (by omega : (0 : ℤ) ≤ (N : ℤ) + j')]
      congr 2
    · intro j' hj'
      have := (mem_filter.mp hj').2
      rw [if_neg this]
  have hAD : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (J + N), a x.1 * g x.2 =
      ∑ n ∈ range (J + N + 1), a (J + N - n) * g n := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a j * g i) (J + N)]
    try (refine Finset.sum_congr rfl fun n _ => ?_; ring)
  rw [h1, hAD]
  have h2 : ∑ n ∈ range (J + N + 1), a (J + N - n) * g n =
      ∑ n ∈ range N, a (J + N - n) * g n + ∑ j' ∈ range (J + 1), a (J + N - (N + j')) * g (N + j') := by
    rw [show J + N + 1 = N + (J + 1) by omega, Finset.sum_range_add]
  rw [h2]
  have h3 : ∀ j' ∈ range (J + 1), a (J + N - (N + j')) * g (N + j') = a (J - j') * g (N + j') := by
    intro j' _; rw [show J + N - (N + j') = J - j' by omega]
  rw [Finset.sum_congr rfl h3]
  ring

end SkewRibbonRecognition.Comparison
