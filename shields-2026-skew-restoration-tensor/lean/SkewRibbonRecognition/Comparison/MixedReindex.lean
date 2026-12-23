-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedReindex.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedReindex.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedReindex.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The antidiagonal re-sum of the mixed compression

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: the sum over the
blocks `j'` of the row record `[u^{J - j'}] ℓ_b` against the shifted letters `h_{(N + j') r + …}`
is the coefficient `[u^{J+N}] (ℓ_b ℋ)` of a product.

* `block_sum_eq_antidiagonal`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [CommRing K]

/-- The shifted letters, extended by zero at negative index. -/
def shiftedLetter (g : ℕ → K) (m : ℤ) : K := if 0 ≤ m then g m.toNat else 0

theorem block_sum_eq_antidiagonal (a g : ℕ → K) (M J : ℕ) (N : ℤ) (hJ : J ≤ M) (hN : N ≤ 0) :
    ∑ j' ∈ range (M + 1), (if j' ≤ J then a (J - j') * shiftedLetter g (N + j') else 0) =
      if 0 ≤ (J : ℤ) + N then
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((J : ℤ) + N).toNat, a x.1 * g x.2 else 0 := by
  classical
  by_cases hJN : 0 ≤ (J : ℤ) + N
  · rw [if_pos hJN, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_bij_ne_zero (fun j' _ _ => J - j') ?_ ?_ ?_ ?_
    · intro j' hj' hne
      have hj : j' ≤ J := by by_contra h; exact hne (if_neg h)
      have hpos : 0 ≤ N + (j' : ℤ) := by
        by_contra hh; apply hne; rw [if_pos hj]; simp [shiftedLetter, if_neg hh]
      simp only [Finset.mem_range]; omega
    · intro j1 h1 hne1 j2 h2 hne2 h
      have : j1 ≤ J := by by_contra h'; exact hne1 (if_neg h')
      have : j2 ≤ J := by by_contra h'; exact hne2 (if_neg h')
      omega
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      refine ⟨J - i, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · have hiJ : i ≤ J := by omega
        have : J - i ≤ J := Nat.sub_le _ _
        rw [if_pos this]
        have e1 : J - (J - i) = i := by omega
        have e2 : (N + ((J - i : ℕ) : ℤ)) = (((J : ℤ) + N).toNat - i : ℕ) := by omega
        rw [e1, e2]
        simp only [shiftedLetter]
        rw [if_pos (by omega)]
        simpa using hne
      · omega
    · intro j' hj' hne
      have hj : j' ≤ J := by by_contra h; exact hne (if_neg h)
      have hpos : 0 ≤ N + (j' : ℤ) := by
        by_contra hh; apply hne; rw [if_pos hj]; simp [shiftedLetter, if_neg hh]
      rw [if_pos hj]
      have e1 : J - j' = J - j' := rfl
      have e2 : (((J : ℤ) + N).toNat - (J - j')) = (N + (j' : ℤ)).toNat := by omega
      rw [e2]
      simp only [shiftedLetter]
      rw [if_pos (by omega)]
  · rw [if_neg hJN]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases h : j' ≤ J
    · rw [if_pos h]
      simp only [shiftedLetter]
      rw [if_neg (by omega), mul_zero]
    · rw [if_neg h]

end SkewRibbonRecognition
