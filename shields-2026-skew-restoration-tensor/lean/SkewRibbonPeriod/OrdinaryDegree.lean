-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/OrdinaryDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/OrdinaryDegree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/OrdinaryDegree.lean (dependency closure of the cell admission)
import SkewJacobiNegative.CompleteAlgebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Ordinary degree of Jacobi-Trudi terms

Supports `lem:core-class` in `shields-2026-skew-ribbon-period.tex` (`sec:charts`).  The ordinary
degree gives every positive generator degree one and the physical `h_0 = 1` degree zero.  Each
generator entry `complete k` is homogeneous of ordinary degree `1` for `k > 0`, of degree `0` for
`k = 0`, and is zero for `k < 0`; hence every permutation term of a Jacobi-Trudi determinant is
homogeneous of degree the number of strictly positive indices it uses, and no nonzero term has
degree below the number of rows minus the number of index-zero entries of the board.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative MvPolynomial

/-- A complete generator is homogeneous of ordinary degree one (positive index) or zero. -/
theorem complete_isHomogeneous (k : ℤ) :
    (complete k).IsHomogeneous (if 0 < k then 1 else 0) := by
  rcases lt_trichotomy k 0 with h | h | h
  · simp [complete_of_neg h, not_lt.mpr h.le, isHomogeneous_zero]
  · subst h; simp [isHomogeneous_one]
  · rw [complete_of_pos h]; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact isHomogeneous_X _ _

/-- A permutation term of a Jacobi-Trudi determinant is homogeneous of degree the number of
positive indices it uses. -/
theorem term_isHomogeneous {ι : Type*} [Fintype ι] (a b : ι → ℤ) (σ : Equiv.Perm ι) :
    (∏ i, complete (a i - b (σ i))).IsHomogeneous
      (∑ i, if 0 < a i - b (σ i) then 1 else 0) :=
  IsHomogeneous.prod _ _ _ fun _ _ => complete_isHomogeneous _

/-- A permutation term vanishes unless every index is nonnegative. -/
theorem term_eq_zero {ι : Type*} [Fintype ι] (a b : ι → ℤ) (σ : Equiv.Perm ι) {i : ι}
    (h : a i - b (σ i) < 0) : ∏ j, complete (a j - b (σ j)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (complete_of_neg h)

/-- The number of index-zero entries of the board. -/
def zeroEntries {ι : Type*} [Fintype ι] (a b : ι → ℤ) : ℕ :=
  (Finset.univ.filter fun p : ι × ι => a p.1 = b p.2).card

open scoped Classical in
/-- A nonzero permutation term has ordinary degree at least the number of rows minus the number
of index-zero entries of the board, provided the beta lists are injective. -/
theorem term_degree_ge {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    (σ : Equiv.Perm ι) :
    Fintype.card ι ≤
        (∑ i, if 0 < a i - b (σ i) then 1 else 0) + zeroEntries a b ∨
      ∏ j, complete (a j - b (σ j)) = 0 := by
  by_cases hneg : ∃ i, a i - b (σ i) < 0
  · obtain ⟨i, hi⟩ := hneg
    exact Or.inr (term_eq_zero a b σ hi)
  · left
    simp only [not_exists, not_lt] at hneg
    have hsplit : ∀ i, ((if 0 < a i - b (σ i) then 1 else 0) +
        if a i = b (σ i) then 1 else 0) = 1 := by
      intro i
      have := hneg i
      by_cases h : a i = b (σ i)
      · have h0 : ¬ 0 < a i - b (σ i) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · have h0 : 0 < a i - b (σ i) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hsum : (∑ i, if 0 < a i - b (σ i) then 1 else 0) +
        (∑ i, if a i = b (σ i) then 1 else 0) = Fintype.card ι := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hsplit i)]
      simp
    have hz : (∑ i : ι, if a i = b (σ i) then 1 else 0) ≤ zeroEntries a b := by
      rw [← Finset.card_filter]
      unfold zeroEntries
      apply Finset.card_le_card_of_injOn (fun i => (i, σ i))
      · intro i hi; simpa using hi
      · intro i _ j _ h; exact (Prod.mk.inj h).1
    omega

end SkewRibbonPeriod
