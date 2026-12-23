/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CommonCut
import SkewRestorationBash.Exit.MultipleSpectatorFormula

/-!
# A square cut is a count condition

For two strictly decreasing position lists (the proper rows and the proper columns of a profile,
in the order of their flags), a position `L` is a square cut exactly when the same number of rows and
columns lie below `L`.  The set of indices whose position is below `L` is a final segment of the
index order, and two final segments of equal size are equal.  In particular a cut at `L₀` followed
by a band `[L₀, L₁)` containing equally many rows and columns is a cut at `L₁`: the square band of the
blind window gives the cut at `S + 1`.
-/

namespace SkewRestorationBash

open SkewGluing

/-- A square cut is equality of the two counts below it. -/
theorem hasSquareCutBefore_iff_card {n : ℕ} (r c : Fin n → ℕ) (hr : StrictAnti r)
    (hc : StrictAnti c) (L : ℕ) :
    HasSquareCutBefore r c L ↔
      (Finset.univ.filter fun i => r i < L).card = (Finset.univ.filter fun i => c i < L).card := by
  classical
  constructor
  · intro h
    congr 1
    ext i
    simp [h i]
  · intro hcard
    set S1 := Finset.univ.filter fun i => r i < L with hS1
    set S2 := Finset.univ.filter fun i => c i < L with hS2
    have up1 : ∀ i j : Fin n, i ≤ j → i ∈ S1 → j ∈ S1 := by
      intro i j hij hi
      simp only [hS1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt (hr.antitone hij) hi
    have up2 : ∀ i j : Fin n, i ≤ j → i ∈ S2 → j ∈ S2 := by
      intro i j hij hi
      simp only [hS2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt (hc.antitone hij) hi
    have heq : S1 = S2 := by
      by_cases hsub : S1 ⊆ S2
      · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      · have hsub2 : S2 ⊆ S1 := by
          intro j hj
          by_contra hjn
          apply hsub
          intro i hi
          rcases le_total i j with hij | hji
          · exact absurd (up1 i j hij hi) hjn
          · exact up2 j i hji hj
        exact (Finset.eq_of_subset_of_card_le hsub2 (le_of_eq hcard)).symm
    intro i
    have h1 : i ∈ S1 ↔ i ∈ S2 := by rw [heq]
    simpa [hS1, hS2] using h1

/-- **A square band extends a square cut.**  A cut at `L₀` and equally many rows and columns in
`[L₀, L₁)` give a cut at `L₁`. -/
theorem square_cut_extend {n : ℕ} (r c : Fin n → ℕ) (hr : StrictAnti r) (hc : StrictAnti c)
    {L₀ L₁ : ℕ} (hL : L₀ ≤ L₁) (h₀ : HasSquareCutBefore r c L₀)
    (hband : (Finset.univ.filter fun i => L₀ ≤ r i ∧ r i < L₁).card =
      (Finset.univ.filter fun i => L₀ ≤ c i ∧ c i < L₁).card) :
    HasSquareCutBefore r c L₁ := by
  classical
  rw [hasSquareCutBefore_iff_card r c hr hc] at h₀ ⊢
  have split (f : Fin n → ℕ) : (Finset.univ.filter fun i => f i < L₁).card =
      (Finset.univ.filter fun i => f i < L₀).card +
        (Finset.univ.filter fun i => L₀ ≤ f i ∧ f i < L₁).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro i hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      omega
  rw [split r, split c, h₀, hband]

end SkewRestorationBash
