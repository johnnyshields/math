/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Threshold.lean (private-count and pole-threshold route for the ribbon private words)
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# The combinatorial core of the threshold lemma

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`, `eq:first-order`).

For a color let `x_0 = 0 ≤ x_1 ≤ ⋯ ≤ x_q` and `x'_0 = 0 ≤ ⋯ ≤ x'_{q'}` be the increasing start
lists in the two readings.  The pole order of the degree-`p` coefficient is
`ord x p = #{1 ≤ i ≤ q : x_i ≤ p}`.
If the pole order of a coefficient of the product is the maximum of the sums of the orders of its
factors (no cancellation of the leading terms), the product has pole order at least `k` at degree
`d` exactly when some split `p + p' = d` has `k ≤ ord x p + ord x' p'`.  `firstOrder_iff` shows that
this happens exactly when `x_i + x'_j ≤ d` for some `i + j = k`, `i ≤ q`, `j ≤ q'`: the first such
degree is `min_{i+j=k} (x_i + x'_j)`.

The non-cancellation of the leading terms (the sign argument over an ordered residue field) and the
pole orders of the entries themselves are not in this file.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

/-- The pole order at degree `p` of a coefficient sequence with start list `x_1 ≤ ⋯ ≤ x_q`. -/
def poleOrd (q : ℕ) (x : ℕ → ℕ) (p : ℕ) : ℕ := ((Icc 1 q).filter fun i => x i ≤ p).card

variable {q q' : ℕ} {x x' : ℕ → ℕ}

theorem poleOrd_le (q : ℕ) (x : ℕ → ℕ) (p : ℕ) : poleOrd q x p ≤ q := by
  unfold poleOrd
  calc _ ≤ (Icc 1 q).card := Finset.card_filter_le _ _
    _ = q := by simp

/-- `ord` counts an initial segment: for a monotone start list, `x_i ≤ p` for `i ≤ ord p`. -/
theorem le_of_le_poleOrd (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) (hx0 : x 0 = 0) {p i : ℕ}
    (hi : i ≤ poleOrd q x p) : x i ≤ p := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hx0]; exact Nat.zero_le _
  · by_contra hc
    have hsub : (Icc 1 q).filter (fun l => x l ≤ p) ⊆ Icc 1 (i - 1) := by
      intro l hl
      simp only [mem_filter, mem_Icc] at hl ⊢
      refine ⟨hl.1.1, ?_⟩
      by_contra hl2
      have : x i ≤ x l := hx i l (by omega) hl.1.2
      omega
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at this
    unfold poleOrd at hi
    omega

theorem le_poleOrd (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) {p i : ℕ} (hiq : i ≤ q)
    (hi : x i ≤ p) : i ≤ poleOrd q x p := by
  have hsub : Icc 1 i ⊆ (Icc 1 q).filter (fun l => x l ≤ p) := by
    intro l hl
    simp only [mem_filter, mem_Icc] at hl ⊢
    exact ⟨⟨hl.1, by omega⟩, (hx l i hl.2 hiq).trans hi⟩
  have := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at this
  unfold poleOrd
  omega

/-- **`eq:first-order`**: the product has pole order at least `k` at degree `d` exactly when
`x_i + x'_j ≤ d` for some `i + j = k`. -/
theorem firstOrder_iff (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i ≤ j → j ≤ q' → x' i ≤ x' j) (hx0' : x' 0 = 0) (k d : ℕ) :
    (∃ p p', p + p' = d ∧ k ≤ poleOrd q x p + poleOrd q' x' p') ↔
      ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ d := by
  constructor
  · rintro ⟨p, p', hpd, hk⟩
    have h1 := poleOrd_le q x p
    have h2 := poleOrd_le q' x' p'
    obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i + j = k ∧ i ≤ poleOrd q x p ∧ j ≤ poleOrd q' x' p' := by
      by_cases hik : k ≤ poleOrd q x p
      · exact ⟨k, 0, by omega, hik, Nat.zero_le _⟩
      · exact ⟨poleOrd q x p, k - poleOrd q x p, by omega, le_rfl, by omega⟩
    exact ⟨i, j, hij, by omega, by omega, by
      have := le_of_le_poleOrd hx hx0 hi
      have := le_of_le_poleOrd hx' hx0' hj
      omega⟩
  · rintro ⟨i, j, hij, hiq, hjq, hd⟩
    refine ⟨x i, d - x i, by omega, ?_⟩
    have h1 := le_poleOrd hx hiq (le_refl (x i))
    have h2 := le_poleOrd hx' hjq (show x' j ≤ d - x i by omega)
    omega

end SkewRestorationClock.Operators
