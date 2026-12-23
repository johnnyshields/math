/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Areas.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Words.PropTwoSlots

/-!
# The area chain of the chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(proof of `thm:pitch`, last display):
\[ 2 \le M \le |A| = \sum_{j=0}^{M-1} H_H(jp+w) < \sum_{i=0}^{N-1} H_H(i) = n, \qquad
   2 \le |K| < n. \]

`area_chain` states it for a connected `B` of span `N = M p + w` with at most two varying labeled
residues, for the chart of `prop_two_slots`.  The area of a connected diagram is the sum of its
heights (`card_eq_sum_height`), the heights of the outer are the samples of `eq:samples`, the
sampled positions are a proper subset of `[0, N - 1]` (the last position is never sampled for
`p ≥ 2`), and the inner has the `p + w < N` diagonals retained in `B`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M w : ℕ}

/-- The area of a connected diagram is the sum of the heights `H_D(k)`, `0 ≤ k < span D`. -/
theorem card_eq_sum_heightB {D : Diagram} (hD : IsConnectedSkew D) :
    (D.card : ℤ) = ∑ k ∈ Finset.range (span D), heightB D k := by
  rw [card_eq_sum_height hD]
  exact Finset.sum_congr rfl fun k hk => (heightB_eq_height hD (Finset.mem_range.mp hk)).symm

/-- **The area chain of `thm:pitch`.** -/
theorem area_chain {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ 2 ≤ M ∧
      (M : ℤ) ≤ χ.D.card ∧
      (χ.D.card : ℤ) = ∑ j ∈ Finset.range M, heightB B (j * p + w) ∧
      ∑ j ∈ Finset.range M, heightB B (j * p + w) < ∑ i ∈ Finset.range (span B), heightB B i ∧
      (B.card : ℤ) = ∑ i ∈ Finset.range (span B), heightB B i ∧
      2 ≤ χ.ω.E.card ∧ χ.ω.E.card < B.card := by
  obtain ⟨-, χ, h1, h2, h3, h4, hDM, hEw, hD2, hE2, hc1, hc2, hs, -⟩ :=
    prop_two_slots hB hp hM hw hN hV
  have hDc : IsConnectedSkew χ.D := h1.1
  have hcw := closedWord_wordX_wordY hB
  have hMp : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hArea : (χ.D.card : ℤ) = ∑ j ∈ Finset.range M, heightB B (j * p + w) := by
    rw [card_eq_sum_heightB hDc, hDM]
    exact Finset.sum_congr rfl fun j hj => (hs j (Finset.mem_range.mp hj)).1
  have hpos : ∀ j ∈ Finset.range M, 1 ≤ heightB B (j * p + w) := by
    intro j hj
    have := (hs j (Finset.mem_range.mp hj)).2.2
    have h5 := (hs j (Finset.mem_range.mp hj)).1
    omega
  refine ⟨χ, h1, h2, hM, ?_, hArea, ?_, card_eq_sum_heightB hB, h1.2.2.1, hc2⟩
  · rw [hArea]
    calc (M : ℤ) = ∑ _j ∈ Finset.range M, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum hpos
  · -- the sampled positions are a proper subset of `[0, N)`
    have hinj : Set.InjOn (fun j : ℕ => j * p + w) (Finset.range M : Set ℕ) := by
      intro a _ b _ hab
      have : a * p = b * p := by simpa using hab
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have hsub : (Finset.range M).image (fun j : ℕ => j * p + w) ⊆ Finset.range (span B) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_range.mp hj
      have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj'
      rw [Finset.mem_range]; nlinarith
    have hlast : span B - 1 ∈ Finset.range (span B) \ (Finset.range M).image
        (fun j : ℕ => j * p + w) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hx => ?_⟩
      obtain ⟨j, hj, hj2⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_range.mp hj
      have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj'
      have e : (j + 1) * p = j * p + p := by ring
      omega
    rw [← Finset.sum_image hinj (f := fun i => heightB B i)]
    exact Finset.sum_lt_sum_of_subset hsub (Finset.mem_sdiff.mp hlast).1
      (Finset.mem_sdiff.mp hlast).2 (hcw.height_pos (span B - 1) (by omega)) (by
      intro i hi _
      exact (hcw.height_pos i (Finset.mem_range.mp hi)).le)

end SkewRestorationClock.Words
