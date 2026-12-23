/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/HeadHeights.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsGridBase
import SkewRestorationClock.Strip.WordsPorts
import SkewRibbonPeriod.Reduction.HeightChain

/-!
# The head phases of a block next to an outer height at least `2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): the closed-word height of a composite `ω ∘ A` at the head phases
`j p + r`, `r < w`, of a block `j` is at least `2` when `h_{j-1} ≥ 2` or `h_j ≥ 2`, where
`h_j = heightB A j`.

By the word identity of the heads (`compose_head_eq`) the head of the block `j` depends on the outer
bits `(x_j, y_j)` only, so the heights at its phases are those of any block with the same bits.

* `heightB_rotate_eq`: the heights of the half-turn are the reflected heights;
* `heightB_compose_head_compare`: two blocks with equal bits have the same head increments;
* `two_le_heightB_head_neutral`: bits `(0, 0)` or `(1, 1)` and `h_{j-1} ≥ 2` give height at least
  `2` (comparison with a block of a row or of a column of two cells);
* `two_le_heightB_head_fall`: bits `(1, 0)` give height at least `2` for `r < w` (the half-turn of
  the block is a block entered by a rise, `two_le_heightB_head_rise`);
* `two_le_heightB_head_of_max`: the four cases.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon SkewRestorationClock.Strip

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **The heights of the half-turn are the reflected heights.** -/
theorem heightB_rotate_eq {B : Diagram} (hB : IsConnectedSkew B) {k : ℕ} (hk : k < span B) :
    heightB (rotate B) k = heightB B (span B - 1 - k) := by
  have hC := isConnectedSkew_rotate hB
  rw [heightB_eq_height hC (by rw [span_rotate]; exact hk), heightB_eq_height hB (by omega),
    SkewRibbonPeriod.height_rotate_at hB (k := (k : ℤ))]
  congr 2
  omega

/-- **The height at the head phase `r` of the block `j` from its head lists.** -/
theorem heightB_compose_head_lists (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < span A) {r : ℕ}
    (hr : r ≤ ω.width) :
    heightB (ω.compose A) (j * p + r) = heightB A (j - 1) +
      ∑ i ∈ Finset.range (r + 1),
        ((if i ∈ (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j).2
            then (1 : ℤ) else 0) -
          (if i ∈ (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j).1
            then (1 : ℤ) else 0)) := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hjp : 1 ≤ j * p := Nat.mul_pos hj1 (by omega)
  have hpm : j * p - 1 = (j - 1 + 1) * p - 1 := by rw [Nat.sub_add_cancel hj1]
  have hbase : heightB (ω.compose A) (j * p - 1) = heightB A (j - 1) := by
    rw [hpm]; exact heightB_compose_private hω hp hf hA (by omega)
  have hsum := heightB_block_sum (ω.compose A) hjp r
  rw [hbase] at hsum
  rw [hsum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
  have hle : j * p + i ≤ span (ω.compose A) := by
    have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    omega
  obtain ⟨bx, by'⟩ := compose_word_binary hω hA (k := j * p + i) hle
  simp only [headLists, Finset.mem_filter, Finset.mem_range]
  have hiw : i < ω.width + 1 := by omega
  by_cases hx : wordX (ω.compose A) (j * p + i) = 1 <;>
    by_cases hy : wordY (ω.compose A) (j * p + i) = 1 <;> simp [hx, hy, hiw] <;> omega

/-- **Two blocks with equal outer bits have the same head increments.** -/
theorem heightB_compose_head_compare (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    {j j' : ℕ} (hj1 : 1 ≤ j) (hj : j < span A) (hj1' : 1 ≤ j') (hj' : j' < span A')
    (hX : wordX A j = wordX A' j') (hY : wordY A j = wordY A' j') {r : ℕ} (hr : r ≤ ω.width) :
    heightB (ω.compose A) (j * p + r) + heightB A' (j' - 1) =
      heightB (ω.compose A') (j' * p + r) + heightB A (j - 1) := by
  have e1 := heightB_compose_head_lists hω hp hf hA hj1 hj hr
  have e2 := heightB_compose_head_lists hω hp hf hA' hj1' hj' hr
  have hl : headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j =
      headLists (wordX (ω.compose A')) (wordY (ω.compose A')) p ω.width j' := by
    rw [compose_head_eq hω hp hf hph hA hj.le, compose_head_eq hω hp hf hph hA' hj'.le,
      headLists_zero_compose_eq hω hp hf hph hA hA', hX, hY]
  rw [hl] at e1
  omega

/-- **The head phases of a neutral block** (outer bits `(0, 0)` or `(1, 1)`) next to the height
`h_{j-1} ≥ 2` have height at least `2`. -/
theorem two_le_heightB_head_neutral (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) (hxy : wordX A j = wordY A j) (h2 : 2 ≤ heightB A (j - 1)) {r : ℕ}
    (hr : r ≤ ω.width) : 2 ≤ heightB (ω.compose A) (j * p + r) := by
  have hw := width_lt_of_legal hω hp
  have hbin := (closedWord_wordX_wordY hA).binary_le hj.le
  -- the comparison block: a row of two cells for `(0, 0)`, a column of two cells for `(1, 1)`
  have key : ∀ {A' : Diagram}, IsConnectedSkew A' → span A' = 2 → heightB A' 0 = 1 →
      wordX A' 1 = wordX A j → wordY A' 1 = wordY A j →
      2 ≤ heightB (ω.compose A) (j * p + r) := by
    intro A' hA' hs' h0 hX hY
    have hc := heightB_compose_head_compare hω hp hf hph hA hA' hj1 hj (j' := 1) le_rfl
      (by omega) hX.symm hY.symm hr
    have hC' := hω.isConnectedSkew_compose hA'
    have hsp' := span_compose_nat hω hp hA'
    have hpos : 1 ≤ heightB (ω.compose A') (p + r) :=
      (closedWord_wordX_wordY hC').height_pos (p + r) (by rw [hsp', hs']; omega)
    rw [show 1 - 1 = 0 by rfl, h0, one_mul] at hc
    omega
  have fr : wordX (skewOf [2] []) 1 = 0 ∧ wordY (skewOf [2] []) 1 = 0 := by decide +kernel
  have fc : wordX (skewOf [1, 1] []) 1 = 1 ∧ wordY (skewOf [1, 1] []) 1 = 1 := by decide +kernel
  have hRc : IsConnectedSkew (skewOf [2] []) := by decide +kernel
  have hRs : span (skewOf [2] []) = 2 := by decide +kernel
  have hCc : IsConnectedSkew (skewOf [1, 1] []) := by decide +kernel
  have hCs : span (skewOf [1, 1] []) = 2 := by decide +kernel
  rcases hbin.1 with hx | hx
  · exact key hRc hRs (heightB_zero _) (by rw [fr.1, hx]) (by rw [fr.2, ← hxy, hx])
  · exact key hCc hCs (heightB_zero _) (by rw [fc.1, hx]) (by rw [fc.2, ← hxy, hx])

/-- **The head phases of a block with outer bits `(1, 0)`** have height at least `2` for `r < w`:
the half-turn of the block is a block entered by a rise. -/
theorem two_le_heightB_head_fall (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < span A)
    (hX : wordX A j = 1) (hY : wordY A j = 0) {r : ℕ} (hr : r < ω.width) :
    2 ≤ heightB (ω.compose A) (j * p + r) := by
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  obtain ⟨s1, t1, hph1⟩ := hωr.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph1
  obtain ⟨s2, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t2, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hAr : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hA
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  obtain ⟨j', hM⟩ : ∃ j', span A = j + j' := ⟨span A - j, by omega⟩
  have hj'1 : 1 ≤ j' := by omega
  have hX' : wordX (rotate A) j' = 0 := by
    rw [wordX_rotate hA (by omega), show span A - j' = j by omega, hY]
  have hY' : wordY (rotate A) j' = 1 := by
    rw [wordY_rotate hA (by omega), show span A - j' = j by omega, hX]
  have hrise := two_le_heightB_head_rise hωr hpr hf hph1 hAr hj'1
    (by rw [span_rotate]; omega) hX' hY' (r := ω.width - 1 - r)
    (by rw [MarkedInner.width_rotate]; omega)
  rw [MarkedInner.rotate_compose hA.2.1 ω,
    heightB_rotate_eq hC (by
      rw [hsp, hM]
      have := Nat.mul_le_mul_right p (Nat.le_add_left j' j)
      omega)] at hrise
  have e : span (ω.compose A) - 1 - (j' * p + (ω.width - 1 - r)) = j * p + r := by
    rw [hsp, hM, Nat.add_mul]; omega
  rwa [e] at hrise

/-- **The head phases of a block next to an outer height at least `2`** have height at least `2`:
for `1 ≤ j < M` and `r < w`, `h_{j-1} ≥ 2` or `h_j ≥ 2` gives `H(j p + r) ≥ 2`. -/
theorem two_le_heightB_head_of_max (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) (hmax : 2 ≤ heightB A (j - 1) ∨ 2 ≤ heightB A j) {r : ℕ}
    (hr : r < ω.width) : 2 ≤ heightB (ω.compose A) (j * p + r) := by
  have hbin := (closedWord_wordX_wordY hA).binary_le hj.le
  have hstep : heightB A j = heightB A (j - 1) + (wordY A j - wordX A j) := by
    have := heightB_succ A (j - 1)
    rwa [Nat.sub_add_cancel hj1] at this
  rcases hbin with ⟨hx | hx, hy | hy⟩
  · exact two_le_heightB_head_neutral hω hp hf hph hA hj1 hj (by omega) (by omega) hr.le
  · exact two_le_heightB_head_rise hω hp hf hph hA hj1 hj hx hy hr.le
  · exact two_le_heightB_head_fall hω hp hf hA hj1 hj hx hy hr
  · exact two_le_heightB_head_neutral hω hp hf hph hA hj1 hj (by omega) (by omega) hr.le

end SkewRestorationClock.Grid
