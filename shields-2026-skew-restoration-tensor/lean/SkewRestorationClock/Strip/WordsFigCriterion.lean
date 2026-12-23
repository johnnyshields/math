/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsFigCriterion.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsHeadDip

/-!
# `HeadClear` for the chart-figure mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:ports`, `lem:strip`).

The head heights of a block of a composite depend on the outer only through the outer bits `(x_j,
y_j)` and the height `h_{j-1}` (`heightB_head_cross`: `H(j p + r) - h_{j-1}` is the same for two
outers and two blocks with equal outer bits).  For the chart-figure mark (`p = 3`, `w = 2`) the four
reference blocks give the head increments `σ(r)`, `r < 2`: rise `(0,1)`: `1, 1`; `(1,1)`: `1, 1`;
fall `(1,0)`: `1, 0`; neutral `(0,0)`: `1, 0` (`fig_sigma`).  Hence `fig_headClear_iff`:
`HeadClear` holds exactly when no block `1 ≤ j < M` has `h_{j-1} = 1` and outer bits `(0, 0)`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- The words of the head of a block depend only on the outer bits. -/
theorem compose_head_words_cross (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    {j j' : ℕ} (hj : j ≤ span A) (hj' : j' ≤ span A')
    (hX : wordX A j = wordX A' j') (hY : wordY A j = wordY A' j') {r : ℕ} (hr : r ≤ ω.width) :
    wordX (ω.compose A) (j * p + r) = wordX (ω.compose A') (j' * p + r) ∧
      wordY (ω.compose A) (j * p + r) = wordY (ω.compose A') (j' * p + r) := by
  have hsp := span_compose_nat hω hp hA
  have hsp' := span_compose_nat hω hp hA'
  have hw := width_lt_of_legal hω hp
  have hh : headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j =
      headLists (wordX (ω.compose A')) (wordY (ω.compose A')) p ω.width j' := by
    rw [compose_head_eq hω hp hf hph hA hj, compose_head_eq hω hp hf hph hA' hj', hX, hY,
      headLists_zero_compose_eq hω hp hf hph hA hA']
  simp only [headLists, Prod.mk.injEq] at hh
  obtain ⟨hx, hy⟩ := hh
  have hxm := Finset.ext_iff.1 hx r
  have hym := Finset.ext_iff.1 hy r
  simp only [Finset.mem_filter, Finset.mem_range] at hxm hym
  have hrw : r < ω.width + 1 := by omega
  have hxm' : wordX (ω.compose A) (j * p + r) = 1 ↔ wordX (ω.compose A') (j' * p + r) = 1 := by
    simpa [hrw] using hxm
  have hym' : wordY (ω.compose A) (j * p + r) = 1 ↔ wordY (ω.compose A') (j' * p + r) = 1 := by
    simpa [hrw] using hym
  have b1 := compose_word_binary hω hA (k := j * p + r) (by
    have : j * p ≤ span A * p := Nat.mul_le_mul_right p hj
    omega)
  have b2 := compose_word_binary hω hA' (k := j' * p + r) (by
    have : j' * p ≤ span A' * p := Nat.mul_le_mul_right p hj'
    omega)
  refine ⟨?_, ?_⟩
  · rcases b1.1 with h1 | h1 <;> rcases b2.1 with h2 | h2 <;> rw [h1, h2] at hxm' <;> simp_all
  · rcases b1.2 with h1 | h1 <;> rcases b2.2 with h2 | h2 <;> rw [h1, h2] at hym' <;> simp_all

/-- **The head increments of a block depend only on the outer bits.** -/
theorem heightB_head_cross (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    {j j' : ℕ} (hj1 : 1 ≤ j) (hj : j < span A) (hj1' : 1 ≤ j') (hj' : j' < span A')
    (hX : wordX A j = wordX A' j') (hY : wordY A j = wordY A' j') {r : ℕ} (hr : r ≤ ω.width) :
    heightB (ω.compose A) (j * p + r) + heightB A' (j' - 1) =
      heightB (ω.compose A') (j' * p + r) + heightB A (j - 1) := by
  have hw := width_lt_of_legal hω hp
  have hjp : 1 ≤ j * p := Nat.mul_pos hj1 (by omega)
  have hjp' : 1 ≤ j' * p := Nat.mul_pos hj1' (by omega)
  have hb : ∀ {B : Diagram} (hB : IsConnectedSkew B) {i : ℕ}, 1 ≤ i → i < span B →
      heightB (ω.compose B) (i * p - 1) = heightB B (i - 1) := by
    intro B hB i hi1 hi
    have hpm : i * p - 1 = (i - 1 + 1) * p - 1 := by rw [Nat.sub_add_cancel hi1]
    rw [hpm]; exact heightB_compose_private hω hp hf hB (by omega)
  have s1 := heightB_block_sum (ω.compose A) hjp r
  have s2 := heightB_block_sum (ω.compose A') hjp' r
  rw [hb hA hj1 hj] at s1
  rw [hb hA' hj1' hj'] at s2
  have hsum : ∑ i ∈ Finset.range (r + 1),
        (wordY (ω.compose A) (j * p + i) - wordX (ω.compose A) (j * p + i)) =
      ∑ i ∈ Finset.range (r + 1),
        (wordY (ω.compose A') (j' * p + i) - wordX (ω.compose A') (j' * p + i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
    obtain ⟨e1, e2⟩ := compose_head_words_cross hω hp hf hph hA hA' hj.le hj'.le hX hY hi'
    rw [e1, e2]
  rw [s1, s2, hsum]
  ring

/-- The four reference blocks of the chart figure over `(2,2)`, `(4)`, `(1,1)`: head increments of
the rise, the fall, the neutral and the `(1,1)` step. -/
theorem fig_sigma :
    -- rise: block 1 of `(2,2)`
    (wordX (skewOf [2, 2] []) 1 = 0 ∧ wordY (skewOf [2, 2] []) 1 = 1 ∧
      ∀ r < 2, heightB (chartFigureInner.compose (skewOf [2, 2] [])) (1 * 3 + r) =
        heightB (skewOf [2, 2] []) 0 + 1) ∧
    -- fall: block 2 of `(2,2)`
    (wordX (skewOf [2, 2] []) 2 = 1 ∧ wordY (skewOf [2, 2] []) 2 = 0 ∧
      heightB (chartFigureInner.compose (skewOf [2, 2] [])) (2 * 3 + 0) =
        heightB (skewOf [2, 2] []) 1 + 1 ∧
      heightB (chartFigureInner.compose (skewOf [2, 2] [])) (2 * 3 + 1) =
        heightB (skewOf [2, 2] []) 1) ∧
    -- neutral: block 1 of `(4)`
    (wordX (skewOf [4] []) 1 = 0 ∧ wordY (skewOf [4] []) 1 = 0 ∧
      heightB (chartFigureInner.compose (skewOf [4] [])) (1 * 3 + 0) =
        heightB (skewOf [4] []) 0 + 1 ∧
      heightB (chartFigureInner.compose (skewOf [4] [])) (1 * 3 + 1) =
        heightB (skewOf [4] []) 0) ∧
    -- `(1,1)`: block 1 of `(1,1)`
    (wordX (skewOf [1, 1] []) 1 = 1 ∧ wordY (skewOf [1, 1] []) 1 = 1 ∧
      ∀ r < 2, heightB (chartFigureInner.compose (skewOf [1, 1] [])) (1 * 3 + r) =
        heightB (skewOf [1, 1] []) 0 + 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide +kernel

theorem fig_legal : chartFigureInner.IsLegal := by decide +kernel
theorem fig_period : chartFigureInner.period = ((3 : ℕ) : ℤ) := by decide +kernel
theorem fig_width : chartFigureInner.width = 2 := by decide +kernel

/-- **`HeadClear` for the chart-figure mark.**  For a connected outer `A` of span `M`, the head
phases `r < 2` of the blocks `1 ≤ j < M` of `ω ∘ A` have height at least `2` exactly when no block
has `h_{j-1} = 1` and outer bits `(0, 0)` (a neutral step at the base height). -/
theorem fig_headClear_iff {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M) :
    HeadClear (chartFigureInner.compose A) 3 2 M ↔
      ∀ j, 1 ≤ j → j < M → ¬ (heightB A (j - 1) = 1 ∧ wordX A j = 0 ∧ wordY A j = 0) := by
  have hω := fig_legal
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s1, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t1, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨⟨r1x, r1y, r1h⟩, ⟨f1x, f1y, f1h0, f1h1⟩, ⟨n1x, n1y, n1h0, n1h1⟩, ⟨d1x, d1y, d1h⟩⟩ :=
    fig_sigma
  have cSq : IsConnectedSkew (skewOf [2, 2] []) := by decide +kernel
  have cRow : IsConnectedSkew (skewOf [4] []) := by decide +kernel
  have cDom : IsConnectedSkew (skewOf [1, 1] []) := by decide +kernel
  have spSq : span (skewOf [2, 2] []) = 3 := by decide +kernel
  have spRow : span (skewOf [4] []) = 4 := by decide +kernel
  have spDom : span (skewOf [1, 1] []) = 2 := by decide +kernel
  have hcw := closedWord_wordX_wordY hA
  have hP : (0 : ℕ) < 3 := by norm_num
  have e11 : (1 : ℕ) - 1 = 0 := rfl
  have e21 : (2 : ℕ) - 1 = 1 := rfl
  constructor
  · intro h j hj1 hjM ⟨hh1, hx, hy⟩
    have := h j hj1 hjM 1 (by norm_num)
    have hc := heightB_head_cross (ω := chartFigureInner) (p := 3) hω fig_period (by norm_num) hph
      hA cRow (j := j) (j' := 1) hj1 (by omega) le_rfl (by omega) (by rw [hx, n1x])
      (by rw [hy, n1y]) (r := 1) (by rw [fig_width]; norm_num)
    rw [e11, n1h1, hh1] at hc
    omega
  · intro h j hj1 hjM r hr
    have hjA : j < span A := by omega
    have hbin := hcw.binary_le (k := j) (by omega)
    have hp1 : 0 < heightB A (j - 1) := hcw.height_pos (j - 1) (by omega)
    have hp2 : 0 < heightB A j := hcw.height_pos j hjA
    have hrec : heightB A j = heightB A (j - 1) + (wordY A j - wordX A j) := by
      have := heightB_succ A (j - 1)
      rwa [Nat.sub_add_cancel hj1] at this
    have hrw : r ≤ chartFigureInner.width := by rw [fig_width]; omega
    have hmain := fun {A' : Diagram} (hA' : IsConnectedSkew A') {j' : ℕ} (hj1' : 1 ≤ j')
        (hj' : j' < span A') (hX : wordX A j = wordX A' j') (hY : wordY A j = wordY A' j') =>
      heightB_head_cross (ω := chartFigureInner) (p := 3) hω fig_period (by norm_num) hph
        hA hA' hj1 hjA hj1' hj' hX hY hrw
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hbin with ⟨hx | hx, hy | hy⟩
    · -- (0, 0)
      have hne : heightB A (j - 1) ≠ 1 := fun h1 => h j hj1 hjM ⟨h1, hx, hy⟩
      have hc := hmain cRow (j' := 1) le_rfl (by omega) (by rw [hx, n1x]) (by rw [hy, n1y])
      rw [e11] at hc
      rcases hr01 with rfl | rfl
      · rw [n1h0] at hc; omega
      · rw [n1h1] at hc; omega
    · -- (0, 1)
      have hc := hmain cSq (j' := 1) le_rfl (by omega) (by rw [hx, r1x]) (by rw [hy, r1y])
      rw [e11, r1h r hr] at hc
      omega
    · -- (1, 0)
      have hc := hmain cSq (j' := 2) (by norm_num) (by omega) (by rw [hx, f1x]) (by rw [hy, f1y])
      rw [e21] at hc
      rw [hx, hy] at hrec
      rcases hr01 with rfl | rfl
      · rw [f1h0] at hc; omega
      · rw [f1h1] at hc; omega
    · -- (1, 1)
      have hc := hmain cDom (j' := 1) le_rfl (by omega) (by rw [hx, d1x]) (by rw [hy, d1y])
      rw [e11, d1h r hr] at hc
      omega

/-- **`GridBase` for the chart-figure mark**: it holds exactly when no block `1 ≤ j < M` of the
outer has `h_{j-1} = 1` and outer bits `(0, 0)` (the private half is vacuous for `p = w + 1`). -/
theorem fig_gridBase_iff {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M) :
    GridBase (chartFigureInner.compose A) 3 2 M ↔
      ∀ j, 1 ≤ j → j < M → ¬ (heightB A (j - 1) = 1 ∧ wordX A j = 0 ∧ wordY A j = 0) := by
  rw [← fig_headClear_iff hA hspA]
  constructor
  · intro hGB j hj1 hjM r hr
    have hω := fig_legal
    have hsp := span_compose_nat hω fig_period hA
    rw [fig_width] at hsp
    have hC := hω.isConnectedSkew_compose hA
    have hpos : 0 < heightB (chartFigureInner.compose A) (j * 3 + r) :=
      (closedWord_wordX_wordY hC).height_pos _ (by
        rw [hsp, hspA]
        have : (j + 1) * 3 ≤ M * 3 := Nat.mul_le_mul_right 3 hjM
        omega)
    by_contra hcon
    have h1 : heightB (chartFigureInner.compose A) (j * 3 + r) = 1 := by omega
    have := hGB (j * 3 + r) (by omega) (by
      have : (j + 1) * 3 ≤ M * 3 := Nat.mul_le_mul_right 3 hjM
      omega) h1
    omega
  · intro hH
    exact gridBase_of_clear (by norm_num) (by norm_num) hH (privateClear_of_le (by norm_num))

end SkewRestorationClock.Strip
