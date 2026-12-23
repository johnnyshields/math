/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsGridBase.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsGridLen

/-!
# The private heights of a composite and `GridBase`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`: `heightB (ω ∘ A) (j p + w) = heightB A j`).

For `B = ω ∘ A` and `j < M = span A` the height at a private phase `w ≤ r ≤ p - 1` is
`heightB B (j p + r) = heightB A j + heightB B r - 1` (`heightB_compose_private_phase`), and
`heightB B r = heightB ω.E r` for `r < p` (`heightB_compose_lt`): the private path of the inner
shifts by the height of the outer.  `GridBase` therefore splits into

* `PrivateClear`: `2 ≤ heightB A j + heightB ω.E r - 1` for `1 ≤ j < M`, `w < r < p - 1`; it holds
  whenever the inner has `2 ≤ heightB ω.E r` there (`privateClear_of_inner`), is vacuous when
  `p - w - 1 ≤ 1`, and fails exactly when some interior `heightB A j = 1` meets a private phase of
  the inner at height `1`;
* `HeadClear`: `2 ≤ heightB B (j p + r)` for `1 ≤ j < M`, `r < w` (head phases).  It depends on
  the heights and the outer bits of `A`, and is not derivable from `ω` alone
  (`not_gridBase_row`: the row outer violates it).  Automatic for a block entered by a rise
  (`two_le_heightB_head_rise`); in general the head phases of the block `j` dip at most `2` below the
  heights of the block `0` (`heightB_compose_head_dip`), which gives `2 ≤ H` when `h_{j-1} ≥ 3`
  (`two_le_heightB_head_of_ge_three`) and never at the last interior block (`h_{M-1} = 1`).

`gridBase_of_clear`: `HeadClear` and `PrivateClear` give `GridBase`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

theorem heightB_succ (B : Diagram) (k : ℕ) :
    heightB B (k + 1) = heightB B k + (wordY B (k + 1) - wordX B (k + 1)) := by
  unfold heightB wordHeight
  rw [Finset.sum_range_succ _ (k + 1)]

/-- The height of the composite below `p` is that of the inner. -/
theorem heightB_compose_lt (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram}
    (hA : IsConnectedSkew A) {r : ℕ} (hr : r < p) :
    heightB (ω.compose A) r = heightB ω.E r := by
  unfold heightB wordHeight
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [wordX_zero, wordY_zero]
  · obtain ⟨h1, h2⟩ := compose_first_words hω hp hA hi0 (by omega)
    rw [h1, h2]

/-- **The private heights of a composite**: `H(j p + r) + 1 = h_j + H(r)` for `w ≤ r ≤ p - 1`. -/
theorem heightB_compose_private_phase (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj : j < span A)
    {r : ℕ} (hr1 : ω.width ≤ r) (hr2 : r < p) :
    heightB (ω.compose A) (j * p + r) + 1 = heightB A j + heightB (ω.compose A) r := by
  have hpos := Words.span_pos hA
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  induction r, hr1 using Nat.le_induction with
  | base =>
    rw [heightB_compose_head hω hp hf hA hj, show ω.width = 0 * p + ω.width by ring,
      heightB_compose_head hω hp hf hA hpos]
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  | succ r hr ih =>
    have ih := ih (by omega)
    have hle1 : j * p + (r + 1) ≤ span (ω.compose A) := by
      have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
      have e : (j + 1) * p = j * p + p := by ring
      omega
    obtain ⟨c1, c2⟩ := compose_private_const hω hp hf hph hA (j := j) (r := r + 1) (by omega)
      (by omega) hle1
    rw [show j * p + (r + 1) = (j * p + r) + 1 by ring, heightB_succ, heightB_succ (k := r)]
    rw [show (j * p + r) + 1 = j * p + (r + 1) by ring, c1, c2]
    omega

/-- `HeadClear`: the head phases of the blocks `1 ≤ j < M` have height at least `2`. -/
def HeadClear (B : Diagram) (p w M : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < M → ∀ r, r < w → 2 ≤ heightB B (j * p + r)

/-- `PrivateClear`: the private phases `w < r < p - 1` of the blocks `1 ≤ j < M` have height at
least `2`. -/
def PrivateClear (B : Diagram) (p w M : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < M → ∀ r, w < r → r + 1 < p → 2 ≤ heightB B (j * p + r)

/-- **`GridBase` from `HeadClear` and `PrivateClear`.** -/
theorem gridBase_of_clear {B : Diagram} {w M : ℕ} (hp0 : 0 < p) (hw : w < p)
    (hH : HeadClear B p w M) (hP : PrivateClear B p w M) : GridBase B p w M := by
  intro k hk1 hk2 hk3
  have hd := Nat.div_add_mod k p
  have hm := Nat.mod_lt k hp0
  have hj1 : 1 ≤ k / p := by
    by_contra h
    have : k / p = 0 := Nat.lt_one_iff.1 (not_le.1 h)
    rw [this] at hd; omega
  have hjM : k / p < M := by
    by_contra h
    have : M * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega)
    have e : k / p * p = p * (k / p) := mul_comm _ _
    omega
  have hk : k = k / p * p + k % p := by
    have e : k / p * p = p * (k / p) := mul_comm _ _
    omega
  by_contra hne
  push Not at hne
  rcases lt_or_ge (k % p) w with h | h
  · have := hH _ hj1 hjM _ h
    rw [← hk] at this
    omega
  · have h1 : w < k % p := by omega
    have h2 : k % p + 1 < p := by omega
    have := hP _ hj1 hjM _ h1 h2
    rw [← hk] at this
    omega

/-- **`PrivateClear` from the inner.**  If the inner has height at least `2` at the private phases
`w < r < p - 1`, the composite has height at least `2` there at every block (the heights `heightB A j`
of the interior blocks are at least `1`). -/
theorem privateClear_of_inner (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    (hin : ∀ r, ω.width < r → r + 1 < p → 2 ≤ heightB ω.E r) :
    PrivateClear (ω.compose A) p ω.width M := by
  intro j hj1 hjM r hr1 hr2
  have hjA : j < span A := by omega
  have key := heightB_compose_private_phase hω hp hf hph hA hjA (r := r) (by omega) (by omega)
  rw [heightB_compose_lt hω hp hA (r := r) (by omega)] at key
  have hcw := closedWord_wordX_wordY hA
  have hpj : 0 < heightB A j := hcw.height_pos j hjA
  have := hin r hr1 hr2
  omega

/-- **`PrivateClear` is vacuous without interior private phases.** -/
theorem privateClear_of_le {B : Diagram} {w M : ℕ} (h : p ≤ w + 2) : PrivateClear B p w M := by
  intro j hj1 hjM r hr1 hr2
  omega

/-- **`HeadClear` fails for a row outer**: the chart-figure mark over the row `(5)` has height `1`
at the head position `4`, so `GridBase` is not a property of the mark alone. -/
theorem not_gridBase_row : ¬ GridBase (chartFigureInner.compose (skewOf [5] [])) 3 2 5 := by
  intro h
  have := h 4 (by norm_num) (by norm_num) (by decide +kernel)
  omega

/-- **A block entered by a rise has the heads of the block `0`.**  If the outer bits at `j` are
those at `0` (`(x, y) = (0, 1)`, the height rises by one), then `H(j p + r) = h_{j-1} + H(r)` for
`r ≤ w`; so the head phases of such a block have height at least `2`. -/
theorem heightB_compose_head_rise (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) (hX : wordX A j = 0) (hY : wordY A j = 1) {r : ℕ} (hr : r ≤ ω.width) :
    heightB (ω.compose A) (j * p + r) = heightB A (j - 1) + heightB (ω.compose A) r := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hwords : ∀ i, i ≤ ω.width → wordX (ω.compose A) (j * p + i) = wordX (ω.compose A) i ∧
      wordY (ω.compose A) (j * p + i) = wordY (ω.compose A) i := fun i hi => by
    have := compose_head_words_eq hω hp hf hph hA (j := j) (j' := 0) (by omega) (by omega)
      (by rw [hX, wordX_zero]) (by rw [hY, wordY_zero]) hi
    simpa using this
  have hpm : j * p - 1 = (j - 1 + 1) * p - 1 := by rw [Nat.sub_add_cancel hj1]
  have hbase : heightB (ω.compose A) (j * p - 1) = heightB A (j - 1) := by
    rw [hpm]; exact heightB_compose_private hω hp hf hA (by omega)
  have hjp : 1 ≤ j * p := Nat.mul_pos hj1 (by omega)
  induction r with
  | zero =>
    have h0 : heightB (ω.compose A) (j * p) = heightB (ω.compose A) (j * p - 1) +
        (wordY (ω.compose A) (j * p) - wordX (ω.compose A) (j * p)) := by
      have := heightB_succ (ω.compose A) (j * p - 1)
      rwa [Nat.sub_add_cancel hjp] at this
    obtain ⟨a1, a2⟩ := hwords 0 (by omega)
    simp only [Nat.add_zero] at a1 a2 ⊢
    rw [h0, hbase, a1, a2]
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  | succ r ih =>
    have ih := ih (by omega)
    obtain ⟨a1, a2⟩ := hwords (r + 1) hr
    rw [show j * p + (r + 1) = (j * p + r) + 1 by ring, heightB_succ, ih, heightB_succ (k := r)]
    rw [show (j * p + r) + 1 = j * p + (r + 1) by ring, a1, a2]
    ring

/-- The head phases of a block entered by a rise have height at least `2`. -/
theorem two_le_heightB_head_rise (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) (hX : wordX A j = 0) (hY : wordY A j = 1) {r : ℕ} (hr : r ≤ ω.width) :
    2 ≤ heightB (ω.compose A) (j * p + r) := by
  rw [heightB_compose_head_rise hω hp hf hph hA hj1 hj hX hY hr]
  have hcw := closedWord_wordX_wordY hA
  have h1 : 0 < heightB A (j - 1) := hcw.height_pos (j - 1) (by omega)
  have hC := hω.isConnectedSkew_compose hA
  have h2 : 1 ≤ heightB (ω.compose A) r := by
    have hsp := span_compose_nat hω hp hA
    have hw := width_lt_of_legal hω hp
    have hpos := Words.span_pos hA
    have hcw' := closedWord_wordX_wordY hC
    have := hcw'.height_pos r (by
      rw [hsp]
      have : p ≤ span A * p := Nat.le_mul_of_pos_left p hpos
      omega)
    exact this
  omega

/-- The height in a block is the height before it plus the partial sum of the increments. -/
theorem heightB_block_sum (B : Diagram) {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    heightB B (q + r) = heightB B (q - 1) +
      ∑ i ∈ Finset.range (r + 1), (wordY B (q + i) - wordX B (q + i)) := by
  induction r with
  | zero =>
    have := heightB_succ B (q - 1)
    rw [Nat.sub_add_cancel hq] at this
    simp [this]
  | succ r ih =>
    rw [show q + (r + 1) = (q + r) + 1 by ring, heightB_succ, ih, Finset.sum_range_succ _ (r + 1)]
    rw [show q + r + 1 = q + (r + 1) by ring]
    ring

theorem card_slots_le (cs : AttachCase) (s t : ℕ) :
    (rowSlots cs s t).card + (colSlots cs s t).card ≤ 2 := by
  cases cs <;> simp [rowSlots, colSlots] <;> exact Finset.card_le_two

/-- **The head phases dip at most `2` below the block `0`**: for every outer bits and
`1 ≤ j < M`, `r ≤ w`: `h_{j-1} + H(r) ≤ H(j p + r) + 2`.  (The words of the heads of the blocks
`j` and `0` differ only at the two variable slots.) -/
theorem heightB_compose_head_dip (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) {r : ℕ} (hr : r ≤ ω.width) :
    heightB A (j - 1) + heightB (ω.compose A) r ≤ heightB (ω.compose A) (j * p + r) + 2 := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hjp : 1 ≤ j * p := Nat.mul_pos hj1 (by omega)
  have hrep := compose_head_rep hω hp hf hph hA (j := j) (by omega)
  have hpm : j * p - 1 = (j - 1 + 1) * p - 1 := by rw [Nat.sub_add_cancel hj1]
  have hbase : heightB (ω.compose A) (j * p - 1) = heightB A (j - 1) := by
    rw [hpm]; exact heightB_compose_private hω hp hf hA (by omega)
  have hsum := heightB_block_sum (ω.compose A) hjp r
  rw [hbase] at hsum
  have h0 : heightB (ω.compose A) r =
      ∑ i ∈ Finset.range (r + 1), (wordY (ω.compose A) i - wordX (ω.compose A) i) := by
    unfold heightB wordHeight; rfl
  have hle : ∀ i, i ≤ ω.width → j * p + i ≤ span (ω.compose A) := fun i hi => by
    have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    omega
  have hle0 : ∀ i, i ≤ ω.width → i ≤ span (ω.compose A) := fun i hi => by
    have : p ≤ span A * p := Nat.le_mul_of_pos_left p (Words.span_pos hA)
    omega
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (wordY (ω.compose A) i - wordX (ω.compose A) i) ≤
        (wordY (ω.compose A) (j * p + i) - wordX (ω.compose A) (j * p + i)) +
          ((if i ∈ rowSlots ω.case s' t' then (1 : ℤ) else 0) +
            (if i ∈ colSlots ω.case s' t' then (1 : ℤ) else 0)) := by
    intro i hi
    have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
    obtain ⟨rx, ry⟩ := hrep i hi'
    obtain ⟨bx, by'⟩ := compose_word_binary hω hA (k := j * p + i) (hle i hi')
    obtain ⟨bx0, by0⟩ := compose_word_binary hω hA (k := i) (hle0 i hi')
    have hx : wordX (ω.compose A) (j * p + i) ≤
        wordX (ω.compose A) i + (if i ∈ rowSlots ω.case s' t' then (1 : ℤ) else 0) := by
      by_cases h1 : i ∈ rowSlots ω.case s' t'
      · rw [if_pos h1]; omega
      · rw [if_neg h1, rx h1]; omega
    have hy : wordY (ω.compose A) i ≤
        wordY (ω.compose A) (j * p + i) + (if i ∈ colSlots ω.case s' t' then (1 : ℤ) else 0) := by
      by_cases h2 : i ∈ colSlots ω.case s' t'
      · rw [if_pos h2]; omega
      · rw [if_neg h2, ry h2]; omega
    omega
  have hsumle := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsumle
  have hc1 : ∑ i ∈ Finset.range (r + 1), (if i ∈ rowSlots ω.case s' t' then (1 : ℤ) else 0) ≤
      ((rowSlots ω.case s' t').card : ℤ) := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)
  have hc2 : ∑ i ∈ Finset.range (r + 1), (if i ∈ colSlots ω.case s' t' then (1 : ℤ) else 0) ≤
      ((colSlots ω.case s' t').card : ℤ) := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)
  have hcard := card_slots_le ω.case s' t'
  have hcard' : ((rowSlots ω.case s' t').card : ℤ) + ((colSlots ω.case s' t').card : ℤ) ≤ 2 := by
    exact_mod_cast hcard
  omega

/-- **The head phases of a block with `h_{j-1} ≥ 3` have height at least `2`.** -/
theorem two_le_heightB_head_of_ge_three (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) (h3 : 3 ≤ heightB A (j - 1)) {r : ℕ} (hr : r ≤ ω.width) :
    2 ≤ heightB (ω.compose A) (j * p + r) := by
  have := heightB_compose_head_dip hω hp hf hph hA hj1 hj hr
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  have hcw' := closedWord_wordX_wordY hC
  have h2 : 1 ≤ heightB (ω.compose A) r := by
    have := hcw'.height_pos r (by
      rw [hsp]
      have : p ≤ span A * p := Nat.le_mul_of_pos_left p (Words.span_pos hA)
      omega)
    exact this
  omega

end SkewRestorationClock.Strip
