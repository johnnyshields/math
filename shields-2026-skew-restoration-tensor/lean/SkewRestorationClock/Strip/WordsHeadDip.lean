/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsHeadDip.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsGridBase

/-!
# The exact head heights of a composite and the necessity of the private condition

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:ports`, `lem:strip`).

* `heightB_compose_head_formula`: for `1 ≤ j < M` and `r ≤ w`,
  `H(j p + r) = h_{j-1} + H(r) + Σ_{i ≤ r} ([i ∈ colSlots] (Y(j p + i) - Y(i)) -
  [i ∈ rowSlots] (X(j p + i) - X(i)))`: the head path of the block `j` is the head path of the
  block `0` shifted by `h_{j-1}` and corrected at the two variable slots, where the words are the
  outer bits (`eq:ports`).  `headClear_iff` restates `HeadClear` by it.
* `privateCutFree_of_gridBase`: for `M ≥ 2`, `GridBase (ω ∘ A) p w M` forces `2 ≤ heightB ω.E r` at
  every private phase `w < r < p - 1`, because the last interior block has `h_{M-1} = 1`.  So the
  private condition of `privateClear_of_inner` is necessary, not only sufficient.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **The exact head heights of a composite.** -/
theorem heightB_compose_head_formula (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) {r : ℕ} (hr : r ≤ ω.width) :
    heightB (ω.compose A) (j * p + r) = heightB A (j - 1) + heightB (ω.compose A) r +
      ∑ i ∈ Finset.range (r + 1),
        ((if i ∈ colSlots ω.case s' t' then
            wordY (ω.compose A) (j * p + i) - wordY (ω.compose A) i else 0) -
          (if i ∈ rowSlots ω.case s' t' then
            wordX (ω.compose A) (j * p + i) - wordX (ω.compose A) i else 0)) := by
  have hw := width_lt_of_legal hω hp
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
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (wordY (ω.compose A) (j * p + i) - wordX (ω.compose A) (j * p + i)) =
        (wordY (ω.compose A) i - wordX (ω.compose A) i) +
          ((if i ∈ colSlots ω.case s' t' then
              wordY (ω.compose A) (j * p + i) - wordY (ω.compose A) i else 0) -
            (if i ∈ rowSlots ω.case s' t' then
              wordX (ω.compose A) (j * p + i) - wordX (ω.compose A) i else 0)) := by
    intro i hi
    have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
    obtain ⟨rx, ry⟩ := hrep i hi'
    by_cases h1 : i ∈ rowSlots ω.case s' t' <;> by_cases h2 : i ∈ colSlots ω.case s' t'
    · simp only [h1, h2, if_true]; ring
    · simp only [h1, h2, if_true, if_false]; rw [ry h2]; ring
    · simp only [h1, h2, if_true, if_false]; rw [rx h1]; ring
    · simp only [h1, h2, if_false]; rw [rx h1, ry h2]; ring
  rw [hsum, h0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  ring

/-- **`HeadClear` by the exact formula.** -/
theorem headClear_iff (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M) :
    HeadClear (ω.compose A) p ω.width M ↔
      ∀ j, 1 ≤ j → j < M → ∀ r, r < ω.width →
        2 ≤ heightB A (j - 1) + heightB ω.E r +
          ∑ i ∈ Finset.range (r + 1),
            ((if i ∈ colSlots ω.case s' t' then
                wordY (ω.compose A) (j * p + i) - wordY (ω.compose A) i else 0) -
              (if i ∈ rowSlots ω.case s' t' then
                wordX (ω.compose A) (j * p + i) - wordX (ω.compose A) i else 0)) := by
  have hw := width_lt_of_legal hω hp
  have key : ∀ j, 1 ≤ j → j < M → ∀ r, r < ω.width →
      heightB (ω.compose A) (j * p + r) = heightB A (j - 1) + heightB ω.E r +
        ∑ i ∈ Finset.range (r + 1),
          ((if i ∈ colSlots ω.case s' t' then
              wordY (ω.compose A) (j * p + i) - wordY (ω.compose A) i else 0) -
            (if i ∈ rowSlots ω.case s' t' then
              wordX (ω.compose A) (j * p + i) - wordX (ω.compose A) i else 0)) := by
    intro j hj1 hjM r hr
    rw [heightB_compose_head_formula hω hp hf hph hA hj1 (by omega) hr.le,
      heightB_compose_lt hω hp hA (r := r) (by omega)]
  unfold HeadClear
  constructor
  · intro h j hj1 hjM r hr
    have := h j hj1 hjM r hr
    rwa [key j hj1 hjM r hr] at this
  · intro h j hj1 hjM r hr
    have := h j hj1 hjM r hr
    rwa [← key j hj1 hjM r hr] at this

/-- **The private condition is necessary** for `GridBase` when `M ≥ 2`: at the last interior block
`h_{M-1} = 1`, so a private phase of the inner at height `1` is a base point off the grid phases. -/
theorem privateCutFree_of_gridBase (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    (hM : 2 ≤ M) (hGB : GridBase (ω.compose A) p ω.width M) :
    ∀ r, ω.width < r → r + 1 < p → 2 ≤ heightB ω.E r := by
  intro r hr1 hr2
  have hw := width_lt_of_legal hω hp
  have hjA : M - 1 < span A := by omega
  have key := heightB_compose_private_phase hω hp hf hph hA hjA (r := r) (by omega) (by omega)
  rw [heightB_compose_lt hω hp hA (r := r) (by omega)] at key
  -- `h_{M-1} = 1`
  have hcw := closedWord_wordX_wordY hA
  have hpred : heightB A (M - 1) = 1 := by
    have := hcw.height_pred
    rw [hspA] at this
    exact this
  rw [hpred] at key
  have hE : 1 ≤ heightB ω.E r := by
    have hC := hω.isConnectedSkew_compose hA
    have hsp := span_compose_nat hω hp hA
    have hc2 : 0 < heightB (ω.compose A) r := (closedWord_wordX_wordY hC).height_pos r (by
      rw [hsp]
      have : p ≤ span A * p := Nat.le_mul_of_pos_left p (Words.span_pos hA)
      omega)
    rw [heightB_compose_lt hω hp hA (r := r) (by omega)] at hc2
    exact hc2
  by_contra hcon
  have h1 : heightB ω.E r = 1 := by omega
  have hbase : heightB (ω.compose A) ((M - 1) * p + r) = 1 := by omega
  have hk1 : p ≤ (M - 1) * p + r := by
    have : p ≤ (M - 1) * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have hk2 : (M - 1) * p + r < M * p := by
    have e : M * p = (M - 1) * p + p := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp; ring
    omega
  have := hGB _ hk1 hk2 hbase
  have hmod : ((M - 1) * p + r) % p = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod] at this
  omega

end SkewRestorationClock.Strip
