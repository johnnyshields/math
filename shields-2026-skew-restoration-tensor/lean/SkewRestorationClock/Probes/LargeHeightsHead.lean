/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/LargeHeightsHead.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Probes.LargeHeightsReduction
import SkewRestorationClock.Strip.WordsHeadDip

/-!
# The head-phase returns of a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:ports`, `lem:strip`).

For `B = ω ∘ A` and `ρ ≤ w` the head heights of the block `j` are
`H(j p + ρ) = h_{j-1} + H(ρ) + G_j(ρ)` (`heightB_compose_head_formula_le`, the formula of
`heightB_compose_head_formula` for `1 ≤ j ≤ M` including the last block), where `G_j` sums the
corrections at the variable slots.  At the block `0` the column words are `1` and the row words
`0` at the slots, and at the last block (`x_M = 1`, `y_M = 0`) the column words are `0` and the row
words `1` there (`eq:ports`).  With the binary words this gives, termwise,

* `G_j(ρ) ≤ 0` and `G_j` is nonincreasing in `ρ`;
* `G_M(ρ) ≤ G_j(ρ)`.

Hence a height `1` at a head phase of the block `j < M` forces `h_j = 1`
(`heightB_head_one_imp`), and positivity of the last block forces `h_{j-1} = 1`
(`heightB_pred_one_of_head_one`).  These are `HeadReturnFwd` and `HeadReturnBwd`
(`headReturnFwd_compose`, `headReturnBwd_compose`), so `largeHeights_compose` holds for every
connected outer.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- The slot corrections of the head `[j p, j p + ρ]` against the head of the block `0`. -/
def headCorr (B : Diagram) (cs : AttachCase) (s t p j ρ : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (ρ + 1),
    ((if i ∈ colSlots cs s t then wordY B (j * p + i) - wordY B i else 0) -
      (if i ∈ rowSlots cs s t then wordX B (j * p + i) - wordX B i else 0))

/-- **The exact head heights of a composite, for the blocks `1 ≤ j ≤ M`.** -/
theorem heightB_compose_head_formula_le (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ span A) {r : ℕ} (hr : r ≤ ω.width) :
    heightB (ω.compose A) (j * p + r) = heightB A (j - 1) + heightB (ω.compose A) r +
      headCorr (ω.compose A) ω.case s' t' p j r := by
  unfold headCorr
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
    · simp only [h1, h2, ite_true]; ring
    · simp only [h1, h2, ite_true, ite_false]; rw [ry h2]; ring
    · simp only [h1, h2, ite_true, ite_false]; rw [rx h1]; ring
    · simp only [h1, h2, ite_false]; rw [rx h1, ry h2]; ring
  rw [hsum, h0, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  ring

/-- At the block `0` the row words vanish and the column words equal `1` at the slots. -/
theorem slot_values_zero (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s' t')
    {A : Diagram} (hA : IsConnectedSkew A) :
    (∀ i ∈ rowSlots ω.case s' t', wordX (ω.compose A) i = 0) ∧
      (∀ i ∈ colSlots ω.case s' t', wordY (ω.compose A) i = 1) := by
  have h := compose_portEquations_zero hω hp hph hA
  generalize ω.case = cs at h ⊢
  cases cs <;> simp only [PortEquations, rowSlots, colSlots, zero_mul, zero_add] at h ⊢ <;>
    simp_all

/-- At the last block the row words equal `1` and the column words vanish at the slots. -/
theorem slot_values_last (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s' t')
    {A : Diagram} (hA : IsConnectedSkew A) :
    (∀ i ∈ rowSlots ω.case s' t', wordX (ω.compose A) (span A * p + i) = 1) ∧
      (∀ i ∈ colSlots ω.case s' t', wordY (ω.compose A) (span A * p + i) = 0) := by
  have h := compose_ports_words hω hp hph hA (j := span A) le_rfl
  rw [wordX_span hA, wordY_span hA] at h
  unfold PortEquations at h
  generalize ω.case = cs at h ⊢
  cases cs <;> simp only [rowSlots, colSlots] at h ⊢ <;> simp_all

/-- The number of variable slots in `[0, ρ]` (a slot that is both a row and a column slot counts
twice). -/
def slotCount (cs : AttachCase) (s t ρ : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (ρ + 1), ((if i ∈ colSlots cs s t then (1 : ℤ) else 0) +
    (if i ∈ rowSlots cs s t then (1 : ℤ) else 0))

/-- **The slot term of a head position**: it is nonpositive, at least `-1` per slot, and exactly
`-1` per slot in the last block. -/
theorem headTerm_bounds (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s' t')
    {A : Diagram} (hA : IsConnectedSkew A) {j i : ℕ} (hj : j ≤ span A) (hi : i ≤ ω.width) :
    let T : ℕ → ℤ := fun j =>
      (if i ∈ colSlots ω.case s' t' then
          wordY (ω.compose A) (j * p + i) - wordY (ω.compose A) i else 0) -
        (if i ∈ rowSlots ω.case s' t' then
          wordX (ω.compose A) (j * p + i) - wordX (ω.compose A) i else 0)
    T j ≤ 0 ∧ -((if i ∈ colSlots ω.case s' t' then (1 : ℤ) else 0) +
      (if i ∈ rowSlots ω.case s' t' then (1 : ℤ) else 0)) ≤ T j ∧
      T (span A) = -((if i ∈ colSlots ω.case s' t' then (1 : ℤ) else 0) +
      (if i ∈ rowSlots ω.case s' t' then (1 : ℤ) else 0)) := by
  intro T
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  obtain ⟨z1, z2⟩ := slot_values_zero hω hp hph hA
  obtain ⟨l1, l2⟩ := slot_values_last hω hp hph hA
  have hjp : j * p ≤ span A * p := Nat.mul_le_mul_right p hj
  obtain ⟨bx, by'⟩ := compose_word_binary hω hA (k := j * p + i) (by omega)
  have a1 : (if i ∈ rowSlots ω.case s' t' then wordX (ω.compose A) i else 0) = 0 := by
    split_ifs with h
    · exact z1 i h
    · rfl
  have a2 : (if i ∈ colSlots ω.case s' t' then wordY (ω.compose A) i else 1) = 1 := by
    split_ifs with h
    · exact z2 i h
    · rfl
  have b1 : (if i ∈ rowSlots ω.case s' t' then
      wordX (ω.compose A) (span A * p + i) else 1) = 1 := by
    split_ifs with h
    · exact l1 i h
    · rfl
  have b2 : (if i ∈ colSlots ω.case s' t' then
      wordY (ω.compose A) (span A * p + i) else 0) = 0 := by
    split_ifs with h
    · exact l2 i h
    · rfl
  by_cases h1 : i ∈ colSlots ω.case s' t' <;> by_cases h2 : i ∈ rowSlots ω.case s' t' <;>
    (simp only [T, h1, h2, ite_true, ite_false] at a1 a2 b1 b2 ⊢; refine ⟨?_, ?_, ?_⟩ <;> omega)

/-- `G_j` is nonincreasing in `ρ`. -/
theorem headCorr_anti (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s' t')
    {A : Diagram} (hA : IsConnectedSkew A) {j ρ ρ' : ℕ} (hj : j ≤ span A) (h1 : ρ ≤ ρ')
    (h2 : ρ' ≤ ω.width) :
    headCorr (ω.compose A) ω.case s' t' p j ρ' ≤ headCorr (ω.compose A) ω.case s' t' p j ρ := by
  induction ρ', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have ih := ih (by omega)
    have hb := (headTerm_bounds hω hp hph hA (j := j) (i := r + 1) hj h2).1
    unfold headCorr at ih ⊢
    rw [Finset.sum_range_succ]
    simp only at hb
    omega

/-- `G_j(ρ) ≥ -(number of slots in [0, ρ])`. -/
theorem headCorr_ge (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s' t')
    {A : Diagram} (hA : IsConnectedSkew A) {j ρ : ℕ} (hj : j ≤ span A) (h2 : ρ ≤ ω.width) :
    -slotCount ω.case s' t' ρ ≤ headCorr (ω.compose A) ω.case s' t' p j ρ := by
  unfold slotCount headCorr
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
  exact (headTerm_bounds hω hp hph hA (j := j) (i := i) hj hi').2.1

/-- `G_M(ρ) = -(number of slots in [0, ρ])`. -/
theorem headCorr_last (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s' t')
    {A : Diagram} (hA : IsConnectedSkew A) {ρ : ℕ} (h2 : ρ ≤ ω.width) :
    headCorr (ω.compose A) ω.case s' t' p (span A) ρ = -slotCount ω.case s' t' ρ := by
  unfold slotCount headCorr
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
  exact (headTerm_bounds hω hp hph hA (j := span A) (i := i) le_rfl hi').2.2

theorem pos_heightB' (hω : ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ}
    (hk : k < span (ω.compose A)) : 0 < heightB (ω.compose A) k :=
  (closedWord_wordX_wordY (hω.isConnectedSkew_compose hA)).height_pos k hk

/-- **A height `1` at a head phase of the block `j < M` forces `h_j = 1`.** -/
theorem heightB_head_one_imp (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j ρ : ℕ} (hj1 : 1 ≤ j)
    (hj : j < span A) (hρ : ρ ≤ ω.width)
    (h1 : heightB (ω.compose A) (j * p + ρ) = 1) : heightB A j = 1 := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hM := Words.span_pos hA
  have hMp : p ≤ span A * p := Nat.le_mul_of_pos_left p hM
  have fρ := heightB_compose_head_formula_le hω hp hf hph hA hj1 hj.le hρ
  have fw := heightB_compose_head_formula_le hω hp hf hph hA hj1 hj.le (le_refl ω.width)
  rw [heightB_compose_head hω hp hf hA hj] at fw
  have hH0 : heightB (ω.compose A) ω.width = 1 := by
    have := heightB_compose_head hω hp hf hA (j := 0) hM
    rwa [zero_mul, zero_add, heightB_zero] at this
  have han := headCorr_anti hω hp hph hA (j := j) (ρ := ρ) (ρ' := ω.width) hj.le hρ le_rfl
  have hpos := pos_heightB' hω hA (k := ρ) (by omega)
  have hpos2 : 0 < heightB A j := (closedWord_wordX_wordY hA).height_pos j hj
  omega

/-- **Positivity of the last block forces `h_{j-1} = 1` at a head phase with height `1`.** -/
theorem heightB_pred_one_of_head_one (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) {j ρ : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ span A) (hρ : ρ < ω.width)
    (h1 : heightB (ω.compose A) (j * p + ρ) = 1) : heightB A (j - 1) = 1 := by
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hM := Words.span_pos hA
  have hMp : p ≤ span A * p := Nat.le_mul_of_pos_left p hM
  have fj := heightB_compose_head_formula_le hω hp hf hph hA hj1 hj hρ.le
  have fM := heightB_compose_head_formula_le hω hp hf hph hA hM le_rfl hρ.le
  have hlast := headCorr_last hω hp hph hA hρ.le
  have hge := headCorr_ge hω hp hph hA (j := j) hj hρ.le
  have hposM : 0 < heightB (ω.compose A) (span A * p + ρ) := pos_heightB' hω hA (by omega)
  have hpred : heightB A (span A - 1) = 1 := by
    have h1' := heightB_compose_private hω hp hf hA (j := span A - 1) (by omega)
    have h2' := heightB_compose_cut hω hp hf hA
    rw [Nat.sub_add_cancel hM] at h1'
    omega
  have hpos2 : 0 < heightB A (j - 1) := (closedWord_wordX_wordY hA).height_pos _ (by omega)
  have hpos := pos_heightB' hω hA (k := ρ) (by omega)
  omega

/-- **`HeadReturnFwd` for every composite.** -/
theorem headReturnFwd_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) :
    HeadReturnFwd (ω.compose A) p ω.width (span (ω.compose A)) := by
  intro c hcN hρ h1
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hd := Nat.div_add_mod c p
  have hm := Nat.mod_lt c (show 0 < p by omega)
  have hcj : c = c / p * p + c % p := by
    have e : p * (c / p) = c / p * p := mul_comm _ _
    omega
  have hjM : c / p < span A := by
    by_contra hcon
    have : span A * p ≤ c / p * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hhj : heightB A (c / p) = 1 := by
    rcases Nat.eq_zero_or_pos (c / p) with h0 | h0
    · rw [h0]; exact heightB_zero A
    · exact heightB_head_one_imp hω hp hf hph hA h0 hjM hρ.le (by rw [← hcj]; exact h1)
  have hq := heightB_compose_private hω hp hf hA hjM
  rw [hhj] at hq
  have e : (c / p + 1) * p = c / p * p + p := by ring
  refine ⟨p - 1 - c % p, by omega, by omega, ?_⟩
  rw [show c + (p - 1 - c % p) = (c / p + 1) * p - 1 by omega]
  exact hq

/-- **`HeadReturnBwd` for every composite.** -/
theorem headReturnBwd_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) :
    HeadReturnBwd (ω.compose A) p ω.width (span (ω.compose A)) := by
  intro e hpe heN hρ h1
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hd := Nat.div_add_mod e p
  have hm := Nat.mod_lt e (show 0 < p by omega)
  have hej : e = e / p * p + e % p := by
    have e' : p * (e / p) = e / p * p := mul_comm _ _
    omega
  have hj1 : 1 ≤ e / p := Nat.div_pos hpe (by omega)
  have hjM : e / p ≤ span A := by
    by_contra hcon
    have : (span A + 1) * p ≤ e / p * p := Nat.mul_le_mul_right p (by omega)
    have e2 : (span A + 1) * p = span A * p + p := by ring
    omega
  have hpred := heightB_pred_one_of_head_one hω hp hf hph hA hj1 hjM hρ (by rw [← hej]; exact h1)
  have hq := heightB_compose_private hω hp hf hA (j := e / p - 1) (by omega)
  rw [hpred, Nat.sub_add_cancel hj1] at hq
  refine ⟨e % p + 1, by omega, by omega, ?_⟩
  rw [show e - (e % p + 1) = e / p * p - 1 by omega]
  exact hq

/-- **`LargeHeights` of every composite of a legal mark over a connected outer**: a stretch of
height at least `2`, bounded by height `1` on both sides and of length at least `p`, starts at a
multiple of `p` and ends at the residue `w`. -/
theorem largeHeights_compose (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s' t') {A : Diagram} (hA : IsConnectedSkew A) :
    LargeHeights (ω.compose A) p ω.width (span (ω.compose A)) :=
  largeHeights_of_headReturn hω hp hf hph hA (headReturnFwd_compose hω hp hf hph hA)
    (headReturnBwd_compose hω hp hf hph hA)

end SkewRestorationClock.Strip
