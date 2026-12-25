/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Heights

/-!
# `app:edits`: the four edited words

With the four ordered sites, the words `C = F[0, L] - w`, `D = G[q, N] + x`, `C' = G[0, L] - z`
and `D' = F[q, N] + y`, `L = N - q`, are closed (`eq:four-edits`).  The one cited input is the cut
at the lag.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words

/-- The cut at the lag, from the last common cut theorem and the coequal cut window
(`skew-coframe-rigidity`), stated in the vocabulary used here: height one just before the first
index at which the inputs differ. -/
def CutAtLagStatement : Prop :=
  ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ∀ q, IsLag hA hB q → heightB A (q - 1) = 1

variable {F G : Diagram}

theorem mem_losses {C D : Diagram} {l : Label} {i : ℕ} : (l, i) ∈ losses C D ↔
    i < span C + 1 ∧ support (wordX C) (wordY C) l i = 1 ∧
      support (wordX D) (wordY D) l i = 0 := by
  unfold losses
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have : l ∈ ({.X, .Y} : Finset Label) := by cases l <;> simp
  simp only [this, true_and]

private theorem wordX_turn {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) :
    wordX (rotate A) k = wordY A (span A - k) := word_rotate hA .X hk

private theorem wordY_turn {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) :
    wordY (rotate A) k = wordX A (span A - k) := word_rotate hA .Y hk

/-- Two words agree at a date at which neither has a loss. -/
theorem word_eq_of_no_loss {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D)
    (hs : span C = span D) {i : ℕ} (hi : i ≤ span C)
    (h : ∀ l, (l, i) ∉ losses C D ∧ (l, i) ∉ losses D C) :
    wordX D i = wordX C i ∧ wordY D i = wordY C i := by
  have a := (closedWord_wordX_wordY hC).binary_le hi
  have b := (closedWord_wordX_wordY hD).binary_le (show i ≤ span D by omega)
  have hC' : i < span C + 1 := by omega
  have hD' : i < span D + 1 := by omega
  have hX := h .X
  have hY := h .Y
  simp only [mem_losses, support, hC', hD', true_and] at hX hY
  generalize wordX C i = xc at a hX ⊢
  generalize wordX D i = xd at b hX ⊢
  generalize wordY C i = yc at a hY ⊢
  generalize wordY D i = yd at b hY ⊢
  omega

/-- The height difference of two words is the difference of the numbers of losses up to the
date. -/
theorem heightB_sub_of_losses (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hs : span F = span G) {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z)
    (h1 : losses F G = {x, w}) (h2 : losses G F = {y, z}) {k : ℕ} (hk : k < span F) :
    heightB F k - heightB G k =
      ((if x.2 ≤ k then 1 else 0) + (if w.2 ≤ k then 1 else 0))
        - ((if y.2 ≤ k then 1 else 0) + (if z.2 ≤ k then 1 else 0)) := by
  have cF := closedWord_wordX_wordY hF
  have cG : ClosedWord (span F) (wordX G) (wordY G) := hs ▸ closedWord_wordX_wordY hG
  have pt : ∀ i ≤ k, (wordY F i - wordX F i) - (wordY G i - wordX G i)
      = ∑ v ∈ losses F G, (if v.2 = i then (1 : ℤ) else 0)
        - ∑ v ∈ losses G F, (if v.2 = i then (1 : ℤ) else 0) := by
    intro i hi
    have hiF : i ≤ span F := by omega
    have count : ∀ (C D : Diagram), span C = span F → span D = span F →
        ∑ v ∈ losses C D, (if v.2 = i then (1 : ℤ) else 0)
          = ∑ l ∈ ({.X, .Y} : Finset Label),
              if support (wordX C) (wordY C) l i = 1 ∧ support (wordX D) (wordY D) l i = 0
              then (1 : ℤ) else 0 := by
      intro C D hC hD
      unfold losses
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [count F G rfl hs.symm, count G F hs.symm rfl, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    have a := cF.binary_le hiF
    have b := cG.binary_le hiF
    simp only [support]
    rcases a.1 with a1 | a1 <;> rcases a.2 with a2 | a2 <;> rcases b.1 with b1 | b1 <;>
      rcases b.2 with b2 | b2 <;> simp [a1, a2, b1, b2]
  have total : ∀ v : Label × ℕ, ∑ i ∈ Finset.range (k + 1), (if v.2 = i then (1 : ℤ) else 0)
      = if v.2 ≤ k then 1 else 0 := by
    intro v
    rw [Finset.sum_ite_eq (Finset.range (k + 1)) v.2 fun _ => (1 : ℤ)]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  unfold heightB wordHeight
  rw [← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i hi => pt i (by have := Finset.mem_range.mp hi; omega),
    Finset.sum_sub_distrib, h1, h2]
  simp only [Finset.sum_pair hxw, Finset.sum_pair hyz, Finset.sum_add_distrib, total]

theorem IsLag.symm (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (hs : span F = span G)
    {q : ℕ} (h : IsLag hF hG q) : IsLag hG hF q :=
  ⟨hs ▸ h.lt_span, fun i hi => (h.agree i hi).symm, h.differ.symm⟩

/-- **The window and the heights of the four edits**: what the cut at the lag gives at the four
sites. -/
theorem edit_heights (hcut : CutAtLagStatement) (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (h : cellSchur F = cellSchur G) {q : ℕ} (hq : IsLag hF hG q)
    {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z) (h1 : losses F G = {x, w})
    (h2 : losses G F = {y, z}) (hxy : x.2 ≤ y.2) (hyz' : y.2 ≤ z.2) (hzw : z.2 ≤ w.2) :
    0 < q ∧ q < span F ∧ q ≤ x.2 ∧ w.2 ≤ span F - q ∧
    heightB F (span F - q) = 1 ∧ heightB G (span F - q) = 1 ∧
    heightB F (q - 1) = 1 ∧ heightB G (q - 1) = 1 ∧
    (∀ k, q ≤ k → k < x.2 → 2 ≤ heightB G k) ∧
    (∀ k, w.2 ≤ k → k < span F - q → 2 ≤ heightB F k) ∧
    (∀ k, q ≤ k → k < y.2 → 2 ≤ heightB F k) ∧
    (∀ k, z.2 ≤ k → k < span F - q → 2 ≤ heightB G k) := by
  have hs : span F = span G := (coequal_invariants hF hG h).1
  have cF := closedWord_wordX_wordY hF
  have cG : ClosedWord (span F) (wordX G) (wordY G) := hs ▸ closedWord_wordX_wordY hG
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun h0 => hq.differ ?_
    rw [h0, uA_zero, uA_zero]
  have hqN := hq.lt_span
  have mem : ∀ {C D : Diagram} {v : Label × ℕ}, v ∈ losses C D →
      v.2 ≤ span C ∧ support (wordX C) (wordY C) v.1 v.2 = 1 ∧
        support (wordX D) (wordY D) v.1 v.2 = 0 := by
    intro C D v hv
    unfold losses at hv
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv
    exact ⟨by omega, hv.2⟩
  have mx := mem (h1 ▸ Finset.mem_insert_self x {w} : x ∈ losses F G)
  have mw := mem (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w) : w ∈ losses F G)
  have my := mem (h2 ▸ Finset.mem_insert_self y {z} : y ∈ losses G F)
  have mz := mem (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z) : z ∈ losses G F)
  have supp_agree : ∀ (C D : Diagram) (l : Label) (i : ℕ),
      wordX D i = wordX C i ∧ wordY D i = wordY C i →
      support (wordX D) (wordY D) l i = support (wordX C) (wordY C) l i := by
    intro C D l i e
    cases l <;> simp only [support, e.1, e.2]
  -- the lower end of the window
  have qx : q ≤ x.2 := by
    by_contra hc
    have := supp_agree F G x.1 x.2 (word_eq_of_lt_lag hF hG hs hq (by omega))
    omega
  -- the upper end, through the turned pair
  have hr := hq.rotate hF hG h
  have hsr : span (rotate F) = span (rotate G) := by rw [span_rotate, span_rotate, hs]
  have upper : ∀ i, span F - q < i → i ≤ span F →
      wordX G i = wordX F i ∧ wordY G i = wordY F i := by
    intro i hi hiN
    have hk : span F - i < q := by omega
    have e := word_eq_of_lt_lag (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hG) hsr hr hk
    have hkN : span F - i ≤ span F := Nat.sub_le _ _
    have hkG : span F - i ≤ span G := by omega
    have back : span F - (span F - i) = i := by omega
    rw [wordX_turn hF hkN, wordY_turn hF hkN, wordX_turn hG hkG, wordY_turn hG hkG, ← hs,
      back] at e
    exact ⟨e.2, e.1⟩
  have wL : w.2 ≤ span F - q := by
    by_contra hc
    have := supp_agree F G w.1 w.2 (upper w.2 (by omega) mw.1)
    omega
  -- the two cuts
  have cut0 : wordHeight (wordX F) (wordY F) (q - 1) = 1 := hcut F G hF hG h q hq
  have cut1 : wordHeight (wordX F) (wordY F) (span F - q) = 1 := by
    have := hcut _ _ (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hG)
      (by rw [cellSchur_rotate, cellSchur_rotate, h]) q hr
    rw [heightB_rotate hF (by omega), show span F - 1 - (q - 1) = span F - q by omega] at this
    exact this
  -- height at least two between the window and the edits
  have low : ∀ k, q ≤ k → k < x.2 → 2 ≤ heightB F k := by
    intro k hqk hkx
    refine two_le_heightB hF hG hs hq hqk (by omega) fun i hi => ?_
    have hiN : i ≤ span F := by omega
    by_contra hne
    have : (Label.X, i) ∈ losses F G ∨ (Label.Y, i) ∈ losses F G ∨
        (Label.X, i) ∈ losses G F ∨ (Label.Y, i) ∈ losses G F := by
      by_contra hn
      simp only [not_or] at hn
      refine hne (word_eq_of_no_loss hF hG hs hiN fun l => ?_)
      cases l
      exacts [⟨hn.1, hn.2.2.1⟩, ⟨hn.2.1, hn.2.2.2⟩]
    rw [h1, h2] at this
    have pos : ∀ v ∈ ({x, w} : Finset (Label × ℕ)) ∪ {y, z}, x.2 ≤ v.2 := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (rfl | rfl) | (rfl | rfl) <;> omega
    have key : ∃ v ∈ ({x, w} : Finset (Label × ℕ)) ∪ {y, z}, v.2 = i := by
      rcases this with hm | hm | hm | hm
      exacts [⟨_, Finset.mem_union_left _ hm, rfl⟩, ⟨_, Finset.mem_union_left _ hm, rfl⟩,
        ⟨_, Finset.mem_union_right _ hm, rfl⟩, ⟨_, Finset.mem_union_right _ hm, rfl⟩]
    obtain ⟨v, hv, e⟩ := key
    have := pos v hv
    omega
  have high : ∀ k, w.2 ≤ k → k < span F - q → 2 ≤ heightB F k := by
    intro k hwk hkL
    have hkN : k < span F := by omega
    have agree : ∀ i ≤ span F - 1 - k, wordX (rotate G) i = wordX (rotate F) i ∧
        wordY (rotate G) i = wordY (rotate F) i := by
      intro i hi
      have hiN : i ≤ span F := by omega
      have hiG : i ≤ span G := by omega
      have e : wordX G (span F - i) = wordX F (span F - i) ∧
          wordY G (span F - i) = wordY F (span F - i) := by
        by_cases hq' : span F - q < span F - i
        · exact upper _ hq' (Nat.sub_le _ _)
        have hwi : w.2 < span F - i := by omega
        refine word_eq_of_no_loss hF hG hs (Nat.sub_le _ _) fun l => ?_
        rw [h1, h2]
        constructor <;> intro hm <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;>
          rcases hm with e | e <;> have := congrArg Prod.snd e <;> simp only at this <;> omega
      rw [wordX_turn hF hiN, wordY_turn hF hiN, wordX_turn hG hiG, wordY_turn hG hiG, ← hs]
      exact ⟨e.2, e.1⟩
    have := two_le_heightB (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hG) hsr hr
      (k := span F - 1 - k) (by omega) (by rw [span_rotate]; omega) agree
    rwa [heightB_rotate hF (by omega), show span F - 1 - (span F - 1 - k) = k by omega] at this
  have diff := fun k (hk : k < span F) =>
    heightB_sub_of_losses hF hG hs hxw hyz h1 h2 hk
  have posF : ∀ k < span F, 0 < heightB F k := cF.height_pos
  have posG : ∀ k < span F, 0 < heightB G k := cG.height_pos
  have lowG : ∀ k, q ≤ k → k < x.2 → 2 ≤ heightB G k := by
    intro k hqk hkx
    have := diff k (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)] at this
    have := low k hqk hkx
    omega
  have cut0G : wordHeight (wordX G) (wordY G) (q - 1) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) cut0
    have := Finset.mem_range.mp hi
    have e := word_eq_of_lt_lag hF hG hs hq (show i < q by omega)
    rw [e.1, e.2]
  have cut1G : wordHeight (wordX G) (wordY G) (span F - q) = 1 := by
    have := diff (span F - q) (by omega)
    rw [ite_eq_left (by omega), ite_eq_left wL, ite_eq_left (by omega),
      ite_eq_left (by omega)] at this
    change heightB G (span F - q) = 1
    have h' : heightB F (span F - q) = 1 := cut1
    omega
  refine ⟨hq0, hqN, qx, wL, cut1, cut1G, cut0, cut0G, lowG, high, fun k hqk hky => ?_,
    fun k hzk hkL => ?_⟩
  · by_cases hxk : x.2 ≤ k
    · have d := diff k (by omega)
      rw [ite_eq_left hxk, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)] at d
      have := posG k (by omega)
      omega
    · exact low k hqk (by omega)
  · have d := diff k (by omega)
    by_cases hwk : w.2 ≤ k
    · rw [ite_eq_left (by omega), ite_eq_left hwk, ite_eq_left (by omega),
        ite_eq_left hzk] at d
      have := high k hwk hkL
      omega
    · rw [ite_eq_left (by omega), ite_eq_right hwk, ite_eq_left (by omega),
        ite_eq_left hzk] at d
      have := posF k (by omega)
      omega

/-- **The four edited words are closed** (`eq:four-edits`). -/
theorem closedWord_four_edits (hcut : CutAtLagStatement) (hF : IsConnectedSkew F)
    (hG : IsConnectedSkew G) (h : cellSchur F = cellSchur G) {q : ℕ} (hq : IsLag hF hG q)
    {x w y z : Label × ℕ} (hxw : x ≠ w) (hyz : y ≠ z) (h1 : losses F G = {x, w})
    (h2 : losses G F = {y, z}) (hxy : x.2 ≤ y.2) (hyz' : y.2 ≤ z.2) (hzw : z.2 ≤ w.2) :
    q ≤ x.2 ∧ w.2 ≤ span F - q ∧
    ClosedWord (span F - q) (removeX (wordX F) w.1 w.2) (removeY (wordY F) w.1 w.2) ∧
    ClosedWord (span F - q) (addX (wordX G) x.1 x.2 q) (addY (wordY G) x.1 x.2 q) ∧
    ClosedWord (span F - q) (removeX (wordX G) z.1 z.2) (removeY (wordY G) z.1 z.2) ∧
    ClosedWord (span F - q) (addX (wordX F) y.1 y.2 q) (addY (wordY F) y.1 y.2 q) := by
  obtain ⟨hq0, hqN, qx, wL, cut1, cut1G, cut0, cut0G, lowG, high, highF, highG⟩ :=
    edit_heights hcut hF hG h hq hxw hyz h1 h2 hxy hyz' hzw
  have hs : span F = span G := (coequal_invariants hF hG h).1
  have cF := closedWord_wordX_wordY hF
  have cG : ClosedWord (span F) (wordX G) (wordY G) := hs ▸ closedWord_wordX_wordY hG
  have bit : ∀ {C D : Diagram} {v : Label × ℕ}, v ∈ losses C D →
      support (wordX C) (wordY C) v.1 v.2 = 1 ∧ support (wordX D) (wordY D) v.1 v.2 = 0 :=
    fun hv => (mem_losses.mp hv).2
  have mx := bit (h1 ▸ Finset.mem_insert_self x {w} : x ∈ losses F G)
  have mw := bit (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w) : w ∈ losses F G)
  have my := bit (h2 ▸ Finset.mem_insert_self y {z} : y ∈ losses G F)
  have mz := bit (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z) : z ∈ losses G F)
  have zL : z.2 ≤ span F - q := hzw.trans wL
  refine ⟨qx, wL, ?_, ?_, ?_, ?_⟩
  · exact closedWord_remove cF (by omega) wL (by omega) mw.1 cut1 high
  · exact closedWord_add cG hq0 qx (by omega) mx.2 cut0G lowG
  · exact closedWord_remove cG (by omega) zL (by omega) mz.1 cut1G highG
  · exact closedWord_add cF hq0 (qx.trans hxy) (by omega) my.2 cut0 highF

end SkewExistenceAyb.Induction
