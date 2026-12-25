/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the signed height transport adapts
-- NoDropInitialCutOfUnion.initial_cut_of_translated_tail to an actual item closing.
import SkewExistenceAyb.OneShort.NoDropReducedHeads

/-! The first physical closing beyond the paid reduced overlap. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Offsets
  SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- A genuine item crossing the initial head cannot have translated letters all the way
through its real closing. This uses positivity at the translated closing. -/
theorem reduced_crossing_translation_impossible {A : Diagram} {N Q c a z : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N)
    (head : IsCut A (Q + c)) (item : IsPositiveItem (wordX A) (wordY A) a z)
    (ac : a ≤ c) (cz : c < z) (fit : Q + z < N)
    (translated : ∀ k, c < k → k ≤ z → wordX A (Q + k) = wordX A k ∧
      wordY A (Q + k) = wordY A k) : False := by
  have heights : ∀ k, c ≤ k → k ≤ z →
      heightB A (Q + k) + heightB A c = heightB A k + 1 := by
    intro k ck
    induction k, ck using Nat.le_induction with
    | base =>
      intro _
      rw [head.2]
      ring
    | succ k ck ih =>
      intro kz
      have words := translated (k + 1) (by omega) kz
      rw [← Nat.add_assoc] at words
      have prev := ih (by omega)
      change wordHeight (wordX A) (wordY A) (Q + (k + 1)) + heightB A c =
        wordHeight (wordX A) (wordY A) (k + 1) + 1
      rw [show Q + (k + 1) = Q + k + 1 by omega, wordHeight_succ, wordHeight_succ,
        words.1, words.2]
      change wordHeight (wordX A) (wordY A) (Q + k) + heightB A c =
        wordHeight (wordX A) (wordY A) k + 1 at prev
      omega
  have hc := item.above c ac cz
  have hz := item.ret
  have positive : 0 < heightB A (Q + z) :=
    (closedWord_wordX_wordY hA).height_pos _ (by rw [spanA]; exact fit)
  have balance := heights z (by omega) le_rfl
  change wordHeight (wordX A) (wordY A) c > 1 at hc
  change wordHeight (wordX A) (wordY A) z = 1 at hz
  change wordHeight (wordX A) (wordY A) (Q + z) +
    wordHeight (wordX A) (wordY A) c = wordHeight (wordX A) (wordY A) z + 1 at balance
  change 0 < wordHeight (wordX A) (wordY A) (Q + z) at positive
  omega

/-- A true stopped word with the checked low input and actual post-head letters
transfers every item opened before b through its real closing. -/
theorem reduced_stopped_word_closes_openings {A W : Diagram} {N Q c b e : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N)
    (hW : IsConnectedSkew W) (spanW : span W = e + 1)
    (bW : b ≤ e + 1) (Wfit : e + 1 < N)
    (input : ∀ k < b, uA hW k = uA hA k)
    (post : ∀ k, c < k → k ≤ e →
      wordX W k = wordX A (Q + k) ∧ wordY W k = wordY A (Q + k))
    {a z : ℕ} (item : IsPositiveItem (wordX A) (wordY A) a z) (ab : a < b) :
    z ≤ e ∧ ∀ k, c < k → k ≤ z →
      wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k := by
  obtain ⟨_, zW, words⟩ :=
    (Slab.items_of_strip hA spanA hW spanW Wfit bW input ab).1 item
  refine ⟨by omega, ?_⟩
  intro k ck kz
  exact ⟨(post k ck (by omega)).1.symm.trans (words k kz).1,
    (post k ck (by omega)).2.symm.trans (words k kz).2⟩

/-- Real low inputs and post-head letters force the initial cut; a putative crossing
item would have to close within the true stopped word, where height transport contradicts
positivity. -/
theorem reduced_stopped_word_initial_cut {A W : Diagram} {N Q c b e : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N) (_Q0 : 0 < Q)
    (cb : c < b) (bW : b ≤ e + 1) (Wfit : e + 1 < N)
    (head : IsCut A (Q + c)) (stopFit : Q + e < N)
    (hW : IsConnectedSkew W) (spanW : span W = e + 1)
    (input : ∀ k < b, uA hW k = uA hA k)
    (post : ∀ k, c < k → k ≤ e →
      wordX W k = wordX A (Q + k) ∧ wordY W k = wordY A (Q + k)) :
    IsCut A c := by
  by_contra notCut
  have cpos : 0 < c := by
    by_contra bad
    have cz : c = 0 := by omega
    apply notCut
    rw [cz]
    exact ⟨by rw [spanA]; omega, (closedWord_wordX_wordY hA).height_first⟩
  obtain ⟨a, z, ac, cz, item, _⟩ := exists_covering_item hA (u := c) (v := c + 1)
    cpos (by omega) (by rw [spanA]; omega) (by
      intro k hk hk'
      have : k = c := by omega
      simpa [this] using notCut)
  have piece := reduced_stopped_word_closes_openings hA spanA hW spanW bW Wfit input post item
    (by omega)
  exact reduced_crossing_translation_impossible hA spanA head item ac (by omega) (by omega)
    piece.2

/-- A genuine stopped union and its paid initial inputs produce a complete natural
head. The stop is the first actual prefix cut, clipped at the real union stop. -/
theorem reduced_stopped_word_natural_head {A W : Diagram} {N Q c b e : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N) (Q0 : 0 < Q)
    (_b0 : 0 < b) (cb : c < b) (bW : b ≤ e + 1) (Wfit : e + 1 < N)
    (before : IsCut A (Q - 1)) (head : IsCut A (Q + c)) (stopFit : Q + e < N)
    (contained : Caps.labels A Q c ⊆ Caps.labels A 0 c)
    (hW : IsConnectedSkew W) (spanW : span W = e + 1)
    (input : ∀ k < b, uA hW k = uA hA k)
    (post : ∀ k, c < k → k ≤ e →
      wordX W k = wordX A (Q + k) ∧ wordY W k = wordY A (Q + k)) :
    NaturalHead A N Q c b := by
  have initial := reduced_stopped_word_initial_cut hA spanA Q0 cb bW Wfit head stopFit
    hW spanW input post
  obtain ⟨L, bL, LN, cutL, P, pA, pW, flat⟩ :=
    Slab.strip_agree hA spanA hW spanW Wfit bW input
  let L' := min L (e + 1)
  have bL' : b ≤ L' := (Nat.le_min).2 ⟨bL, bW⟩
  have pre : ∀ k < L', wordX W k = wordX A k ∧ wordY W k = wordY A k := by
    intro k hk
    have kL : k < L := by dsimp [L'] at hk; omega
    have ke : k < e + 1 := by dsimp [L'] at hk; omega
    exact ⟨(pW k ke).1.symm.trans (pA k kL).1,
      (pW k ke).2.symm.trans (pA k kL).2⟩
  have cut : IsCut A (L' - 1) := by
    refine ⟨by rw [spanA]; dsimp [L']; omega, ?_⟩
    by_cases left : L ≤ e + 1
    · have eq : L' = L := Nat.min_eq_left left
      simpa only [eq] using cutL
    · have eq : L' = e + 1 := Nat.min_eq_right (by omega)
      have eL : e < L' := by rw [eq]; omega
      have height : heightB A e = heightB W e := by
        unfold heightB wordHeight
        refine Finset.sum_congr rfl fun k hk => ?_
        have ke : k ≤ e := by have := Finset.mem_range.mp hk; omega
        have w := pre k (by omega)
        rw [w.1, w.2]
      rw [eq, Nat.add_sub_cancel, height]
      have pred := (closedWord_wordX_wordY hW).height_pred
      simpa only [heightB, spanW, Nat.add_sub_cancel] using pred
  have fit : Q + L' ≤ N := by dsimp [L']; omega
  have translated : ∀ k, c < k → k < L' →
      wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k := by
    intro k ck kL
    have ke : k ≤ e := by dsimp [L'] at kL; omega
    exact ⟨(post k ck ke).1.symm.trans (pre k kL).1,
      (post k ck ke).2.symm.trans (pre k kL).2⟩
  refine ⟨before.2, head.2, initial.2, contained, L', by omega, bL', fit, cut,
    translated, ?_⟩
  intro a z item ab
  by_contra bad
  have above := item.above (L' - 1) (by omega) (by omega)
  have eq := cut.2
  change wordHeight (wordX A) (wordY A) (L' - 1) = 1 at eq
  omega

/-- The two heads are constructed from the same physical stopped union, on their
own initial and translated words, without assuming either initial cut. -/
theorem reduced_union_natural_heads {F B : Diagram} {N m Q c b : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (b - 1)) (b0 : 0 < b) (cb : c < b)
    (U : ReducedHeadUnion h Q c b) :
    NaturalHead F N Q c b ∧ NaturalHead B N Q c b := by
  obtain ⟨e, W, hW, eb, eQ, beforeF, beforeB, headF, headB, cutF, cutB,
    maskF, maskB, Wspan, inputF, inputB, post⟩ := U
  have Q0 := S.Q0
  have room := S.room
  have sp := S.span
  have bW : b ≤ e + 1 := by omega
  have Wfit : e + 1 < N := by omega
  have stopFit : Q + e < N := h.span_left ▸ cutF.1
  exact ⟨reduced_stopped_word_natural_head h.left h.span_left Q0 b0 cb bW Wfit
      beforeF headF stopFit maskF hW Wspan inputF (fun k ck ke => (post k ck ke).1),
    reduced_stopped_word_natural_head h.right h.span_right Q0 b0 cb bW Wfit
      beforeB headB stopFit maskB hW Wspan inputB (fun k ck ke => (post k ck ke).2)⟩

/-- The four genuine natural heads are built on the same selected raw lists and growth,
without the CaseA branch or an assumed initial cut. -/
theorem selected_reduced_four_natural_heads_with_fields {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (∃ C : Carrier HField d, C.m = m ∧ C.H = m - n ∧ C.c = c ∧
        C.X = X' ∧ C.Y = Y' ∧ ∀ i : ℤ, G i = C.g i) ∧
      b ∣ Q ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        2 * b ≤ Q ∧ NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
        NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, carrier, bQ, chain, projected,
    reduced, full⟩ :=
    selected_reduced_direct_and_turned_with_fields FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, low, h0, h1, norm, TL, carrier, bQ, projected,
    ?_, full⟩
  intro small
  obtain ⟨SL, growth, half, Ψ, S, headF, headB, direct, turned, UF, UR⟩ := reduced small
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have db : d ≤ b := Nat.le_of_dvd b0 SL.dvd
  have cb : c < b := by have := SL.step; omega
  have heads := reduced_union_natural_heads S b0 cb UF
  obtain ⟨e, W, hW, eb, eQ, beforeRB, beforeRF, rotHeadB, rotHeadF, cutRB, cutRF,
    maskRB, maskRF, Wspan, inputRB, inputRF, post⟩ := UR
  have Q0 := S.Q0
  have room := S.room
  have bW : b ≤ e + 1 := by omega
  have Wfit : e + 1 < m + c := by omega
  have stopFit : Q + e < m + c := h.rot.swap.span_left ▸ cutRB.1
  have rotB := reduced_stopped_word_natural_head h.rot.swap.left h.rot.swap.span_left Q0 b0 cb bW Wfit
    beforeRB rotHeadB stopFit maskRB hW Wspan inputRB (fun k ck ke => (post k ck ke).1)
  have rotF := reduced_stopped_word_natural_head h.rot.swap.right h.rot.swap.span_right Q0 b0 cb bW Wfit
    beforeRF rotHeadF stopFit maskRF hW Wspan inputRF (fun k ck ke => (post k ck ke).2)
  exact ⟨SL, growth, half, heads.1, heads.2, rotF, rotB⟩

/-- The original four-head contract is projected from the same selected witness. -/
theorem selected_reduced_four_natural_heads {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      b ∣ Q ∧
      (∀ E : ℕ, AddSubgroup.closure
        (insert (Q : ℤ) (projectedExponents (substXY φ X') m Q)) =
          AddSubgroup.zmultiples (E : ℤ) → b ∣ E) ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        2 * b ≤ Q ∧ NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
        NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, _, _, _, _, TL, _, bQ, projected, reduced, _⟩ :=
    selected_reduced_four_natural_heads_with_fields FM OB pair c0 nm lose data interior gcd
  exact ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, reduced⟩

/-- In the same zero-displacement physical list, a real item opening before b and
reaching b closes at a fitted distance at most `b+c` from its opening. -/
theorem reduced_zero_displacement_reaching_piece {F B : Diagram} {m Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B (m + c)} {Fu : ℕ → ZMod b → HField}
    (SL : ShorterLists h 0 b c d Fu) (growth : OffsetGrowth Fu 0 d b)
    (bQ : b ∣ Q) (small : b < Q)
    {a z : ℕ} (item : IsPositiveItem (wordX F) (wordY F) a z)
    (zN : z < m + c) (ab : a < b) (bz : b ≤ z) :
    b ≤ z ∧ z ≤ a + b + c ∧ z < 2 * b + c ∧ z - a < Q := by
  have width := reduced_zero_displacement_opening_width SL growth bQ small item zN ab
  have az := item.lt
  omega

end SkewExistenceAyb.OneShort
