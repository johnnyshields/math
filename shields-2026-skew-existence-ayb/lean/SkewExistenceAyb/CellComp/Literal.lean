/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Caps.Ends
import SkewExistenceAyb.CellsSec.Periods

/-!
# The literal end piece as a marked inner

The case `P = Z` of `lem:narrow-reference` (`sec:cells`).  The weak head of `F` at `t` is placed
between two copies of `P[c + 1, t - 1]`, with the two end fragments of `P` retained.  The word so
obtained is connected, of span `2 t + c`, and varies in at most two labeled positions modulo `t`,
so `lem:two-positions` gives a proper chart at `t` whose inner is `P` (`literal_inner`).
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers
  SkewExistenceAyb.Caps

variable {F G : Diagram} {N t c : ℕ}

private def labelOf (β : Bool) : Label := if β = true then .Y else .X

private def isY : Label → Bool
  | .X => false
  | .Y => true

private theorem labelOf_isY (ℓ : Label) : labelOf (isY ℓ) = ℓ := by
  cases ℓ <;> rfl

/-- A label of a fragment is an occupied support. -/
private theorem mem_labels_iff {A : Diagram} (hA : IsConnectedSkew A) {p i : ℕ} (ℓ : Label)
    (hi : i ≤ c) (hp : p + i ≤ span A) :
    (i, isY ℓ) ∈ labels A p c ↔ support (wordX A) (wordY A) ℓ (p + i) = 1 := by
  have lt : p + i < span A + 1 := by omega
  cases ℓ
  · change (i, false) ∈ labels A p c ↔ 1 - wordX A (p + i) = 1
    rw [mem_labels_false]
    have : p + i ∈ boundaryX A ↔ wordX A (p + i) = 1 := by
      simp only [boundaryX, mem_filter, mem_range, lt, true_and]
    rcases CellsSec.support_binary hA .X hp with e | e
    all_goals
      change 1 - wordX A (p + i) = _ at e
      rw [this]
      omega
  · change (i, true) ∈ labels A p c ↔ wordY A (p + i) = 1
    rw [mem_labels_true]
    simp only [boundaryY, mem_filter, mem_range, lt, true_and, hi]

private theorem height_sum {A : Diagram} {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ range (c + 1), (wordY A (p + i) - wordX A (p + i))
      = heightB A (p + c) - heightB A (p - 1) := by
  unfold heightB SkewRestorationClock.Words.wordHeight
  rw [show p - 1 + 1 = p by omega, show p + c + 1 = p + (c + 1) by omega,
    sum_range_add (fun i => wordY A i - wordX A i) p (c + 1), add_sub_cancel_left]

private theorem card_labels_words {A : Diagram} (hA : IsConnectedSkew A) {p : ℕ}
    (hp : p + c ≤ span A) :
    ((labels A p c).card : ℤ)
      = (c + 1) + ∑ i ∈ range (c + 1), (wordY A (p + i) - wordX A (p + i)) := by
  rw [card_labels]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have lt : p + i < span A + 1 := by omega
  have cw := closedWord_wordX_wordY hA
  have bX : wordX A (p + i) = 0 ∨ wordX A (p + i) = 1 := (cw.binary_le (by omega)).1
  have bY : wordY A (p + i) = 0 ∨ wordY A (p + i) = 1 := (cw.binary_le (by omega)).2
  have eY : (if p + i ∈ boundaryY A then (1 : ℤ) else 0) = wordY A (p + i) := by
    simp only [boundaryY, mem_filter, mem_range, lt, true_and]
    rcases bY with e | e <;> simp [e]
  have eX : (if p + i ∈ boundaryX A then (1 : ℤ) else 0) = wordX A (p + i) := by
    simp only [boundaryX, mem_filter, mem_range, lt, true_and]
    rcases bX with e | e <;> simp [e]
  rw [eY, eX]

/-- The counts at a natural head: the union of the two heads has two more labels than their
intersection, and the height of `F` at `c` is one. -/
theorem head_counts (E : EndData F G N t c)
    (union : labels F t c ∪ labels G t c = labels F 0 c) :
    (labels F 0 c).card = (labels F t c ∩ labels G t c).card + 2 ∧ heightB F c = 1 := by
  have h := E.pair
  have sF : span F = N := h.span_left
  have sG : span G = N := h.span_right
  have room := E.room
  have ct := E.width
  have H := E.heads
  have cardF : (labels F t c).card = c + 1 := by
    have := card_labels_words (c := c) h.left (p := t) (by omega)
    rw [height_sum H.pos, H.cut_afterF, H.cut_beforeF] at this
    omega
  have cardG : (labels G t c).card = c + 1 := by
    have := card_labels_words (c := c) h.right (p := t) (by omega)
    rw [height_sum H.pos, H.cut_afterG, H.cut_beforeG] at this
    omega
  have gain1 : (labels G t c \ labels F t c).card = 1 := by
    rw [← sum_gain]
    exact E.one
  have a := card_sdiff_add_card_inter (labels G t c) (labels F t c)
  have b := card_union_add_card_inter (labels F t c) (labels G t c)
  rw [inter_comm] at a
  rw [union] at b
  refine ⟨by omega, ?_⟩
  have z := card_labels_words (c := c) h.left (p := 0) (by omega)
  have e : ∑ i ∈ range (c + 1), (wordY F (0 + i) - wordX F (0 + i)) = heightB F c := by
    unfold heightB SkewRestorationClock.Words.wordHeight
    simp only [Nat.zero_add]
  rw [e] at z
  omega

/-- The word of the marked inner: `P` below `t`, the head of `F` on `[t, t + c]`, and `P` shifted
by `t` above. -/
private noncomputable def innerWord (F P : Diagram) (t c : ℕ) (ℓ : Label) (k : ℕ) : ℤ :=
  if k < t then word (wordX P) (wordY P) ℓ k
  else if k ≤ t + c then word (wordX F) (wordY F) ℓ k
  else word (wordX P) (wordY P) ℓ (k - t)

/-- **`lem:narrow-reference`, the literal inner.**  The end piece `P` of `lem:cap-input` is the
inner of a proper chart at `t` on the word of span `2 t + c` carrying the head of `F` between two
copies of `P[c + 1, t - 1]`. -/
theorem inner_of_fragments (E : EndData F G N t c) (t2 : 2 ≤ t) {P : Diagram}
    (hP : IsConnectedSkew P) (cap : Cap F P t c)
    (final : labels P t c = labels F t c ∩ labels G t c)
    (union : labels F t c ∪ labels G t c = labels F 0 c) :
    ∃ (L : Diagram) (χ : Chart), IsConnectedSkew L ∧ span L = 2 * t + c ∧ χ.IsProperLegal ∧
      χ.IsChartOf L ∧ χ.period = t ∧ span χ.ω.E = t + c ∧
      ∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k := by
  have h := E.pair
  have sF : span F = N := h.span_left
  have room := E.room
  have ct := E.width
  have H := E.heads
  have sP : span P = t + c := cap.span_P
  obtain ⟨counts, hFc⟩ := head_counts E union
  have cwF := closedWord_wordX_wordY h.left
  have cwP := closedWord_wordX_wordY hP
  set X : ℕ → ℤ := innerWord F P t c .X with hX
  set Y : ℕ → ℤ := innerWord F P t c .Y with hY
  have wd : ∀ ℓ k, word X Y ℓ k = innerWord F P t c ℓ k := by
    intro ℓ k
    cases ℓ <;> rfl
  -- up to `t + c` the word is that of `F`
  have low : ∀ k ≤ t + c, X k = wordX F k ∧ Y k = wordY F k := by
    intro k hk
    by_cases kt : k < t
    · simp only [hX, hY, innerWord, ite_eq_left kt, word]
      exact cap.agree k kt
    · simp only [hX, hY, innerWord, ite_eq_right kt, ite_eq_left hk, word, and_self]
  have high : ∀ k, t + c < k → X k = wordX P (k - t) ∧ Y k = wordY P (k - t) := by
    intro k hk
    simp only [hX, hY, innerWord, ite_eq_right (show ¬ k < t by omega),
      ite_eq_right (show ¬ k ≤ t + c by omega), word, and_self]
  have hlow : ∀ k ≤ t + c, SkewRestorationClock.Words.wordHeight X Y k = heightB F k := by
    intro k hk
    unfold heightB SkewRestorationClock.Words.wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [(low i (by omega)).1, (low i (by omega)).2]
  have PF : ∀ k < t, heightB P k = heightB F k := by
    intro k hk
    unfold heightB SkewRestorationClock.Words.wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [(cap.agree i (by omega)).1, (cap.agree i (by omega)).2]
  have hhigh : ∀ m ≤ t,
      SkewRestorationClock.Words.wordHeight X Y (t + c + m) = heightB P (c + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [add_zero, add_zero, hlow _ le_rfl, H.cut_afterF, PF c ct, hFc]
    | succ m ih =>
      intro hm
      have s : ∀ (X' Y' : ℕ → ℤ) (n : ℕ),
          SkewRestorationClock.Words.wordHeight X' Y' (n + 1)
            = SkewRestorationClock.Words.wordHeight X' Y' n + (Y' (n + 1) - X' (n + 1)) := by
        intro X' Y' n
        unfold SkewRestorationClock.Words.wordHeight
        rw [sum_range_succ]
      have e := high (t + c + m + 1) (by omega)
      rw [show t + c + (m + 1) = t + c + m + 1 by omega, s X Y, ih (by omega), e.1, e.2,
        show t + c + m + 1 - t = c + m + 1 by omega, show c + (m + 1) = c + m + 1 by omega]
      unfold heightB
      rw [s (wordX P) (wordY P)]
  have closed : ClosedWord (2 * t + c) X Y := by
    refine ⟨by omega, ?_, ?_, fun k k1 kN => ?_, fun k kN => ?_, ?_⟩
    · rw [(low 0 (by omega)).1, (low 0 (by omega)).2]
      exact cwF.cap_zero
    · rw [(high _ (by omega)).1, (high _ (by omega)).2,
        show 2 * t + c - t = span P by omega]
      exact cwP.cap_span
    · by_cases hk : k ≤ t + c
      · rw [(low k hk).1, (low k hk).2]
        exact cwF.binary_le (by omega)
      · rw [(high k (by omega)).1, (high k (by omega)).2]
        exact cwP.binary_le (by omega)
    · by_cases hk : k ≤ t + c
      · rw [hlow k hk]
        exact cwF.height_pos k (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, k = t + c + m := ⟨k - (t + c), by omega⟩
        rw [hhigh m (by omega)]
        exact cwP.height_pos _ (by omega)
    · rw [show 2 * t + c = t + c + t by omega, hhigh t le_rfl,
        show c + t = span P by omega]
      exact cwP.height_span
  obtain ⟨L, hL, sL, wL, -⟩ := exists_connectedSkew_of_closedWord closed
  -- the labeled positions which vary
  have initial : labels P 0 c = labels F 0 c :=
    labels_of_agree (t := t) (by omega) (by omega) ct fun k hk => cap.agree k hk
  have vary : diagramVariesSet L t ⊆
      (labels F 0 c \ (labels F t c ∩ labels G t c)).image fun q => (labelOf q.2, q.1) := by
    rintro ⟨ℓ, r⟩ hv
    obtain ⟨rt, i, hi, j, hj, ir, jr, ne⟩ := mem_variesSet.mp hv
    dsimp only at rt ir jr ne
    rw [mem_range, sL] at hi hj
    by_contra notin
    refine ne ?_
    have const : ∀ i ≤ 2 * t + c, i % t = r →
        word (wordX L) (wordY L) ℓ i = word (wordX P) (wordY P) ℓ r := by
      intro i hi ir
      have e : word (wordX L) (wordY L) ℓ i = innerWord F P t c ℓ i := by
        rw [← wd]
        cases ℓ
        · exact (wL i hi).1
        · exact (wL i hi).2
      have dm := Nat.div_add_mod i t
      rw [ir] at dm
      have q2 : i / t < 3 := Nat.div_lt_of_lt_mul (by omega)
      -- where the label is constant on the three visits
      have same : r ≤ c →
          word (wordX F) (wordY F) ℓ (t + r) = word (wordX P) (wordY P) ℓ r ∧
            word (wordX P) (wordY P) ℓ (t + r) = word (wordX P) (wordY P) ℓ r := by
        intro rc
        have inj : ∀ (A B : Diagram) (a b : ℕ),
            support (wordX A) (wordY A) ℓ a = support (wordX B) (wordY B) ℓ b →
            word (wordX A) (wordY A) ℓ a = word (wordX B) (wordY B) ℓ b := by
          intro A B a b e
          cases ℓ
          · change 1 - wordX A a = 1 - wordX B b at e
            change wordX A a = wordX B b
            omega
          · exact e
        have m0 := mem_labels_iff (c := c) hP (p := 0) (i := r) ℓ rc (by omega)
        have mF := mem_labels_iff (c := c) h.left (p := t) (i := r) ℓ rc (by omega)
        have mP := mem_labels_iff (c := c) hP (p := t) (i := r) ℓ rc (by omega)
        rw [Nat.zero_add, initial] at m0
        rw [final, mem_inter] at mP
        have sub : (r, isY ℓ) ∈ labels F t c → (r, isY ℓ) ∈ labels F 0 c := fun m =>
          union ▸ mem_union_left _ m
        have out : (r, isY ℓ) ∈ labels F 0 c → (r, isY ℓ) ∈ labels F t c ∩ labels G t c := by
          intro m
          by_contra m'
          exact notin (mem_image.2 ⟨(r, isY ℓ), mem_sdiff.2 ⟨m, m'⟩, by rw [labelOf_isY]⟩)
        rw [mem_inter] at out
        have b0 := CellsSec.support_binary hP ℓ (i := r) (by omega)
        have bF := CellsSec.support_binary h.left ℓ (i := t + r) (by omega)
        have bP := CellsSec.support_binary hP ℓ (i := t + r) (by omega)
        have eqF : (support (wordX F) (wordY F) ℓ (t + r) = 1
            ↔ support (wordX P) (wordY P) ℓ r = 1) := by
          rw [← mF, ← m0]
          exact ⟨sub, fun m => (out m).1⟩
        have eqP : (support (wordX P) (wordY P) ℓ (t + r) = 1
            ↔ support (wordX P) (wordY P) ℓ r = 1) := by
          rw [← mP, ← m0]
          exact ⟨fun m => sub m.1, out⟩
        refine ⟨inj _ _ _ _ ?_, inj _ _ _ _ ?_⟩
        · rcases bF with a | a <;> rcases b0 with b | b <;> simp [a, b] at eqF ⊢
        · rcases bP with a | a <;> rcases b0 with b | b <;> simp [a, b] at eqP ⊢
      rw [e]
      unfold innerWord
      generalize i / t = q0 at dm q2
      obtain q | q | q : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by omega
      · rw [q, mul_zero, zero_add] at dm
        rw [← dm, ite_eq_left rt]
      · rw [q, mul_one] at dm
        rw [ite_eq_right (by omega)]
        by_cases rc : r ≤ c
        · rw [ite_eq_left (by omega), ← dm]
          exact (same rc).1
        · rw [ite_eq_right (by omega), show i - t = r by omega]
      · rw [q] at dm
        have rc : r ≤ c := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show i - t = t + r by omega]
        exact (same rc).2
    rw [const i (by omega) ir, const j (by omega) jr]
  have card2 : (diagramVariesSet L t).card ≤ 2 := by
    refine (card_le_card vary).trans (card_image_le.trans ?_)
    have : labels F t c ∩ labels G t c ⊆ labels F 0 c :=
      union ▸ inter_subset_left.trans subset_union_left
    have := card_sdiff_add_card_eq_card this
    omega
  obtain ⟨-, χ, hχ, hch, hper, hwid, -⟩ :=
    two_positions hL t2 (M := 2) le_rfl ct sL card2
  obtain ⟨-, hEs, -⟩ := chart_facts hL hχ hch (p := t) (M := 2) (w := c) hper hwid t2 le_rfl ct sL
  have inner := chart_inner_words hL hχ hch (p := t) (M := 2) (w := c) hper hwid t2 le_rfl ct sL
  refine ⟨L, χ, hL, sL, hχ, hch, hper, hEs, fun k hk => ?_⟩
  obtain ⟨hx, hy⟩ := inner k hk
  rw [hx, hy]
  by_cases kt : k < t
  · rw [innerSel_lt kt, innerSel_lt kt, (wL k (by omega)).1, (wL k (by omega)).2]
    simp only [hX, hY, innerWord, ite_eq_left kt, word, and_self]
  · rw [innerSel_ge (by omega), innerSel_ge (by omega), show (2 - 1) * t + k = t + k by omega,
      (wL (t + k) (by omega)).1, (wL (t + k) (by omega)).2, (high _ (by omega)).1,
      (high _ (by omega)).2, show t + k - t = k by omega]
    exact ⟨rfl, rfl⟩

/-- **The end pieces of `lem:cap-input` with the literal inner**: agreement of the inputs below
`b`, and `P` as the inner of a proper chart at `t`. -/
theorem literal_inner (E : EndData F G N t c) {b : ℕ} (b2 : 2 ≤ b) (cb : c < b) (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0) :
    ∃ (P Zs : Diagram) (D : CapData F G P Zs N t c),
      (∀ j < b, uA (isConnectedSkew_rotate D.right) j = uA D.left j) ∧
      ∃ (L : Diagram) (χ : Chart), IsConnectedSkew L ∧ span L = 2 * t + c ∧ χ.IsProperLegal ∧
        χ.IsChartOf L ∧ χ.period = t ∧ span χ.ω.E = t + c ∧
        ∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k := by
  obtain ⟨P, Zs, D, agree, final, -, inter, -⟩ := end_pieces E cb bt transverse
  obtain ⟨union, -⟩ := heads_union_inter E cb bt transverse response
  exact ⟨P, Zs, D, agree,
    inner_of_fragments E (b2.trans bt) D.left D.capF (final.trans inter.symm) union⟩

end SkewExistenceAyb.CellComp
