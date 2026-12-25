/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Caps.Ends

/-!
# An instance of the end pieces with heads of positive width

The word `F` of span `7` with inputs `{0, 4}` and tests `{5, 7}`, paired with its turn, has
`t = 2`, `c = 1`, `b = 2`, and satisfies every hypothesis of `end_pieces`, `heads_union_inter`
and `heads_reverse`.
-/

namespace SkewExistenceAyb.Caps.Witness

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers Finset

/-- The diagram `A` has span `7` and the words with inputs `ys` and tests `xs`. -/
structure Words (A : Diagram) (xs ys : Finset ℕ) : Prop where
  conn : IsConnectedSkew A
  span_eq : span A = 7
  bits : ∀ k ≤ 7, wordX A k = (if k ∈ xs then 1 else 0) ∧ wordY A k = if k ∈ ys then 1 else 0

theorem Words.boundary {A : Diagram} {xs ys : Finset ℕ} (h : Words A xs ys)
    (hx : xs ⊆ range 8) (hy : ys ⊆ range 8) : boundaryX A = xs ∧ boundaryY A = ys := by
  have key : ∀ (s : Finset ℕ), s ⊆ range 8 → ∀ w : ℕ → ℤ,
      (∀ k ≤ 7, w k = if k ∈ s then 1 else 0) → (range (7 + 1)).filter (fun k => w k = 1) = s := by
    intro s hs w hw
    ext k
    rw [mem_filter, mem_range]
    constructor
    · rintro ⟨hk, e⟩
      rw [hw k (by omega)] at e
      split_ifs at e with m
      · exact m
      · exact absurd e zero_ne_one
    · intro m
      have := mem_range.1 (hs m)
      exact ⟨this, by rw [hw k (by omega), ite_eq_left m]⟩
  unfold boundaryX boundaryY
  rw [h.span_eq]
  exact ⟨key xs hx _ fun k hk => (h.bits k hk).1, key ys hy _ fun k hk => (h.bits k hk).2⟩

theorem Words.rotate {A : Diagram} {xs ys xs' ys' : Finset ℕ} (h : Words A xs ys)
    (ex : ∀ k ≤ 7, (7 - k ∈ ys ↔ k ∈ xs')) (ey : ∀ k ≤ 7, (7 - k ∈ xs ↔ k ∈ ys')) :
    Words (SkewGluing.rotate A) xs' ys' where
  conn := isConnectedSkew_rotate h.conn
  span_eq := by rw [span_rotate, h.span_eq]
  bits k hk := by
    have hk' : k ≤ span A := by rw [h.span_eq]; exact hk
    rw [wordX_rotate h.conn hk', wordY_rotate h.conn hk', h.span_eq,
      (h.bits (7 - k) (by omega)).2, (h.bits (7 - k) (by omega)).1]
    exact ⟨by simp only [ex k hk], by simp only [ey k hk]⟩

theorem exists_word : ∃ F : Diagram, Words F {5, 7} {0, 4} := by
  have word : ClosedWord 7 (fun k => if k ∈ ({5, 7} : Finset ℕ) then 1 else 0)
      (fun k => if k ∈ ({0, 4} : Finset ℕ) then 1 else 0) := by
    refine ⟨by omega, by decide, by decide, fun k _ _ => ?_, fun k hk => ?_, by
      unfold wordHeight; decide⟩
    · constructor <;> split_ifs <;> simp
    · unfold wordHeight
      interval_cases k <;> decide
  obtain ⟨F, hF, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  exact ⟨F, hF, hs, hw⟩

/-- The heads of a word and its turn, in either order. -/
theorem heads {A B : Diagram} (hA : Words A {5, 7} {0, 4}) (hB : Words B {3, 7} {0, 2}) :
    Heads A B 2 1 ∧ Heads B A 2 1 := by
  have a := fun k (hk : k ≤ 7) => hA.bits k hk
  have b := fun k (hk : k ≤ 7) => hB.bits k hk
  have ha : ∀ k ≤ 3, heightB A k = 1 := fun k hk => by
    unfold heightB wordHeight
    rw [sum_congr rfl fun i hi => by
      rw [(a i (by rw [mem_range] at hi; omega)).1, (a i (by rw [mem_range] at hi; omega)).2]]
    interval_cases k <;> decide
  have hb : ∀ k, k = 1 ∨ k = 3 → heightB B k = 1 := fun k hk => by
    unfold heightB wordHeight
    rw [sum_congr rfl fun i hi => by
      rw [(b i (by rw [mem_range] at hi; omega)).1, (b i (by rw [mem_range] at hi; omega)).2]]
    rcases hk with rfl | rfl <;> decide
  have agree : ∀ k < 2, wordX A k = wordX B k ∧ wordY A k = wordY B k := fun k hk => by
    rw [(a k (by omega)).1, (a k (by omega)).2, (b k (by omega)).1, (b k (by omega)).2]
    interval_cases k <;> decide
  have inter : wordHeight (capX A B 2 1) (capY A B 2 1) 2 = 1 ∧
      wordHeight (capX B A 2 1) (capY B A 2 1) 2 = 1 := by
    constructor <;>
    · simp only [wordHeight, capX, capY, sum_range_succ, sum_range_zero, (a 0 (by omega)).1,
        (a 0 (by omega)).2, (a 1 (by omega)).1, (a 1 (by omega)).2, (a 2 (by omega)).1,
        (a 2 (by omega)).2, (b 0 (by omega)).1, (b 0 (by omega)).2, (b 1 (by omega)).1,
        (b 1 (by omega)).2, (b 2 (by omega)).1, (b 2 (by omega)).2]
      decide
  refine ⟨⟨by omega, by rw [hA.span_eq]; omega, by rw [hB.span_eq]; omega, agree,
      ha 1 (by omega), ha 3 le_rfl, hb 1 (.inl rfl), hb 3 (.inr rfl), fun k h1 h2 => ?_,
      inter.1⟩,
    ⟨by omega, by rw [hB.span_eq]; omega, by rw [hA.span_eq]; omega,
      fun k hk => ⟨(agree k hk).1.symm, (agree k hk).2.symm⟩,
      hb 1 (.inl rfl), hb 3 (.inr rfl), ha 1 (by omega), ha 3 le_rfl, fun k h1 h2 => ?_,
      inter.2⟩⟩
  · rw [show k = 2 by omega, inter.1]; omega
  · rw [show k = 2 by omega, inter.2]; omega

/-- **All the hypotheses of the end-piece theorems hold together with `c = 1`**: the data, the
transverse zeros for `b = 2` and the leading response, and hence the reversal of the two distinct
heads. -/
theorem data : ∃ (F : Diagram) (E : EndData F (SkewGluing.rotate F) 7 2 1),
    (∀ j, 0 < j → j < 2 → ent E.pair.xM 2 (4 + j) = 0) ∧
      (∀ i, 0 < i → i ≤ 1 → ent E.pair.xM (2 + i) 4 = 0) ∧
      labels F 4 1 = labels (SkewGluing.rotate F) 2 1 ∧
      labels (SkewGluing.rotate F) 4 1 = labels F 2 1 ∧
      labels F 2 1 ≠ labels (SkewGluing.rotate F) 2 1 := by
  obtain ⟨F, hF⟩ := exists_word
  have hG : Words (SkewGluing.rotate F) {3, 7} {0, 2} :=
    hF.rotate (fun k hk => by interval_cases k <;> decide)
      (fun k hk => by interval_cases k <;> decide)
  have hR : Words (SkewGluing.rotate (SkewGluing.rotate F)) {5, 7} {0, 4} :=
    hG.rotate (fun k hk => by interval_cases k <;> decide)
      (fun k hk => by interval_cases k <;> decide)
  obtain ⟨xF, yF⟩ := hF.boundary (by decide) (by decide)
  obtain ⟨xG, yG⟩ := hG.boundary (by decide) (by decide)
  obtain ⟨xR, yR⟩ := hR.boundary (by decide) (by decide)
  have pair : Coequal F (SkewGluing.rotate F) 7 :=
    ⟨hF.conn, hG.conn, (cellSchur_rotate F).symm, hF.span_eq⟩
  have lag : uA pair.left 2 ≠ uA pair.right 2 := by
    have g : uA pair.right 2 ≠ 0 := (uA_ne_zero_iff _).2 (by rw [yG]; decide)
    have f : uA pair.left 2 = 0 := (isInput_uA _).support 2 (by rw [yF]; decide)
    rw [f]
    exact g.symm
  have E : EndData F (SkewGluing.rotate F) 7 2 1 :=
    { pair := pair
      width := by omega
      room := by omega
      lag := lag
      heads := (heads hF hG).1
      turned := (heads hR hG).2
      one := by
        simp only [sum_range_succ, sum_range_zero, gain, xF, yF, xG, yG]
        decide
      one_turned := by
        simp only [sum_range_succ, sum_range_zero, gain, xG, yG, xR, yR]
        decide }
  have union : labels F 2 1 ∪ labels (SkewGluing.rotate F) 2 1 = labels F 0 1 := by
    unfold labels
    rw [xF, yF, xG, yG]
    decide
  have union' : labels F (7 - (2 + 1)) 1 ∪ labels (SkewGluing.rotate F) (7 - (2 + 1)) 1
      = labels F 0 1 := by
    unfold labels
    rw [xF, yF, xG, yG]
    decide
  have distinct : labels F 2 1 ≠ labels (SkewGluing.rotate F) 2 1 := by
    unfold labels
    rw [xF, yF, xG, yG]
    decide
  obtain ⟨transverse, response⟩ := of_unions E union union'
  obtain ⟨r1, r2⟩ := heads_reverse E (b := 2) (by omega) le_rfl transverse response
  exact ⟨F, E, transverse, response, r1, r2, distinct⟩

end SkewExistenceAyb.Caps.Witness
