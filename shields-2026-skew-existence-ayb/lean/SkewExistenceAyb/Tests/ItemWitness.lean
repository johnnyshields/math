/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Margins

/-!
# The hypotheses of `upper_chain_of_end_items` hold together

A word of span `16` with a two-diagonal thick part near each end, compared with itself.  Both end
items are genuine positive items; the profiles and the differences are zero, so the instance shows
consistency and nothing more.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset

/-- Rows of `6`, `8` and `6` cells, consecutive rows sharing two diagonals. -/
def threeRows : Diagram :=
  {(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
    (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12),
    (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15)}

/-- Two cells in a row. -/
def twoCells : Diagram := {(0, 0), (0, 1)}

private lemma connected_of_walk {m : ℕ} (f : Fin (m + 1) → ℤ × ℤ) (E : Diagram)
    (hE : E = univ.image f) (hs : IsSkew E)
    (adj : ∀ i : Fin m, CellAdj (f i.castSucc) (f i.succ) ∧ CellAdj (f i.succ) (f i.castSucc)) :
    IsConnectedSkew E := by
  refine ⟨hs, ⟨⟨f 0, hE ▸ mem_image_of_mem _ (mem_univ _)⟩, ?_⟩⟩
  set R := fun a b => a ∈ E ∧ b ∈ E ∧ CellAdj a b with hR
  have mem : ∀ i, f i ∈ E := fun i => hE ▸ mem_image_of_mem _ (mem_univ _)
  have both : ∀ i : Fin (m + 1),
      Relation.ReflTransGen R (f 0) (f i) ∧ Relation.ReflTransGen R (f i) (f 0) := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨.refl, .refl⟩
    | succ i ih =>
      exact ⟨ih.1.tail ⟨mem _, mem _, (adj i).1⟩, .head ⟨mem _, mem _, (adj i).2⟩ ih.2⟩
  intro x hx y hy
  rw [hE] at hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  exact (both i).2.trans (both j).1

private lemma threeRows_connected : IsConnectedSkew threeRows :=
  connected_of_walk (m := 23)
    ![(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (1, 7), (1, 6), (1, 5), (1, 6), (1, 7),
      (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (0, 12), (0, 11), (0, 10), (0, 11), (0, 12),
      (0, 13), (0, 14), (0, 15)] _
    (by unfold threeRows; decide) (by unfold threeRows; decide) (by unfold CellAdj; decide)

private lemma twoCells_connected : IsConnectedSkew twoCells :=
  connected_of_walk (m := 1) ![(0, 0), (0, 1)] _ (by unfold twoCells; decide)
    (by unfold twoCells; decide) (by unfold CellAdj; decide)

private lemma span_three : span threeRows = 16 := by unfold threeRows; decide

private lemma item_start : ItemOf threeRows 4 2 twoCells := by
  have s : span twoCells = 2 := by unfold twoCells; decide
  have cut : ∀ c, c = 3 ∨ c = 6 → IsCut threeRows c := by
    intro c hc
    refine ⟨by rw [span_three]; omega, ?_⟩
    rcases hc with rfl | rfl <;>
    · unfold threeRows heightB wordHeight
      decide
  have words : ∀ k ≤ 2, wordX twoCells k = wordX threeRows (4 + k) ∧
      wordY twoCells k = wordY threeRows (4 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold twoCells threeRows
      decide
  exact ⟨twoCells_connected, s, by omega, cut _ (Or.inl rfl), cut _ (Or.inr rfl),
    fun k hk => (words k hk).1, fun k hk => (words k hk).2⟩

private lemma item_end : ItemOf (rotate threeRows) 4 2 twoCells := by
  have s : span twoCells = 2 := by unfold twoCells; decide
  have sr : span (rotate threeRows) = 16 := by rw [span_rotate, span_three]
  have cut : ∀ c, c = 3 ∨ c = 6 → IsCut (rotate threeRows) c := by
    intro c hc
    refine ⟨by rw [sr]; omega, ?_⟩
    rcases hc with rfl | rfl <;>
    · unfold threeRows heightB wordHeight
      decide
  have words : ∀ k ≤ 2, wordX twoCells k = wordX (rotate threeRows) (4 + k) ∧
      wordY twoCells k = wordY (rotate threeRows) (4 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold twoCells threeRows
      decide
  exact ⟨twoCells_connected, s, by omega, cut _ (Or.inl rfl), cut _ (Or.inr rfl),
    fun k hk => (words k hk).1, fun k hk => (words k hk).2⟩

/-- The inputs of two words with no output-free letter at position `1` agree below `2`. -/
private lemma input_two {P Q : Diagram} (hP : IsConnectedSkew P) (hQ : IsConnectedSkew Q)
    (p1 : (1 : ℕ) ∉ boundaryY P) (q1 : (1 : ℕ) ∉ boundaryY Q) :
    ∀ k < 2, uA hP k = uA hQ k := by
  intro k hk
  interval_cases k
  · rw [(isInput_uA hP).head, (isInput_uA hQ).head]
  · rw [(isInput_uA hP).support 1 p1, (isInput_uA hQ).support 1 q1]

private lemma narrow : ∀ a e, IsPositiveItem (wordX threeRows) (wordY threeRows) a e →
    e < span threeRows → e - a ≤ 2 := by
  intro a e hp he
  rw [span_three] at he
  by_contra h
  have h1 := hp.above a le_rfl (by omega)
  have h2 := hp.above (a + 1) (by omega) (by omega)
  have h3 := hp.above (a + 2) (by omega) (by omega)
  change 1 < heightB threeRows a at h1
  change 1 < heightB threeRows (a + 1) at h2
  change 1 < heightB threeRows (a + 2) at h3
  have ha : a < 14 := by omega
  interval_cases a <;> revert h1 h2 h3 <;> unfold threeRows heightB wordHeight <;> decide

/-- **The hypotheses of `upper_chain_of_end_items` are consistent**, with genuine end items: the
word `threeRows` compared with itself, `d = 1`, `b = 2`, `c = 0`, `Tm = 2`.  Its conclusion holds
for this pair.  Degenerate: the two words are equal. -/
theorem upper_chain_of_end_items_nonvacuous :
    ∃ (h : Coequal threeRows threeRows 16), ItemOf threeRows 4 2 twoCells ∧
      ItemOf (rotate threeRows) 4 2 twoCells ∧
      ∀ y T : ℕ, 0 < y → y + 2 + T < 16 → 0 < T → cI h y (y + T) ≠ cI h (y + 2) (y + 2 + T) →
        0 % 1 < T ∧ 1 ∣ 2 ∧ (y : ZMod 1) = 0 ∧ (T : ZMod 1) = (0 : ℕ) := by
  obtain ⟨h, hreach, harm⟩ := Coequal.self_instance threeRows_connected span_three 0
  refine ⟨h, item_start, item_end, fun y T hy hyl hT hne => ?_⟩
  have y1 : ∀ {P : Diagram}, P = twoCells ∨ P = threeRows ∨ P = rotate threeRows ∨
      P = rotate twoCells → (1 : ℕ) ∉ boundaryY P := by
    rintro P (rfl | rfl | rfl | rfl) <;>
    · unfold boundaryY
      try unfold twoCells
      try unfold threeRows
      decide
  have noitem : ∀ a e, IsPositiveItem (wordX twoCells) (wordY twoCells) a e → a < 2 → e < 2 →
      e - a ≤ 2 + 0 := by
    intro a e hp _ _
    omega
  have L : ListsZero (one_dvd 2) (0 : ZMod 1 → HField) (fun _ _ => 0) 0 :=
    ⟨fun _ => rfl, fun _ => by simp, fun p _ => Subsingleton.elim _ _⟩
  have key := Short.upper_chain_of_end_items (Tm := 2) (b := 2) (c := 0) (d := 1) L (by omega)
    (by omega) h hreach (by decide) (by omega) (fun u i _ _ => harm u i) (A := 4) (A' := 4)
    item_start le_rfl
    (input_two _ _ (y1 (Or.inl rfl)) (y1 (Or.inr (Or.inl rfl))))
    (input_two _ _ (y1 (Or.inr (Or.inr (Or.inr rfl)))) (y1 (Or.inr (Or.inr (Or.inl rfl)))))
    noitem item_end le_rfl
    (input_two _ _ (y1 (Or.inl rfl)) (y1 (Or.inr (Or.inr (Or.inl rfl)))))
    (input_two _ _ (y1 (Or.inr (Or.inr (Or.inr rfl)))) ?_)
    noitem (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩) le_rfl
    (fun T y hne => big_of_width h narrow T y hne) (by omega) (D := 1) Grid.base y T hy hyl
    (by omega) hne
  · rcases key with ⟨D', hD', _, hD'1, hTD', _⟩ | ⟨_, k2, k3, k4⟩
    · have : D' = 1 := Nat.dvd_one.1 hD'1
      subst this
      omega
    · exact ⟨by omega, k2, k3, k4⟩
  · have e : rotate (rotate threeRows) = threeRows := by unfold threeRows; decide
    rw [e]
    exact y1 (Or.inr (Or.inl rfl))

/-- Three rows of `8` cells, consecutive rows sharing two diagonals. -/
def longRows : Diagram :=
  {(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9),
    (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14),
    (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19)}

private lemma longRows_connected : IsConnectedSkew longRows :=
  connected_of_walk (m := 27)
    ![(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (1, 9), (1, 8), (1, 7),
      (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (0, 14), (0, 13), (0, 12),
      (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 18), (0, 19)] _
    (by unfold longRows; decide) (by unfold longRows; decide) (by unfold CellAdj; decide)

private lemma span_long : span longRows = 20 := by unfold longRows; decide

private lemma long_start : ItemOf longRows 6 2 twoCells := by
  have s : span twoCells = 2 := by unfold twoCells; decide
  have cut : ∀ c, c = 5 ∨ c = 8 → IsCut longRows c := by
    intro c hc
    refine ⟨by rw [span_long]; omega, ?_⟩
    rcases hc with rfl | rfl <;>
    · unfold longRows heightB wordHeight
      decide
  have words : ∀ k ≤ 2, wordX twoCells k = wordX longRows (6 + k) ∧
      wordY twoCells k = wordY longRows (6 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold twoCells longRows
      decide
  exact ⟨twoCells_connected, s, by omega, cut _ (Or.inl rfl), cut _ (Or.inr rfl),
    fun k hk => (words k hk).1, fun k hk => (words k hk).2⟩

private lemma long_end : ItemOf (rotate longRows) 6 2 twoCells := by
  have s : span twoCells = 2 := by unfold twoCells; decide
  have sr : span (rotate longRows) = 20 := by rw [span_rotate, span_long]
  have cut : ∀ c, c = 5 ∨ c = 8 → IsCut (rotate longRows) c := by
    intro c hc
    refine ⟨by rw [sr]; omega, ?_⟩
    rcases hc with rfl | rfl <;>
    · unfold longRows heightB wordHeight
      decide
  have words : ∀ k ≤ 2, wordX twoCells k = wordX (rotate longRows) (6 + k) ∧
      wordY twoCells k = wordY (rotate longRows) (6 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold twoCells longRows
      decide
  exact ⟨twoCells_connected, s, by omega, cut _ (Or.inl rfl), cut _ (Or.inr rfl),
    fun k hk => (words k hk).1, fun k hk => (words k hk).2⟩

/-- **The hypotheses of `upper_chain_of_far_items` are consistent**: the word `longRows` compared
with itself, `d = 1`, `b = 2`, `c = 0`, offsets `6`.  Degenerate: the two words are equal. -/
theorem upper_chain_of_far_items_nonvacuous :
    ∃ (h : Coequal longRows longRows 20), ItemOf longRows 6 2 twoCells ∧
      ItemOf (rotate longRows) 6 2 twoCells ∧
      ∀ y T : ℕ, 0 < y → y + 2 + T < 20 → 0 < T → cI h y (y + T) ≠ cI h (y + 2) (y + 2 + T) →
        0 % 1 < T ∧ 1 ∣ 2 ∧ (y : ZMod 1) = 0 ∧ (T : ZMod 1) = (0 : ℕ) := by
  obtain ⟨h, hreach, harm⟩ := Coequal.self_instance longRows_connected span_long 0
  refine ⟨h, long_start, long_end, fun y T hy hyl hT hne => ?_⟩
  have y1 : ∀ {P : Diagram}, P = twoCells ∨ P = longRows ∨ P = rotate longRows ∨
      P = rotate twoCells → (1 : ℕ) ∉ boundaryY P := by
    rintro P (rfl | rfl | rfl | rfl) <;>
    · unfold boundaryY
      try unfold twoCells
      try unfold longRows
      decide
  have noitem : ∀ a e, IsPositiveItem (wordX twoCells) (wordY twoCells) a e → a < 2 → e < 2 →
      e - a ≤ 2 + 0 := by
    intro a e hp _ _
    omega
  have L : ListsZero (one_dvd 2) (0 : ZMod 1 → HField) (fun _ _ => 0) 0 :=
    ⟨fun _ => rfl, fun _ => by simp, fun p _ => Subsingleton.elim _ _⟩
  have key := Short.upper_chain_of_far_items (b := 2) (c := 0) (d := 1) L (by omega)
    (by omega) h hreach (by decide) (by omega) (fun u i _ _ => harm u i) (A := 6) (A' := 6)
    long_start le_rfl
    (input_two _ _ (y1 (Or.inl rfl)) (y1 (Or.inr (Or.inl rfl))))
    (input_two _ _ (y1 (Or.inr (Or.inr (Or.inr rfl)))) (y1 (Or.inr (Or.inr (Or.inl rfl)))))
    noitem long_end le_rfl
    (input_two _ _ (y1 (Or.inl rfl)) (y1 (Or.inr (Or.inr (Or.inl rfl)))))
    (input_two _ _ (y1 (Or.inr (Or.inr (Or.inr rfl)))) ?_)
    noitem (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (D := 1) Grid.base y T hy hyl (by omega) hne
  · rcases key with ⟨D', hD', _, hD'1, hTD', _⟩ | ⟨_, k2, k3, k4⟩
    · have : D' = 1 := Nat.dvd_one.1 hD'1
      subst this
      omega
    · exact ⟨by omega, k2, k3, k4⟩
  · have e : rotate (rotate longRows) = longRows := by unfold longRows; decide
    rw [e]
    exact y1 (Or.inr (Or.inl rfl))

/-- Rows of `4`, `12` and `4` cells, consecutive rows sharing two diagonals. -/
def shortEnds : Diagram :=
  {(2, 2), (2, 3), (2, 4), (2, 5),
    (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13),
    (1, 14),
    (0, 12), (0, 13), (0, 14), (0, 15)}

private lemma shortEnds_connected : IsConnectedSkew shortEnds :=
  connected_of_walk (m := 23)
    ![(2, 2), (2, 3), (2, 4), (2, 5), (1, 5), (1, 4), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
      (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (0, 14), (0, 13), (0, 12),
      (0, 13), (0, 14), (0, 15)] _
    (by unfold shortEnds; decide) (by unfold shortEnds; decide) (by unfold CellAdj; decide)

private lemma span_short : span shortEnds = 16 := by unfold shortEnds; decide

private lemma short_start : ItemOf shortEnds 2 2 twoCells := by
  have s : span twoCells = 2 := by unfold twoCells; decide
  have cut : ∀ c, c = 1 ∨ c = 4 → IsCut shortEnds c := by
    intro c hc
    refine ⟨by rw [span_short]; omega, ?_⟩
    rcases hc with rfl | rfl <;>
    · unfold shortEnds heightB wordHeight
      decide
  have words : ∀ k ≤ 2, wordX twoCells k = wordX shortEnds (2 + k) ∧
      wordY twoCells k = wordY shortEnds (2 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold twoCells shortEnds
      decide
  exact ⟨twoCells_connected, s, by omega, cut _ (Or.inl rfl), cut _ (Or.inr rfl),
    fun k hk => (words k hk).1, fun k hk => (words k hk).2⟩

private lemma short_end : ItemOf (rotate shortEnds) 2 2 twoCells := by
  have s : span twoCells = 2 := by unfold twoCells; decide
  have sr : span (rotate shortEnds) = 16 := by rw [span_rotate, span_short]
  have cut : ∀ c, c = 1 ∨ c = 4 → IsCut (rotate shortEnds) c := by
    intro c hc
    refine ⟨by rw [sr]; omega, ?_⟩
    rcases hc with rfl | rfl <;>
    · unfold shortEnds heightB wordHeight
      decide
  have words : ∀ k ≤ 2, wordX twoCells k = wordX (rotate shortEnds) (2 + k) ∧
      wordY twoCells k = wordY (rotate shortEnds) (2 + k) := by
    intro k hk
    interval_cases k <;>
    · unfold twoCells shortEnds
      decide
  exact ⟨twoCells_connected, s, by omega, cut _ (Or.inl rfl), cut _ (Or.inr rfl),
    fun k hk => (words k hk).1, fun k hk => (words k hk).2⟩

/-- **The hypotheses of `upper_chain_of_margins` are consistent**: the word `shortEnds` compared
with itself, `d = 1`, `b = 2`, `c = 0`, offsets `2 = b`, the margins of the paper.  Degenerate:
    the two words are equal. -/
theorem upper_chain_of_margins_nonvacuous :
    ∃ (h : Coequal shortEnds shortEnds 16), ItemOf shortEnds 2 2 twoCells ∧
      ItemOf (rotate shortEnds) 2 2 twoCells ∧
      ∀ y T : ℕ, 0 < y → y + 2 + T < 16 → 0 < T → cI h y (y + T) ≠ cI h (y + 2) (y + 2 + T) →
        0 % 1 < T ∧ 1 ∣ 2 ∧ (y : ZMod 1) = 0 ∧ (T : ZMod 1) = (0 : ℕ) := by
  obtain ⟨h, hreach, harm⟩ := Coequal.self_instance shortEnds_connected span_short 0
  refine ⟨h, short_start, short_end, fun y T hy hyl hT hne => ?_⟩
  have y1 : ∀ {P : Diagram}, P = twoCells ∨ P = shortEnds ∨ P = rotate shortEnds ∨
      P = rotate twoCells → (1 : ℕ) ∉ boundaryY P := by
    rintro P (rfl | rfl | rfl | rfl) <;>
    · unfold boundaryY
      try unfold twoCells
      try unfold shortEnds
      decide
  have noitem : ∀ a e, IsPositiveItem (wordX twoCells) (wordY twoCells) a e → a < 2 → e < 2 →
      e - a ≤ 2 + 0 := by
    intro a e hp _ _
    omega
  have L : ListsZero (one_dvd 2) (0 : ZMod 1 → HField) (fun _ _ => 0) 0 :=
    ⟨fun _ => rfl, fun _ => by simp, fun p _ => Subsingleton.elim _ _⟩
  have key := Short.upper_chain_of_margins (b := 2) (c := 0) (d := 1) L (by omega)
    (by omega) h hreach (by decide) (by omega) (fun u i _ _ => harm u i) (A := 2) (A' := 2)
    short_start le_rfl
    (input_two _ _ (y1 (Or.inl rfl)) (y1 (Or.inr (Or.inl rfl))))
    (input_two _ _ (y1 (Or.inr (Or.inr (Or.inr rfl)))) (y1 (Or.inr (Or.inr (Or.inl rfl)))))
    noitem short_end le_rfl
    (input_two _ _ (y1 (Or.inl rfl)) (y1 (Or.inr (Or.inr (Or.inl rfl)))))
    (input_two _ _ (y1 (Or.inr (Or.inr (Or.inr rfl)))) ?_)
    noitem (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (D := 1) Grid.base y T hy
        hyl (by omega) hne
  · rcases key with ⟨D', hD', _, hD'1, hTD', _⟩ | ⟨_, k2, k3, k4⟩
    · have : D' = 1 := Nat.dvd_one.1 hD'1
      subst this
      omega
    · exact ⟨by omega, k2, k3, k4⟩
  · have e : rotate (rotate shortEnds) = shortEnds := by unfold shortEnds; decide
    rw [e]
    exact y1 (Or.inr (Or.inl rfl))

end SkewExistenceAyb.Tests
