/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Cuts
import SkewExistenceAyb.Tests.Weak

/-!
# The hypotheses of the two interval theorems hold together

One row of cells compared with itself: every position is a cut, so the individual entries of
positive reach vanish, and all profiles are zero.  The instance is degenerate (one word, zero
differences); it shows that the hypotheses are consistent.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words

private lemma bits_row (s e k : ℤ) :
    bitA (rowCells s e) k = 0 ∧ bitB (rowCells s e) k = 0 := by
  have lo : ∀ j, diagLo (rowCells s e) j = 0 ∧ diagHi (rowCells s e) j = 0 := by
    intro j
    have z : ∀ x ∈ diagRows (rowCells s e) j, x = 0 := by
      intro x hx
      simp only [diagRows, Finset.mem_image, Finset.mem_filter] at hx
      obtain ⟨⟨a, b⟩, ⟨hm, -⟩, rfl⟩ := hx
      exact (mem_rowCells.1 hm).1
    constructor
    · unfold diagLo
      split_ifs with h
      · exact z _ (Finset.min'_mem _ h)
      · rfl
    · unfold diagHi
      split_ifs with h
      · exact z _ (Finset.max'_mem _ h)
      · rfl
  simp [bitA, bitB, lo]

/-- One row of `l` cells compared with itself: zero profiles, every position a cut, and zero
individual entries at positive reach. -/
private lemma row_data (l : ℕ) (hl0 : 0 < l) :
    ∃ (F₀ G : Diagram) (h : Coequal F₀ G l)
      (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0),
      (∀ u i, (h.board 0 hreach).arm u i = 0) ∧
      (∀ y T : ℕ, 0 < T → cI h y (y + T) = 0) ∧ (∀ y < l, IsCut F₀ y) := by
  have hF : IsConnectedSkew (rowCells 0 l) := isConnectedSkew_rowCells (by omega)
  have hs : span (rowCells 0 l) = l := by rw [span_rowCells]; omega
  obtain ⟨h, hreach, harm⟩ := Coequal.self_instance hF hs 0
  have cut : ∀ y < l, IsCut (rowCells 0 l) y := by
    intro y hy
    refine ⟨by omega, ?_⟩
    unfold heightB
    have w : ∀ k < l, wordX (rowCells 0 l) k = 0 ∧
        wordY (rowCells 0 l) k = if k = 0 then 1 else 0 := by
      intro k hk
      unfold wordX wordY
      rw [hs]
      constructor
      · split_ifs <;> first | rfl | exact (bits_row _ _ _).2
      · split_ifs <;> first | rfl | exact (bits_row _ _ _).1
    induction y with
    | zero => rw [wordHeight_zero, (w 0 (by omega)).1, (w 0 (by omega)).2]; simp
    | succ n ih =>
      rw [wordHeight_succ, ih (by omega), (w _ hy).1, (w _ hy).2]
      simp
  refine ⟨_, _, h, hreach, harm, fun y T hT => ?_, cut⟩
  unfold cI
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact ent_cM_row_zero _ _ _
  by_cases hyT : l ≤ y + T
  · rw [show l - (y + T) = 0 by omega]
    exact ent_cM_col_zero _ _ _
  exact cM_eq_zero_of_cut h.left h.span_left (cut y (by omega)) le_rfl (by omega) (by omega)

/-- **The hypotheses of `upper_chain_of_periodic` are consistent** on an actual word of span `8`,
with `d = 1`, `b = M = 2`, `c = 0`, `K = Tm = 0`. -/
theorem upper_chain_of_periodic_nonvacuous :
    ∃ (F₀ G : Diagram) (h : Coequal F₀ G 8)
      (hreach : ∀ i j, i + j + 0 < 8 → SkewExistenceAyb.ent h.xM i j = 0),
      ListsZero (one_dvd 2) (0 : ZMod 1 → HField) (fun _ _ => 0) 0 ∧
      (∀ u i, (h.board 0 hreach).arm u i = 0) ∧
      (∀ y T : ℕ, 0 < T → cI h y (y + T) = 0) := by
  obtain ⟨F₀, G, h, hreach, harm, hent, -⟩ := row_data 8 (by norm_num)
  exact ⟨F₀, G, h, hreach,
    ⟨fun _ => rfl, fun _ => by simp, fun p _ => Subsingleton.elim _ _⟩, harm, hent⟩

/-- **The hypotheses of `upper_chain_of_words` are consistent** on one row of `24` cells compared
with itself (`d = 1`, `b = 2`, `c = 0`, `K = Tm = 2`, `q = 6`, cuts at `2` and `4`; `Grid` is not
instantiated).  Degenerate: zero profiles and zero differences. -/
theorem upper_chain_of_words_nonvacuous :
    ∃ (F₀ G : Diagram) (h : Coequal F₀ G 24)
      (hreach : ∀ i j, i + j + 0 < 24 → SkewExistenceAyb.ent h.xM i j = 0),
      ListsZero (one_dvd 2) (0 : ZMod 1 → HField) (fun _ _ => 0) 0 ∧
      ((24 : ℕ) : ZMod 2) = (0 : ℕ) ∧
      (∀ u i, (h.board 0 hreach).arm u i = 0) ∧
      (∀ y T : ℕ, 2 ≤ T → 0 < y → y + T < 24 → cI h y (y + T) ≠ 0 →
        (y : ZMod 1) = 0 ∧ (T : ZMod 1) = (0 : ℕ)) ∧
      (∀ y T : ℕ, 2 < T → 0 < y → y + 2 + T < 24 → diffE h 2 T y = 0) ∧
      (∀ y T : ℕ, 0 < T → T ≤ 2 → 0 < y → y < 2 + 2 + 1 + 2 → y + T < 24 →
        cI h y (y + T) = cI h (y + 6) (y + 6 + T)) ∧
      (∀ y T : ℕ, 0 < T → T ≤ 2 → y + T < 24 → 24 < y + T + (2 + 2 + 1) + 2 → 6 ≤ y →
        cI h y (y + T) = cI h (y - 6) (y - 6 + T)) ∧
      IsCut F₀ 2 ∧ IsCut F₀ 4 ∧
      (∀ T : ℕ, 0 % 1 < T → T ≤ 0 → T < 2 → 2 * (0 % 1) = 1 → (T : ZMod 1) = (0 : ℕ) →
        ∃ y k, 0 < k ∧ 0 < y ∧ y + k * 2 + T < 24 ∧ (y : ZMod 1) = (0 : ℕ) ∧
          cI h y (y + T) = cI h (y + k * 2) (y + k * 2 + T)) := by
  obtain ⟨F₀, G, h, hreach, harm, hent, hcut⟩ := row_data 24 (by norm_num)
  refine ⟨F₀, G, h, hreach,
    ⟨fun _ => rfl, fun _ => by simp, fun p _ => Subsingleton.elim _ _⟩, by decide, harm,
    fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun y T hT _ _ => ?_, fun y T hT _ _ _ _ => ?_, fun y T hT _ _ _ _ => ?_,
    hcut 2 (by norm_num), hcut 4 (by norm_num), fun T h1 h2 => by omega⟩
  · unfold diffE
    rw [hent _ _ (by omega), hent _ _ (by omega), sub_self]
  · rw [hent _ _ hT, hent _ _ hT]
  · rw [hent _ _ hT, hent _ _ hT]

/-- **The hypotheses of `ordered_of_strips` are consistent** on one row of `24` cells compared
with itself.  Degenerate: zero profiles. -/
theorem ordered_of_strips_nonvacuous :
    ∃ (F₀ G : Diagram) (h : Coequal F₀ G 24)
      (hreach : ∀ i j, i + j + 0 < 24 → SkewExistenceAyb.ent h.xM i j = 0),
      (∀ u i, (h.board 0 hreach).arm u i = 0) ∧
      (∀ y R : ℕ, 0 < y → y < 2 → 2 + 0 < R → cI h y (y + R) = 0) ∧
      (∀ y R : ℕ, 0 < y → y < 2 → 2 + 0 < R → cI h.rot y (y + R) = 0) := by
  obtain ⟨F₀, G, h, hreach, harm, hent, -⟩ := row_data 24 (by norm_num)
  refine ⟨F₀, G, h, hreach, harm, fun y R _ _ hR => hent y R (by omega), fun y R _ _ hR => ?_⟩
  by_cases h1 : 24 ≤ y + R
  · unfold cI
    rw [show 24 - (y + R) = 0 by omega]
    exact ent_cM_col_zero _ _ _
  have e : cI h.rot y (y + R) = cI h (24 - y - R) (24 - y) := by
    rw [← board_ent_eq h.rot (reach_rot hreach) (s := y) (t := (y + R : ℕ)) rfl rfl (by omega),
      ent_board_rot]
    exact board_ent_eq h hreach (by omega) (by omega) (by omega)
  have k := hent (24 - y - R) R (by omega)
  rw [show 24 - y - R + R = 24 - y by omega] at k
  rw [e, k]

/-- **The hypotheses of `upper_chain_of_copies` on the words are consistent** on one row of `24`
cells compared with itself (`d = 1`, `b = 2`, `c = 0`, `Tm = 2`, `q = q' = 2`): the identity near
the closing end, `long`, `big` and both copies hold, `cuts` and `twin` being empty.  Degenerate:
zero differences at positive reach; `Grid` is not instantiated. -/
theorem upper_chain_of_copies_nonvacuous :
    ∃ (F₀ G : Diagram) (h : Coequal F₀ G 24)
      (hreach : ∀ i j, i + j + 0 < 24 → SkewExistenceAyb.ent h.xM i j = 0),
      (∀ u i, (h.board 0 hreach).arm u i = 0) ∧
      (∀ (T x : ℕ) (r : ZMod 2), 0 < T →
        Short.lawSum 24 (fun _ _ => 0) (diffZ h 2) T x r = 0) ∧
      (∀ (T x : ℕ) (r : ZMod 2), 0 < T →
        Short.lawSum 24 (fun _ _ => 0) (Short.flip 24 2 (diffZ h 2)) T x r = 0) ∧
      (∀ T y : ℕ, diffZ h 2 T y ≠ 0 → T ≤ 2) ∧
      (∀ y T : ℕ, 0 < T → cI h y (y + T) = cI h (y + 2) (y + 2 + T)) ∧
      (∀ y T : ℕ, 0 < T → cI h y (y + T) = cI h (y - 2) (y - 2 + T)) := by
  obtain ⟨F₀, G, h, hreach, harm, hent, -⟩ := row_data 24 (by norm_num)
  refine ⟨F₀, G, h, hreach, harm,
    fun _ _ _ _ => Finset.sum_eq_zero fun _ _ => by simp,
    fun _ _ _ _ => Finset.sum_eq_zero fun _ _ => by simp, fun T y hne => ?_,
    fun y T hT => by rw [hent _ _ hT, hent _ _ hT],
    fun y T hT => by rw [hent _ _ hT, hent _ _ hT]⟩
  by_contra hT
  refine hne ?_
  unfold diffZ diffE
  rw [hent _ _ (by omega), hent _ _ (by omega), sub_self, ite_self]

/-- **The head cuts hold together with the other hypotheses** on one row of `24` cells compared
with itself (`b = 2`): both cuts, zero profiles and zero individual entries at positive reach.
Degenerate. -/
theorem upper_chain_of_head_cuts_nonvacuous :
    ∃ (F₀ G : Diagram) (h : Coequal F₀ G 24)
      (hreach : ∀ i j, i + j + 0 < 24 → SkewExistenceAyb.ent h.xM i j = 0),
      (∀ u i, (h.board 0 hreach).arm u i = 0) ∧ (∀ y T : ℕ, 0 < T → cI h y (y + T) = 0) ∧
      IsCut F₀ (2 - 1) ∧ IsCut F₀ (24 - 2) := by
  obtain ⟨F₀, G, h, hreach, harm, hent, hcut⟩ := row_data 24 (by norm_num)
  exact ⟨F₀, G, h, hreach, harm, hent, hcut _ (by norm_num), hcut _ (by norm_num)⟩

/-- **A weak head with its added bit exists**: in a row of `24` cells, the stretch at `4` of
length `3` has the input of the initial stretch removed and nothing else changed. -/
theorem isWeakHead_nonvacuous : IsWeakHead (rowCells 0 24) 4 3 := by
  have hs : span (rowCells 0 24) = 24 := by rw [span_rowCells]; rfl
  obtain ⟨-, -, h, -, -, -, hcut⟩ := row_data 24 (by norm_num)
  have w : ∀ k < 24, 0 < k → wordX (rowCells 0 24) k = 0 ∧ wordY (rowCells 0 24) k = 0 := by
    intro k hk hk0
    unfold wordX wordY
    rw [hs, ite_eq_right (show k ≠ 0 by omega), ite_eq_left hk, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_left hk]
    exact ⟨(bits_row _ _ _).2, (bits_row _ _ _).1⟩
  have cut : ∀ c < 24, IsCut (rowCells 0 24) c := by
    intro c hc
    refine ⟨by omega, ?_⟩
    unfold heightB
    have z : ∀ n < 24, wordHeight (wordX (rowCells 0 24)) (wordY (rowCells 0 24)) n = 1 := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [wordHeight_zero]
        unfold wordX wordY
        rw [ite_eq_left rfl, ite_eq_left rfl]
        rfl
      | succ n ih =>
        intro hn
        rw [wordHeight_succ, ih (by omega), (w _ hn (by omega)).1, (w _ hn (by omega)).2]
        simp
    exact z c hc
  refine ⟨by omega, by omega, by omega, cut _ (by omega), cut _ (by omega), cut _ (by omega),
    ?_, ?_, ?_⟩
  · rw [(w 4 (by omega) (by omega)).2]
    omega
  · intro i hi0 hi h1
    rw [(w i (by omega) hi0).2] at h1
    omega
  · intro i hi h1
    rw [(w (4 + i) (by omega) (by omega)).1] at h1
    omega

end SkewExistenceAyb.Tests
