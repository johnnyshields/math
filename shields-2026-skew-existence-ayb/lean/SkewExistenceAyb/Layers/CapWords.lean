/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.CapInput
import SkewExistenceAyb.Prefix.Witness

/-!
# Construction of the end pieces

The words `P` and `Z*` of `lem:cap-input`, built from the common prefix before the lag and the
intersection of the two weak heads, and an instance of the whole data on a coequal pair.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words Finset

/-- The tests of the end piece: those of the prefix before `t`, then those of either head. -/
def capX (F G : Diagram) (t c k : ℕ) : ℤ :=
  if k < t then wordX F k else if k < t + c then max (wordX F k) (wordX G k) else 1

/-- The inputs of the end piece: those of the prefix before `t`, then those of both heads. -/
def capY (F G : Diagram) (t c k : ℕ) : ℤ :=
  if k < t then wordY F k else if k < t + c then min (wordY F k) (wordY G k) else 0

/-- The data on the two words from which the end piece is built: a common prefix before `t`,
cuts before the lag and after the heads, and a final fragment, the intersection of the heads,
which lowers the height to zero only at its end. -/
structure Heads (F G : Diagram) (t c : ℕ) : Prop where
  pos : 0 < t
  left : t + c < span F
  right : t + c < span G
  agree : ∀ k < t, wordX F k = wordX G k ∧ wordY F k = wordY G k
  cut_beforeF : heightB F (t - 1) = 1
  cut_afterF : heightB F (t + c) = 1
  cut_beforeG : heightB G (t - 1) = 1
  cut_afterG : heightB G (t + c) = 1
  positive : ∀ k, t ≤ k → k < t + c → 0 < wordHeight (capX F G t c) (capY F G t c) k
  last : wordHeight (capX F G t c) (capY F G t c) (t + c - 1) = 1

/-- **The end piece.**  It is a connected word cut from either comparison. -/
theorem exists_cap {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) {t c : ℕ}
    (H : Heads F G t c) :
    ∃ P : Diagram, IsConnectedSkew P ∧ Cap F P t c ∧ Cap G P t c := by
  have ht := H.pos
  have hl := H.left
  have hr := H.right
  have cwF := closedWord_wordX_wordY hF
  have cwG := closedWord_wordX_wordY hG
  have below : ∀ k < t, wordHeight (capX F G t c) (capY F G t c) k = heightB F k := by
    intro k hk
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold capX capY
    rw [if_pos (by omega), if_pos (by omega)]
  have word : ClosedWord (t + c) (capX F G t c) (capY F G t c) := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · unfold capX capY
      rw [if_pos ht, if_pos ht]
      exact ⟨wordY_zero F, wordX_zero F⟩
    · unfold capX capY
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨rfl, rfl⟩
    · have bF := cwF.binary k h1 (by omega)
      have bG := cwG.binary k h1 (by omega)
      unfold capX capY
      rcases bF with ⟨a, b⟩
      rcases bG with ⟨a', b'⟩
      rw [if_pos h2, if_pos h2]
      split_ifs
      · exact ⟨a, b⟩
      · constructor
        · rcases a with a | a <;> rcases a' with a' | a' <;> simp [a, a']
        · rcases b with b | b <;> rcases b' with b' | b' <;> simp [b, b']
    · by_cases h : k < t
      · rw [below k h]
        exact cwF.height_pos k (by omega)
      · exact H.positive k (by omega) hk
    · have e : t + c = (t + c - 1) + 1 := by omega
      conv_lhs => rw [e]
      rw [wordHeight_succ, H.last, ← e]
      unfold capX capY
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
  obtain ⟨P, hP, hs, hw, -⟩ := exists_connectedSkew_of_closedWord word
  -- the piece lies below either word
  have side : ∀ (A : Diagram), IsConnectedSkew A → t + c < span A →
      (∀ k < t, wordX F k = wordX A k ∧ wordY F k = wordY A k) →
      (∀ k, t ≤ k → k < t + c → wordX A k = 1 → capX F G t c k = 1) →
      (∀ k, t ≤ k → k < t + c → capY F G t c k = 1 → wordY A k = 1) →
      heightB A (t - 1) = 1 → heightB A (t + c) = 1 → Cap A P t c := by
    intro A hA hsA ag hX hY cb ca
    refine ⟨ht, hs, hsA, fun k hk => ?_, fun k hk => ?_, fun k k1 k2 hk => ?_, cb, ca⟩
    · rw [(hw k (by omega)).1, (hw k (by omega)).2]
      unfold capX capY
      rw [if_pos hk, if_pos hk]
      exact ag k hk
    · unfold boundaryY at hk ⊢
      rw [mem_filter, mem_range, hs] at hk
      have kle : k ≤ t + c := by omega
      have h1 := hk.2
      rw [(hw k kle).2] at h1
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      by_cases h : k < t
      · unfold capY at h1
        rw [if_pos h] at h1
        rwa [← (ag k h).2]
      by_cases h' : k < t + c
      · exact hY k (by omega) h' h1
      · unfold capY at h1
        rw [if_neg h, if_neg h'] at h1
        exact absurd h1 (by norm_num)
    · unfold boundaryX at hk ⊢
      rw [mem_filter, mem_range] at hk
      rw [mem_filter, mem_range, hs]
      refine ⟨by omega, ?_⟩
      rw [(hw k k2.le).1]
      by_cases h : k < t
      · unfold capX
        rw [if_pos h, (ag k h).1]
        exact hk.2
      · exact hX k (by omega) k2 hk.2
  have bit : ∀ k, t ≤ k → k < t + c → (wordX F k = 0 ∨ wordX F k = 1) ∧
      (wordY F k = 0 ∨ wordY F k = 1) ∧ (wordX G k = 0 ∨ wordX G k = 1) ∧
      (wordY G k = 0 ∨ wordY G k = 1) := fun k h1 h2 =>
    ⟨(cwF.binary k (by omega) (by omega)).1, (cwF.binary k (by omega) (by omega)).2,
      (cwG.binary k (by omega) (by omega)).1, (cwG.binary k (by omega) (by omega)).2⟩
  refine ⟨P, hP, side F hF hl (fun _ _ => ⟨rfl, rfl⟩) (fun k h1 h2 h => ?_) (fun k h1 h2 h => ?_)
      H.cut_beforeF H.cut_afterF,
    side G hG hr H.agree (fun k h1 h2 h => ?_) (fun k h1 h2 h => ?_) H.cut_beforeG
      H.cut_afterG⟩
  all_goals
    obtain ⟨a, b, a', b'⟩ := bit k h1 h2
    unfold capX capY at *
    simp only [if_neg (show ¬ k < t by omega), if_pos h2] at *
  · rcases a' with a' | a' <;> simp [h, a']
  · rcases b with b | b <;> rcases b' with b' | b' <;> simp [b, b'] at h ⊢
  · rcases a with a | a <;> simp [h, a]
  · rcases b with b | b <;> rcases b' with b' | b' <;> simp [b, b'] at h ⊢

/-- **`lem:cap-input` with `P` and `Z` constructed**, from the heads of the two headings. -/
theorem cap_input_words {F G : Diagram} {N t c : ℕ} (h : Coequal F G N) (room : t + c < N)
    (lag : uA h.left t ≠ uA h.right t) (H : Heads F G t c)
    (H' : Heads (rotate F) (rotate G) t c) :
    ∃ P Zs : Diagram, CapData F G P Zs N t c := by
  obtain ⟨P, hP, c1, c2⟩ := exists_cap h.left h.right H
  obtain ⟨Zs, hZ, c3, c4⟩ := exists_cap (isConnectedSkew_rotate h.left)
    (isConnectedSkew_rotate h.right) H'
  exact ⟨P, Zs, ⟨h, hP, hZ, room, lag, c1, c2, c3, c4⟩⟩

/-! ### An instance on a coequal pair -/

namespace CapWitness

open SkewExistenceAyb.AlignmentWitness

theorem lag : uA connF 1 ≠ uA connG 1 := by
  have h1 : 1 ∈ boundaryX F := by rw [boundaryX_F]; decide
  have test := (isInput_uA connF).test 1 h1 (by rw [spanF]; omega)
  have gu : uA connG 1 = 0 := (isInput_uA connG).support 1 (by rw [boundaryY_G]; decide)
  rw [heat, Finset.sum_range_succ, Finset.sum_range_one, uA_zero] at test
  rw [gu]
  intro c
  rw [c, mul_zero, add_zero, Nat.sub_zero, mul_one] at test
  have d : dh 1 (hK 1) = 1 := by rw [dh_hK]; norm_num
  rw [test, dh_zero] at d
  exact zero_ne_one d

theorem heads : Heads F G 1 0 where
  pos := one_pos
  left := by rw [spanF]; omega
  right := by rw [spanG]; omega
  agree k hk := by
    have : k = 0 := by omega
    subst this
    rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]
    exact ⟨rfl, rfl⟩
  cut_beforeF := by unfold heightB wordHeight; decide
  cut_afterF := by unfold heightB wordHeight; decide
  cut_beforeG := by unfold heightB wordHeight; decide
  cut_afterG := by unfold heightB wordHeight; decide
  positive k h1 h2 := by omega
  last := by unfold wordHeight capX capY; decide

theorem heads_turned : Heads (rotate F) (rotate G) 1 0 where
  pos := one_pos
  left := by rw [span_rotate, spanF]; omega
  right := by rw [span_rotate, spanG]; omega
  agree k hk := by
    have : k = 0 := by omega
    subst this
    rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]
    exact ⟨rfl, rfl⟩
  cut_beforeF := by unfold heightB wordHeight; decide
  cut_afterF := by unfold heightB wordHeight; decide
  cut_beforeG := by unfold heightB wordHeight; decide
  cut_afterG := by unfold heightB wordHeight; decide
  positive k h1 h2 := by omega
  last := by unfold wordHeight capX capY; decide

/-- The data of `lem:cap-input` exist on a nonliteral coequal pair of span `11` with lag `1`. -/
theorem data : ∃ P Zs : Diagram, CapData F G P Zs 11 1 0 :=
  cap_input_words coequal (by omega) lag heads heads_turned

end CapWitness

end SkewExistenceAyb.Layers
