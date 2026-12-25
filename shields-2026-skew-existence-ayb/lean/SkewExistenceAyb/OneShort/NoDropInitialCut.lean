/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalStop
import SkewExistenceAyb.Caps.Labels

/-! The initial cut, or a real shared item crossing its position. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The initial heights agree below the actual input lag. -/
theorem initial_heights_agree {F B : Diagram} {N Q : ℕ} (h : Coequal F B N)
    (Q0 : 0 < Q) (QN : Q ≤ N) (lag : ∀ i < Q, uA h.left i = uA h.right i) :
    ∀ k < Q, heightB F k = heightB B k := by
  have masks := Caps.labels_eq_iff.mp
    (Caps.labels_of_uA_eq h.left h.right (c := Q - 1)
      (by rw [h.span_left]; omega) (by rw [h.span_right]; omega)
      (fun i hi => lag i (by omega)))
  intro k kQ
  have members : ∀ i ≤ k, (i ∈ boundaryY F ↔ i ∈ boundaryY B) ∧
      (i ∈ boundaryX F ↔ i ∈ boundaryX B) := by
    intro i ik
    simpa only [zero_add] using masks i (by omega)
  have y : (boundaryY F).filter (· ≤ k) = (boundaryY B).filter (· ≤ k) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases ik : i ≤ k
    · simp [ik, (members i ik).1]
    · simp [ik]
  have x : (boundaryX F).filter (· ≤ k) = (boundaryX B).filter (· ≤ k) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases ik : i ≤ k
    · simp [ik, (members i ik).2]
    · simp [ik]
  rw [heightB_eq_card h.left (by rw [h.span_left]; omega),
    heightB_eq_card h.right (by rw [h.span_right]; omega), y, x]

/-- The actual initial words agree below the lag, label by label. -/
theorem initial_words_agree {F B : Diagram} {N Q : ℕ} (h : Coequal F B N)
    (Q0 : 0 < Q) (QN : Q ≤ N) (lag : ∀ i < Q, uA h.left i = uA h.right i) :
    ∀ k < Q, wordX F k = wordX B k ∧ wordY F k = wordY B k := by
  have masks := Caps.labels_eq_iff.mp
    (Caps.labels_of_uA_eq h.left h.right (c := Q - 1)
      (by rw [h.span_left]; omega) (by rw [h.span_right]; omega)
      (fun i hi => lag i (by omega)))
  intro k kQ
  have m := masks k (by omega)
  simp only [zero_add] at m
  have x := m.2
  have y := m.1
  rw [mem_boundaryX_iff, mem_boundaryX_iff, h.span_left, h.span_right] at x
  rw [mem_boundaryY_iff, mem_boundaryY_iff, h.span_left, h.span_right] at y
  have bf := (closedWord_wordX_wordY h.left).binary_le (k := k) (by rw [h.span_left]; omega)
  have bb := (closedWord_wordX_wordY h.right).binary_le (k := k) (by rw [h.span_right]; omega)
  constructor <;> omega

/-- At the true tied stop the two initial-cut questions coincide.  If the cut fails, a single
real positive item of both words crosses `H` and closes at or before the true cut `Q-1`. -/
theorem tied_initial_cut_or_shared_item {F B : Diagram} {N m Q H t : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H t) :
    (IsCut F H ↔ IsCut B H) ∧
    ((IsCut F H ∧ IsCut B H) ∨
      ∃ a z, H + 1 < Q ∧ 1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧ z - a < Q ∧
        IsPositiveItem (wordX F) (wordY F) a z ∧
        IsPositiveItem (wordX B) (wordY B) a z ∧ z < N ∧
        ∀ k ≤ z, wordX F k = wordX B k ∧ wordY F k = wordY B k) := by
  have sp := S.span
  have room := S.room
  have HQ := S.HP
  have Q0 := S.Q0
  have heights := initial_heights_agree h Q0 (by omega) S.lag
  have cutEq : IsCut F H ↔ IsCut B H := by
    unfold IsCut
    rw [h.span_left, h.span_right, heights H HQ]
  refine ⟨cutEq, ?_⟩
  by_cases cut : IsCut F H
  · exact Or.inl ⟨cut, cutEq.mp cut⟩
  right
  have H0 : 0 < H := by
    by_contra bad
    have z : H = 0 := by omega
    apply cut
    rw [z]
    exact ⟨by rw [h.span_left]; omega, (closedWord_wordX_wordY h.left).height_first⟩
  have Hq : H + 1 < Q := by
    by_contra bad
    apply cut
    have eq : H = Q - 1 := by omega
    simpa [eq] using S.headLo
  obtain ⟨a, z, aH, Hz, item, zN⟩ := exists_covering_item h.left (u := H) (v := H + 1)
    H0 (by omega) (by rw [h.span_left]; omega) (by
      intro k hk hk'
      have : k = H := by omega
      simpa [this] using cut)
  have zQ : z ≤ Q - 1 := by
    by_contra bad
    have hz : Q - 1 < z := by omega
    have ha : a ≤ Q - 1 := by omega
    have above := item.above (Q - 1) ha hz
    have atHead := S.headLo.2
    change wordHeight (wordX F) (wordY F) (Q - 1) = 1 at atHead
    omega
  have itemB : IsPositiveItem (wordX B) (wordY B) a z := by
    refine ⟨item.one_le, item.lt, ?_, ?_, ?_⟩
    · have eq := heights (a - 1) (by omega)
      change wordHeight (wordX F) (wordY F) (a - 1) =
        wordHeight (wordX B) (wordY B) (a - 1) at eq
      exact eq.symm.trans item.cut
    · have eq := heights z (by omega)
      change wordHeight (wordX F) (wordY F) z = wordHeight (wordX B) (wordY B) z at eq
      exact eq.symm.trans item.ret
    · intro k ak kz
      have eq := heights k (by omega)
      change wordHeight (wordX F) (wordY F) k = wordHeight (wordX B) (wordY B) k at eq
      rw [← eq]
      exact item.above k ak kz
  refine ⟨a, z, Hq, item.one_le, aH, by omega, zQ, by omega, item, itemB, h.span_left ▸ zN, ?_⟩
  intro k kz
  exact initial_words_agree h Q0 (by omega) S.lag k (by omega)

end SkewExistenceAyb.OneShort
