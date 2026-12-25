/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropInitialCut
import SkewExistenceAyb.OneShort.NoDropInsideSlab

/-! A crossing initial item cannot be copied as one translated item across a true head cut. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- A positive item crossing `H` has a first within-head mismatch on translation by `Q`,
when the translated word has the real cut at `Q+H`.  This is within the head, not the
post-head `NaturalHead.continuation` comparison. -/
theorem crossing_item_first_head_mismatch {A : Diagram} {N Q H a z : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N) (Q0 : 0 < Q)
    (aH : a ≤ H) (Hz : H < z) (head : IsCut A (Q + H))
    (item : IsPositiveItem (wordX A) (wordY A) a z) :
    ¬IsPositiveItem (wordX A) (wordY A) (Q + a) (Q + z) ∧
    ∃ r, a ≤ r ∧ r ≤ H ∧
      ¬(wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r) ∧
      ∀ k, a ≤ k → k < r → wordX A (Q + k) = wordX A k ∧
        wordY A (Q + k) = wordY A k := by
  classical
  have fit : Q + H < N := spanA ▸ head.1
  have a1 := item.one_le
  have orig : heightB A H = heightB A (a - 1) +
      ∑ i ∈ Finset.range (H - a + 1),
        ((if a + i ∈ boundaryY A then (1 : ℤ) else 0) -
          if a + i ∈ boundaryX A then 1 else 0) := by
    have e := height_interval hA a1 (a := a) (e := H - a) (by rw [spanA]; omega)
    simpa only [show a + (H - a) = H by omega] using e
  have shifted : heightB A (Q + H) = heightB A (Q + a - 1) +
      ∑ i ∈ Finset.range (H - a + 1),
        ((if Q + a + i ∈ boundaryY A then (1 : ℤ) else 0) -
          if Q + a + i ∈ boundaryX A then 1 else 0) := by
    have e := height_interval hA (a := Q + a) (e := H - a) (by omega)
      (by rw [spanA]; omega)
    simpa only [show Q + a + (H - a) = Q + H by omega] using e
  have pos : 0 < heightB A (Q + a - 1) := by
    exact (closedWord_wordX_wordY hA).height_pos _ (by rw [spanA]; omega)
  have origCut : heightB A (a - 1) = 1 := item.cut
  have above : 1 < heightB A H := item.above H aH Hz
  have mism : ∃ r, a ≤ r ∧ r ≤ H ∧
      ¬(wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r) := by
    by_contra none
    have letters : ∀ r, a ≤ r → r ≤ H →
        wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r := by
      intro r ar rH
      by_contra bad
      exact none ⟨r, ar, rH, bad⟩
    have sums : (∑ i ∈ Finset.range (H - a + 1),
        ((if Q + a + i ∈ boundaryY A then (1 : ℤ) else 0) -
          if Q + a + i ∈ boundaryX A then 1 else 0)) =
        ∑ i ∈ Finset.range (H - a + 1),
          ((if a + i ∈ boundaryY A then (1 : ℤ) else 0) -
            if a + i ∈ boundaryX A then 1 else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have ii := Finset.mem_range.mp hi
      have w := letters (a + i) (by omega) (by omega)
      simp only [mem_boundaryY_iff, mem_boundaryX_iff, spanA]
      rw [show Q + a + i = Q + (a + i) by omega, w.1, w.2]
      simp only [show Q + (a + i) ≤ N from by omega, show a + i ≤ N from by omega,
        true_and]
    rw [sums] at shifted
    have hc := head.2
    omega
  constructor
  · intro shiftedItem
    have above' := shiftedItem.above (Q + H) (by omega) (by omega)
    have hc := head.2
    change wordHeight (wordX A) (wordY A) (Q + H) = 1 at hc
    omega
  · let r := Nat.find mism
    obtain ⟨ra, rH, bad⟩ : a ≤ r ∧ r ≤ H ∧
        ¬(wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r) := Nat.find_spec mism
    refine ⟨r, ra, rH, bad, ?_⟩
    intro k ak kr
    by_contra badk
    exact Nat.find_min mism kr ⟨ak, by omega, badk⟩

/-- If the initial cut fails, the common physical item is incompatible with translating it as
one item across the real head cut, on either word. Both words nevertheless have an actual common
post-head stop and literal continuation; that between-word literal tail is a different fact. -/
theorem tied_crossing_item_head_obstruction {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) (notCut : ¬IsCut F H) :
    ∃ a z e, 1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
      IsPositiveItem (wordX F) (wordY F) a z ∧ IsPositiveItem (wordX B) (wordY B) a z ∧
      ¬IsPositiveItem (wordX F) (wordY F) (Q + a) (Q + z) ∧
      ¬IsPositiveItem (wordX B) (wordY B) (Q + a) (Q + z) ∧
      (∃ r, a ≤ r ∧ r ≤ H ∧
        ¬(wordX F (Q + r) = wordX F r ∧ wordY F (Q + r) = wordY F r) ∧
        ∀ k, a ≤ k → k < r → wordX F (Q + k) = wordX F k ∧ wordY F (Q + k) = wordY F k) ∧
      (∃ r, a ≤ r ∧ r ≤ H ∧
        ¬(wordX B (Q + r) = wordX B r ∧ wordY B (Q + r) = wordY B r) ∧
        ∀ k, a ≤ k → k < r → wordX B (Q + k) = wordX B k ∧ wordY B (Q + k) = wordY B k) ∧
      Q - 1 ≤ e ∧ H ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      ∀ k, H < k → k ≤ e → wordX F (Q + k) = wordX B (Q + k) ∧
        wordY F (Q + k) = wordY B (Q + k) := by
  obtain ⟨_, cuts | ⟨a, z, _, a1, aH, Hz, zQ, width, itemF, itemB, zN, literal⟩⟩ :=
    tied_initial_cut_or_shared_item S
  · exact (notCut cuts.1).elim
  have oF := crossing_item_first_head_mismatch h.left h.span_left S.Q0 aH Hz headF itemF
  have oB := crossing_item_first_head_mismatch h.right h.span_right S.Q0 aH Hz headB itemB
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  obtain ⟨e₀, He, te, eQ, stop⟩ := stop_exists S dvd_rfl headF headB (by omega)
  obtain ⟨e, He', te', ee, f, b, words⟩ :=
    literal_tail layer S.zero S.one sp dvd_rfl S.tP S.lag le_rfl headF headB He te eQ stop
  exact ⟨a, z, e, a1, aH, Hz, zQ, itemF, itemB, oF.1, oB.1, oF.2, oB.2,
    te', He', lt_of_le_of_lt ee eQ, f, b, words⟩

/-- The crossing-item branch still supplies both actual ordered tests on a stopped post-head
interval. This is weaker than `NaturalHead.continuation` and assumes neither an initial cut
nor a within-word translation. -/
theorem tied_crossing_item_fitted_tests {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) (notCut : ¬IsCut F H) :
    ∃ a z, 1 ≤ a ∧ a ≤ H ∧ H < z ∧ z ≤ Q - 1 ∧
      IsPositiveItem (wordX F) (wordY F) a z ∧ IsPositiveItem (wordX B) (wordY B) a z ∧
      ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
        ∀ j, Q + (H + 1) ≤ j → j ≤ Q + e →
          ∃ (R : ∀ i k, i + k + H < N → ent h.xM i k = 0),
          let D := h.board H R
          (∑ u ∈ Finset.range (N + H + 1),
            D.arms H (j - Q - H) (H + 1) (H + 1) (j - Q) u) +
              quadPart D.X (H + 1) (N - (j - Q)) (N - (H + 1)) = 0 ∧
          (∑ u ∈ Finset.range (N + H + 1),
            D.arms (Q + H) (j - Q - H) (H + 1) (Q + (H + 1)) j u) +
              quadPart D.X (Q + (H + 1)) (N - j) (N - (H + 1)) = 0 := by
  obtain ⟨_, cuts | ⟨a, z, Hq, a1, aH, Hz, zQ, width, itemF, itemB, zN, literal⟩⟩ :=
    tied_initial_cut_or_shared_item S
  · exact (notCut cuts.1).elim
  have S' : StopData h φ m Q Q H (H + 1) :=
    { S with
      tP := Hq
      vanish := fun i j iQ jQ high top => S.vanish i j iQ jQ high (by omega) }
  obtain ⟨e, he, eQ, f, b, first, tests⟩ := tied_first_inside_ordered_tests S' headF headB
  refine ⟨a, z, a1, aH, Hz, zQ, itemF, itemB, e, he, eQ, f, b, ?_⟩
  intro j jlo jhi
  obtain ⟨R, _, _, a0, a1, _⟩ := tests j jlo jhi
  exact ⟨R, a0, a1⟩

end SkewExistenceAyb.OneShort
