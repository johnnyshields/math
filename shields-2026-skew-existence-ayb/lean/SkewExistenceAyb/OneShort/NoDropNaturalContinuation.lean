/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NaturalStop
import SkewExistenceAyb.Placements.TwoOffsetsStatement
import SkewExistenceAyb.Caps.Labels

/-! The real stopped continuation and the missing within-word comparison. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- A real translated stop and an initial cut determine the continuation clause, once the
within-word letters through that stop have been compared. -/
theorem continuation_of_real_stop {A : Diagram} {N Q H e : ℕ}
    (spanA : span A = N) (Q0 : 0 < Q)
    (He : H ≤ e) (Qe : Q ≤ e + 1) (fit : Q + e < N)
    (initial : IsCut A H) (head : IsCut A (Q + H)) (stop : IsCut A (Q + e))
    (translated : ∀ k, H < k → k ≤ e →
      wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k) :
    ∃ L, H < L ∧ Q ≤ L ∧ Q + L ≤ N ∧ IsCut A (L - 1) ∧
      (∀ k, H < k → k < L → wordX A (Q + k) = wordX A k ∧
        wordY A (Q + k) = wordY A k) ∧
      ∀ a z, IsPositiveItem (wordX A) (wordY A) a z → a < Q → z < L := by
  have height : ∀ k, H ≤ k → k ≤ e → heightB A (Q + k) = heightB A k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact head.2.trans initial.2.symm
    | succ k hk ih =>
      intro ke
      have w := translated (k + 1) (by omega) ke
      rw [← Nat.add_assoc] at w
      change wordHeight (wordX A) (wordY A) (Q + (k + 1)) =
        wordHeight (wordX A) (wordY A) (k + 1)
      rw [show Q + (k + 1) = (Q + k) + 1 by omega, wordHeight_succ,
        wordHeight_succ, w.1, w.2]
      have prev := ih (by omega)
      change wordHeight (wordX A) (wordY A) (Q + k) = wordHeight (wordX A) (wordY A) k at prev
      rw [prev]
  have cut : IsCut A e := ⟨by rw [spanA]; omega, (height e He le_rfl).symm.trans stop.2⟩
  refine ⟨e + 1, by omega, Qe, by omega, by simpa using cut, ?_, ?_⟩
  · intro k h1 h2
    exact translated k h1 (by omega)
  · intro a z item aQ
    by_contra bad
    have az : a ≤ e := by omega
    have ez : e < z := by omega
    have h := item.above e az ez
    have hc := cut.2
    change wordHeight (wordX A) (wordY A) e = 1 at hc
    omega

/-- At the tied cutoff `Q-1`, both physical words have the same real stopped continuation.
For either word, an initial cut and its own translated letters through that stop supply exactly
its `NaturalHead.continuation` field.  The first failed within-word comparison is exhibited,
not replaced by the between-word literal agreement. -/
theorem tied_stop_continuation_or_first_difference {F B : Diagram} {N m Q H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q H (Q - 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, Q - 1 ≤ e ∧ H ≤ e ∧ e < Q + H ∧
      IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ k, H < k → k ≤ e → wordX F (Q + k) = wordX B (Q + k) ∧
        wordY F (Q + k) = wordY B (Q + k)) ∧
      (∀ k, H < k → k ≤ e → k < Q →
        ((k ∈ boundaryY F ↔ Q + k ∈ boundaryY F) ↔
          (k ∈ boundaryY B ↔ Q + k ∈ boundaryY B)) ∧
        ((k ∈ boundaryX F ↔ Q + k ∈ boundaryX F) ↔
          (k ∈ boundaryX B ↔ Q + k ∈ boundaryX B))) ∧
      ∀ A, (A = F ∨ A = B) →
        ((IsCut A H →
          (∀ k, H < k → k ≤ e → wordX A (Q + k) = wordX A k ∧
            wordY A (Q + k) = wordY A k) →
          ∃ L, H < L ∧ Q ≤ L ∧ Q + L ≤ N ∧ IsCut A (L - 1) ∧
            (∀ k, H < k → k < L → wordX A (Q + k) = wordX A k ∧
              wordY A (Q + k) = wordY A k) ∧
            ∀ a z, IsPositiveItem (wordX A) (wordY A) a z → a < Q → z < L) ∧
        (¬(∀ k, H < k → k ≤ e → wordX A (Q + k) = wordX A k ∧
          wordY A (Q + k) = wordY A k) →
          ∃ r, H < r ∧ r ≤ e ∧
            ¬(wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r) ∧
            ∀ k, H < k → k < r → wordX A (Q + k) = wordX A k ∧
              wordY A (Q + k) = wordY A k)) := by
  classical
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have HQ := S.HP
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  obtain ⟨e₀, He, te, eQ, stop⟩ := stop_exists S dvd_rfl headF headB (by omega)
  obtain ⟨e, He', te', ee, cutF, cutB, words⟩ :=
    literal_tail layer S.zero S.one sp dvd_rfl S.tP S.lag le_rfl headF headB He te eQ stop
  have stopN : Q + e < N := h.span_left ▸ cutF.1
  refine ⟨e, te', He', lt_of_le_of_lt ee eQ, cutF, cutB, words, ?_, ?_⟩
  · intro k hk ke kQ
    have initial := Caps.labels_eq_iff.mp
      (Caps.labels_of_uA_eq h.left h.right (c := Q - 1)
        (by rw [h.span_left]; omega) (by rw [h.span_right]; omega)
        (fun i hi => S.lag i (by omega))) k (by omega)
    simp only [zero_add] at initial
    have w := words k hk ke
    have nextY : Q + k ∈ boundaryY F ↔ Q + k ∈ boundaryY B := by
      simp [mem_boundaryY_iff, h.span_left, h.span_right, w.2]
    have nextX : Q + k ∈ boundaryX F ↔ Q + k ∈ boundaryX B := by
      simp [mem_boundaryX_iff, h.span_left, h.span_right, w.1]
    exact ⟨iff_congr initial.1 nextY, iff_congr initial.2 nextX⟩
  · intro A which
    constructor
    · intro init trans
      rcases which with rfl | rfl
      · exact continuation_of_real_stop h.span_left Q0 He' (by omega) stopN init headF cutF trans
      · exact continuation_of_real_stop h.span_right Q0 He' (by omega) stopN init headB cutB trans
    · intro fail
      have ex : ∃ r, H < r ∧ r ≤ e ∧
          ¬(wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r) := by
        by_contra none
        apply fail
        intro k hk ke
        by_contra bad
        exact none ⟨k, hk, ke, bad⟩
      let r := Nat.find ex
      obtain ⟨rH, re, bad⟩ : H < r ∧ r ≤ e ∧
          ¬(wordX A (Q + r) = wordX A r ∧ wordY A (Q + r) = wordY A r) := Nat.find_spec ex
      refine ⟨r, rH, re, bad, ?_⟩
      intro k kH kr
      by_contra badk
      exact Nat.find_min ex kr ⟨kH, by omega, badk⟩

end SkewExistenceAyb.OneShort
