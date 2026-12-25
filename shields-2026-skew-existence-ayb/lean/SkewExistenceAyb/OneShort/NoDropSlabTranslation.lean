/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropNextSlab

/-! Translation across the actual next stop, on the exterior of the stopped slab. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- Private rows through the actual next stop have zero initial-to-translated discrepancy
beyond that stop, provided the initial word is also cut at the corresponding offset. The
initial cut is an independent fit hypothesis, not a conclusion of the stopped-head construction. -/
theorem tied_first_row_beyond_next_cut {F B : Diagram} {N m Q H : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H (H + 1))
    (headF : IsCut F (Q + H)) (headB : IsCut B (Q + H)) :
    ∃ e, H + 1 ≤ e ∧ e < Q + H ∧ IsCut F (Q + e) ∧ IsCut B (Q + e) ∧
      (∀ r, H < r → r < e → ¬IsCut F (Q + r)) ∧
      (∀ r, H < r → r ≤ e → wordX F (Q + r) = wordX B (Q + r) ∧
        wordY F (Q + r) = wordY B (Q + r)) ∧
      (IsCut F e → ∀ r j, H < r → r ≤ e → r < Q → Q + e < j → j ≤ N →
        ent (cM h.left h.span_left) (Q + r) (N - j)
          - ent (cM h.left h.span_left) r (N - (j - Q)) = 0 ∧
        ent (cM h.right h.span_right) (Q + r) (N - j)
          - ent (cM h.right h.span_right) r (N - (j - Q)) = 0) := by
  obtain ⟨e, he, eQ, cutF, cutB, first, words, -, -, priv, _⟩ :=
    tied_first_next_slab S headF headB
  refine ⟨e, he, eQ, cutF, cutB, first, words, ?_⟩
  intro initial r j hr re rq after jN
  have near : ent (cM h.left h.span_left) r (N - (j - Q)) = 0 :=
    cM_eq_zero_of_cut h.left h.span_left initial (by omega) (by omega) (by omega)
  have farF : ent (cM h.left h.span_left) (Q + r) (N - j) = 0 :=
    cM_eq_zero_of_cut h.left h.span_left cutF (by omega) after jN
  have farB : ent (cM h.right h.span_right) (Q + r) (N - j) = 0 :=
    cM_eq_zero_of_cut h.right h.span_right cutB (by omega) after jN
  have room := S.room
  have span := S.span
  have ht := S.tP
  have low : ent h.xM r (N - (j - Q)) = 0 :=
    rows_below_lag h (D := Q) (by omega) S.lag rq _
  rw [h.ent_xM, sub_eq_zero] at low
  rw [farF, near, sub_self, farB, low, near, sub_self, and_self]

end SkewExistenceAyb.OneShort
