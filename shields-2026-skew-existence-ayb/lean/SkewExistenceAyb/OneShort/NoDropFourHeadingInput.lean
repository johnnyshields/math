/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropSettledStop
import SkewExistenceAyb.OneShort.NoDropInitialCut
import SkewExistenceAyb.OneShort.NoDropCrossingItem
import SkewExistenceAyb.Placements.TwoCapsExteriorStops
import SkewExistenceAyb.Placements.TwoOffsetsStatement

/-! Actual signed readings and the first physical placement gate. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The four actual comparisons `(F,B)`, `(B,F)`, `(B*,F*)`, `(F*,B*)`
carry the signs `(X,Y)`, `(-X,Y)`, `(X,-Y)`, `(-X,-Y)`. -/
theorem four_actual_reading_signs {F B : Diagram} {N : ℕ} (h : Coequal F B N) :
    ∀ i j,
      ent h.swap.xM i j = -ent h.xM i j ∧
      ent h.swap.turn.xM i j = ent h.turn.xM i j ∧
      ent h.rot.swap.xM i j = ent h.xM i j ∧
      ent h.rot.swap.turn.xM i j = -ent h.turn.xM i j ∧
      ent h.rot.xM i j = -ent h.xM i j ∧
      ent h.rot.turn.xM i j = -ent h.turn.xM i j := by
  intro i j
  have swapY : h.swap.turn.xM = h.turn.xM :=
    TwoCapsExteriorStops.swapped_turn_matrix h
  have rotSwapY : h.rot.swap.turn.xM = h.rot.turn.xM :=
    TwoCapsExteriorStops.swapped_turn_matrix h.rot
  have rotTurn : h.rot.turn = h.turn.rot := Subsingleton.elim _ _
  refine ⟨h.ent_swap i j, ?_, ?_, ?_, h.ent_rot i j, ?_⟩
  · rw [swapY]
  · rw [h.rot.ent_swap, h.ent_rot, neg_neg]
  · rw [rotSwapY, rotTurn, h.turn.ent_rot]
  · rw [rotTurn, h.turn.ent_rot]

/-- A real cut turns into the reflected real cut. -/
private theorem cut_rotate_of_reflected {A : Diagram} {N k : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N) (kN : k < N)
    (cut : IsCut A (N - k - 1)) : IsCut (rotate A) k := by
  refine ⟨by rw [span_rotate, spanA]; exact kN, ?_⟩
  rw [Caps.height_rotate hA (by rw [spanA]; exact kN), spanA]
  exact cut.2

/-- On the actual `CaseA` physical stop the before/after cuts exist on all four words.
If the initial cut fails, the first `NaturalHead` placement field already fails on both
direct words; the actual common crossing item is retained. -/
theorem four_heading_caseA_cuts_or_crossing {F B : Diagram} {N m n Q t q₀ : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    (mN : m < N) (nm : n ≤ m) (data : Entry h m n Q t Q q₀)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) :
    ∃ Ψ : PowerSeries HField, StopData h Ψ m Q Q (N - m) (Q - 1) ∧
      (∀ A, A = F ∨ A = B ∨ A = rotate F ∨ A = rotate B →
        IsCut A (Q - 1) ∧ IsCut A (Q + (N - m))) ∧
      (¬IsCut F (N - m) →
        ¬NaturalHead F N Q (N - m) Q ∧ ¬NaturalHead B N Q (N - m) Q ∧
        ∃ a z, 1 ≤ a ∧ a ≤ N - m ∧ N - m < z ∧ z ≤ Q - 1 ∧
          IsPositiveItem (wordX F) (wordY F) a z ∧
          IsPositiveItem (wordX B) (wordY B) a z ∧
          (∃ r, a ≤ r ∧ r ≤ N - m ∧
            ¬(wordX F (Q + r) = wordX F r ∧ wordY F (Q + r) = wordY F r) ∧
            ∀ k, a ≤ k → k < r → wordX F (Q + k) = wordX F k ∧
              wordY F (Q + k) = wordY F k) ∧
          (∃ r, a ≤ r ∧ r ≤ N - m ∧
            ¬(wordX B (Q + r) = wordX B r ∧ wordY B (Q + r) = wordY B r) ∧
            ∀ k, a ≤ k → k < r → wordX B (Q + k) = wordX B k ∧
              wordY B (Q + k) = wordY B k)) := by
  obtain ⟨Ψ, S, headF, headB⟩ := no_drop_caseA_settled_stop mN nm data ch low h0 h1 gcd norm empty
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have HQ := S.HP
  have layer : LeadingLayer h Ψ m Q := ⟨S.lead, S.period⟩
  have beforeB := (cut_transfer layer S.zero S.one sp HQ dvd_rfl le_rfl
    (Or.inl rfl) (by omega) (Or.inl S.headLo)).2
  have farQ : Q ∣ m - Q := Nat.dvd_sub S.Pm dvd_rfl
  have farLo := cut_transfer layer S.zero S.one sp HQ farQ (by omega)
    (Or.inl rfl) (by omega) (Or.inl S.farLo)
  have farHi := cut_transfer layer S.zero S.one sp HQ farQ (by omega)
    (Or.inr rfl) (by omega) (Or.inl S.farHi)
  have rotFbefore : IsCut (rotate F) (Q - 1) := by
    apply cut_rotate_of_reflected h.left h.span_left (by omega)
    simpa only [show N - (Q - 1) - 1 = m - Q + (N - m) by omega] using farHi.1
  have rotBbefore : IsCut (rotate B) (Q - 1) := by
    apply cut_rotate_of_reflected h.right h.span_right (by omega)
    simpa only [show N - (Q - 1) - 1 = m - Q + (N - m) by omega] using farHi.2
  have rotFafter : IsCut (rotate F) (Q + (N - m)) := by
    apply cut_rotate_of_reflected h.left h.span_left (by omega)
    simpa only [show N - (Q + (N - m)) - 1 = m - Q - 1 by omega] using farLo.1
  have rotBafter : IsCut (rotate B) (Q + (N - m)) := by
    apply cut_rotate_of_reflected h.right h.span_right (by omega)
    simpa only [show N - (Q + (N - m)) - 1 = m - Q - 1 by omega] using farLo.2
  refine ⟨Ψ, S, ?_, ?_⟩
  · intro A which
    rcases which with rfl | rfl | rfl | rfl
    · exact ⟨S.headLo, headF⟩
    · exact ⟨beforeB, headB⟩
    · exact ⟨rotFbefore, rotFafter⟩
    · exact ⟨rotBbefore, rotBafter⟩
  · intro notCut
    obtain ⟨same, cuts | ⟨a, z, Hq, a1, aH, Hz, zQ, width, itemF, itemB, zN, words⟩⟩ :=
      tied_initial_cut_or_shared_item S
    · exact (notCut cuts.1).elim
    refine ⟨?_, ?_, a, z, a1, aH, Hz, zQ, itemF, itemB, ?_, ?_⟩
    · intro H
      apply notCut
      exact ⟨by rw [h.span_left]; omega, H.initial_cut⟩
    · intro H
      apply notCut
      apply same.mpr
      exact ⟨by rw [h.span_right]; omega, H.initial_cut⟩
    · exact (crossing_item_first_head_mismatch h.left h.span_left Q0 aH Hz headF itemF).2
    · exact (crossing_item_first_head_mismatch h.right h.span_right Q0 aH Hz headB itemB).2

end SkewExistenceAyb.OneShort
