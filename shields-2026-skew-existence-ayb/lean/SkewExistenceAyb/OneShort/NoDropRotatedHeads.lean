/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropInitialCutOfUnion
import SkewExistenceAyb.Induction.Heights

/-! The two turned natural heads on the same physical carrier. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

private theorem rotated_cut {A : Diagram} {N k : ℕ} (hA : IsConnectedSkew A)
    (spanA : span A = N) (kN : k < N) (cut : IsCut A (N - k - 1)) : IsCut (rotate A) k := by
  refine ⟨by rw [span_rotate, spanA]; exact kN, ?_⟩
  rw [Caps.height_rotate hA (by rw [spanA]; exact kN), spanA]
  exact cut.2

/-- Swapping the two rotated words returns the same physical difference table.  With the true
reflected cuts it also transports the stopping data, including the actual rotated input lag. -/
theorem rotated_swapped_stop_data {F B : Diagram} {N m Q H t : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q H t)
    (beforeB : IsCut B (Q - 1)) (headB : IsCut B (Q + H))
    (rotBeforeB : IsCut (rotate B) (Q - 1)) :
    StopData h.rot.swap φ m Q Q H t ∧
      (∀ i j, ent h.rot.swap.xM i j = ent h.xM i j) := by
  have same : ∀ i j, ent h.rot.swap.xM i j = ent h.xM i j := fun i j => by
    rw [h.rot.ent_swap, h.ent_rot, neg_neg]
  have sameFun : ent h.rot.swap.xM = ent h.xM := funext fun i => funext fun j => same i j
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have HQ := S.HP
  have rotFarLo : IsCut (rotate B) (m - Q - 1) := by
    apply rotated_cut h.right h.span_right (by omega)
    simpa only [show N - (m - Q - 1) - 1 = Q + H by omega] using headB
  have rotFarHi : IsCut (rotate B) (m - Q + H) := by
    apply rotated_cut h.right h.span_right (by omega)
    simpa only [show N - (m - Q + H) - 1 = Q - 1 by omega] using beforeB
  have rotLag : ∀ k < Q, uA h.rot.swap.left k = uA h.rot.swap.right k := by
    intro k kQ
    change uA (isConnectedSkew_rotate h.right) k = uA (isConnectedSkew_rotate h.left) k
    exact (Coefficient.uA_rotate_agree h (by omega) S.lag k kQ).symm
  refine ⟨?_, same⟩
  exact
    { zero := S.zero
      one := S.one
      span := S.span
      HP := S.HP
      PQ := S.PQ
      Pm := S.Pm
      Q0 := S.Q0
      room := S.room
      tP := S.tP
      below := by simpa only [sameFun] using S.below
      period := by simpa only [sameFun] using S.period
      lead := by simpa only [sameFun] using S.lead
      vanish := by simpa only [sameFun] using S.vanish
      low := S.low
      lag := rotLag
      headLo := rotBeforeB
      farLo := rotFarLo
      farHi := rotFarHi
      active := by simpa only [sameFun] using S.active }

/-- The tied `CaseA` entrance supplies all four actual `NaturalHead` instances required by the
natural-head placement of `lem:two-offsets`.  It does not supply that lemma's other list or
zero-changing hypotheses. -/
theorem caseA_four_natural_heads {F B : Diagram} {N m n Q t q₀ d : ℕ}
    {h : Coequal F B N} {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {G : ℤ → HField}
    (FM : FirstMarkBelow N) (OB : OrientedBelow N) (pair : IsNonrotationPair F B)
    (mN : m < N) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (ch : Changed (ent h.xM) (ent h.turn.xM) X' Y')
    (low : ∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j ≤ N → X' i j = 0)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ))
    (norm : ∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0)
    (T : TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
      (boxX X' m φ) (boxY Y' m φ (m - n)))
    (empty : CaseA (boxX X' m φ) (m : ℤ) Q Q) :
    NaturalHead F N Q (N - m) Q ∧ NaturalHead B N Q (N - m) Q ∧
      NaturalHead (rotate F) N Q (N - m) Q ∧ NaturalHead (rotate B) N Q (N - m) Q ∧
      (∀ k < Q, uA h.rot.swap.left k = uA h.rot.swap.right k) ∧
      uA h.rot.swap.left Q ≠ uA h.rot.swap.right Q ∧
      2 * Q + 3 * Q + (N - m) ≤ N ∧ ((m - n : ℕ) : ℤ) < d := by
  obtain ⟨Ψ, S, _, HQ, displacement, five, rows, cuts, _⟩ :=
    no_drop_caseA_full_entrance FM OB pair mN nm lose data interior ch low h0 h1 gcd norm T empty
  obtain ⟨_, _, directF, directB, _⟩ :=
    caseA_direct_initial_cuts_and_heads FM OB pair mN nm lose data interior ch low h0 h1 gcd norm T empty
  have beforeB := (cuts B (Or.inr (Or.inl rfl))).1
  have headB := (cuts B (Or.inr (Or.inl rfl))).2
  have rotBeforeB := (cuts (rotate B) (Or.inr (Or.inr (Or.inr rfl)))).1
  have rotHeadB := (cuts (rotate B) (Or.inr (Or.inr (Or.inr rfl)))).2
  have rotBeforeF := (cuts (rotate F) (Or.inr (Or.inr (Or.inl rfl)))).1
  have rotHeadF := (cuts (rotate F) (Or.inr (Or.inr (Or.inl rfl)))).2
  obtain ⟨Srot, same⟩ := rotated_swapped_stop_data S beforeB headB rotBeforeB
  have lag : IsLag h.left h.right Q :=
    ⟨by rw [h.span_left]; omega, fun k hk => (data.lag_eq k hk).symm, data.lag_ne.symm⟩
  have rotatedLag := IsLag.rotate h.left h.right h.schur lag
  have rotatedNe : uA h.rot.swap.left Q ≠ uA h.rot.swap.right Q := by
    change uA (isConnectedSkew_rotate h.right) Q ≠ uA (isConnectedSkew_rotate h.left) Q
    exact rotatedLag.differ
  have rowsRot : ∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.rot.swap.xM (Q + w) j = 0 := by
    intro w w0 wQ j jN
    rw [same]
    exact rows w w0 wQ j jN
  obtain ⟨e, eQ, He, bound, stopB, stopF, containedB, containedF, compared⟩ :=
    stopped_union_within_word_below_lag Srot rotHeadB rotHeadF five rowsRot
  have fit : Q + (Q - 1) < N := by omega
  have initB : IsCut (rotate B) (N - m) :=
    initial_cut_of_translated_tail h.rot.swap.left h.rot.swap.span_left S.Q0 HQ fit
      rotBeforeB rotHeadB (fun k hk kQ => (compared k hk kQ).1)
  have initF : IsCut (rotate F) (N - m) :=
    initial_cut_of_translated_tail h.rot.swap.right h.rot.swap.span_right S.Q0 HQ fit
      rotBeforeF rotHeadF (fun k hk kQ => (compared k hk kQ).2)
  have continuation : ∀ A, A = rotate B ∨ A = rotate F →
      ∃ L, N - m < L ∧ Q ≤ L ∧ Q + L ≤ N ∧ IsCut A (L - 1) ∧
        (∀ k, N - m < k → k < L → wordX A (Q + k) = wordX A k ∧
          wordY A (Q + k) = wordY A k) ∧
        ∀ a z, IsPositiveItem (wordX A) (wordY A) a z → a < Q → z < L := by
    intro A which
    have before : IsCut A (Q - 1) := by
      rcases which with rfl | rfl
      · exact rotBeforeB
      · exact rotBeforeF
    have compareA : ∀ k, N - m < k → k < Q →
        wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k := by
      intro k hk kQ
      rcases which with rfl | rfl
      · exact (compared k hk kQ).1
      · exact (compared k hk kQ).2
    refine ⟨Q, HQ, le_rfl, by omega, before, compareA, ?_⟩
    intro a z item aQ
    by_contra bad
    have above := item.above (Q - 1) (by omega) (by omega)
    have cut := before.2
    change wordHeight (wordX A) (wordY A) (Q - 1) = 1 at cut
    omega
  have rotatedB : NaturalHead (rotate B) N Q (N - m) Q :=
    { cut_before := rotBeforeB.2
      cut_after := rotHeadB.2
      initial_cut := initB.2
      contained := containedB
      continuation := continuation _ (Or.inl rfl) }
  have rotatedF : NaturalHead (rotate F) N Q (N - m) Q :=
    { cut_before := rotBeforeF.2
      cut_after := rotHeadF.2
      initial_cut := initF.2
      contained := containedF
      continuation := continuation _ (Or.inr rfl) }
  exact ⟨directF, directB, rotatedF, rotatedB, Srot.lag, rotatedNe, by omega, displacement⟩

end SkewExistenceAyb.OneShort
