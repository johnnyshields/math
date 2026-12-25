/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropCutPresentContinuation

/-! The initial cut follows from the actual stopped-union tail. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The translated tail transports height increments between the two genuine cuts.  Positivity
at the two fitted interior points forces the independent initial cut at `H`. -/
theorem initial_cut_of_translated_tail {A : Diagram} {N Q H : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N) (Q0 : 0 < Q) (HQ : H < Q)
    (fit : Q + (Q - 1) < N) (before : IsCut A (Q - 1)) (head : IsCut A (Q + H))
    (tail : ∀ k, H < k → k < Q →
      wordX A (Q + k) = wordX A k ∧ wordY A (Q + k) = wordY A k) : IsCut A H := by
  have heights : ∀ k, H ≤ k → k < Q →
      heightB A (Q + k) + heightB A H = heightB A k + 1 := by
    intro k Hk
    induction k, Hk using Nat.le_induction with
    | base =>
      intro _
      rw [head.2]
      ring
    | succ k Hk ih =>
      intro kQ
      have letters := tail (k + 1) (by omega) kQ
      rw [← Nat.add_assoc] at letters
      have prev := ih (by omega)
      change wordHeight (wordX A) (wordY A) (Q + (k + 1)) + heightB A H =
        wordHeight (wordX A) (wordY A) (k + 1) + 1
      rw [show Q + (k + 1) = Q + k + 1 by omega, wordHeight_succ, wordHeight_succ,
        letters.1, letters.2]
      change wordHeight (wordX A) (wordY A) (Q + k) + heightB A H =
        wordHeight (wordX A) (wordY A) k + 1 at prev
      omega
  have last := heights (Q - 1) (by omega) (by omega)
  have posHead : 0 < heightB A H :=
    (closedWord_wordX_wordY hA).height_pos H (by rw [spanA]; omega)
  have posLast : 0 < heightB A (Q + (Q - 1)) :=
    (closedWord_wordX_wordY hA).height_pos _ (by rw [spanA]; exact fit)
  have beforeH := before.2
  refine ⟨by rw [spanA]; omega, ?_⟩
  omega

/-- The full same-table `CaseA` entrance produces both direct initial cuts and then both
`NaturalHead` structures, without assuming the cuts or any within-head translation. -/
theorem caseA_direct_initial_cuts_and_heads {F B : Diagram} {N m n Q t q₀ d : ℕ}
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
    IsCut F (N - m) ∧ IsCut B (N - m) ∧
      NaturalHead F N Q (N - m) Q ∧ NaturalHead B N Q (N - m) Q ∧
      ((m - n : ℕ) : ℤ) < d := by
  obtain ⟨Ψ, S, _, HQ, displacement, five, rows, cuts, _⟩ :=
    no_drop_caseA_full_entrance FM OB pair mN nm lose data interior ch low h0 h1 gcd norm T empty
  have fcuts := cuts F (Or.inl rfl)
  have bcuts := cuts B (Or.inr (Or.inl rfl))
  obtain ⟨e, eQ, He, bound, fstop, bstop, containedF, containedB, compared⟩ :=
    stopped_union_within_word_below_lag S fcuts.2 bcuts.2 five rows
  have fit : Q + (Q - 1) < N := by omega
  have initF : IsCut F (N - m) := initial_cut_of_translated_tail h.left h.span_left S.Q0 HQ fit
    fcuts.1 fcuts.2 (fun k hk kQ => (compared k hk kQ).1)
  have initB : IsCut B (N - m) := initial_cut_of_translated_tail h.right h.span_right S.Q0 HQ fit
    bcuts.1 bcuts.2 (fun k hk kQ => (compared k hk kQ).2)
  obtain ⟨e', _, _, _, _, _, _, _, _, natF, natB, _, _⟩ :=
    caseA_cut_present_continuation_below_lag FM OB pair mN nm lose data interior ch low h0 h1 gcd
      norm T empty initF initB
  exact ⟨initF, initB, natF, natB, displacement⟩

end SkewExistenceAyb.OneShort
