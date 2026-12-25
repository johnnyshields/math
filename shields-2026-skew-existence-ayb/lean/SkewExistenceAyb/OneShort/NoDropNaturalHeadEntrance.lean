/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropFourHeadingInput
import SkewExistenceAyb.OneShort.NoDropPostHeadInteriorArm

/-! The tied empty-square natural-head entrance under the full no-drop inputs. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- Full tied `NoDropReadStatement` inputs in the `CaseA` branch give four owner-head cuts,
the physical high rows, and either the two direct initial cuts or a literal common initial
item.  Its intrinsic diagrams are translates, so the smaller nonrotation induction cannot be
applied directly to that actual item pair. -/
theorem no_drop_caseA_full_entrance {F B : Diagram} {N m n Q t q₀ d : ℕ}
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
    ∃ Ψ : PowerSeries HField,
      StopData h Ψ m Q Q (N - m) (Q - 1) ∧
      0 < N - m ∧ N - m < Q ∧ ((m - n : ℕ) : ℤ) < d ∧ 5 * Q ≤ m ∧
      (∀ w, 0 < w → w < Q → ∀ j ≤ N, ent h.xM (Q + w) j = 0) ∧
      (∀ A, A = F ∨ A = B ∨ A = rotate F ∨ A = rotate B →
        IsCut A (Q - 1) ∧ IsCut A (Q + (N - m))) ∧
      ((IsCut F (N - m) ∧ IsCut B (N - m)) ∨
        ∃ (a z : ℕ) (D E : Diagram), ItemOf F a (z - a) D ∧ ItemOf B a (z - a) E ∧
          1 ≤ a ∧ a ≤ N - m ∧ N - m < z ∧ z ≤ Q - 1 ∧ z < N ∧
          IsPositiveItem (wordX F) (wordY F) a z ∧
          IsPositiveItem (wordX B) (wordY B) a z ∧
          span D = z - a ∧ span E = z - a ∧ z - a < N ∧
          IsTranslate D E ∧ ¬IsNonrotationPair D E ∧
          ent (cM h.left h.span_left) a (N - z) ≠ 0 ∧
          ent (cM h.right h.span_right) a (N - z) =
            ent (cM h.left h.span_left) a (N - z) ∧
          ¬NaturalHead F N Q (N - m) Q ∧ ¬NaturalHead B N Q (N - m) Q) := by
  obtain ⟨Ψ, S, fourCuts, crossing⟩ :=
    four_heading_caseA_cuts_or_crossing mN nm data ch low h0 h1 gcd norm empty
  have rows := caseA_physical_rows_through_lag FM OB pair mN nm lose data interior ch low h0 h1
    gcd norm empty
  have Q0 := S.Q0
  have sp := S.span
  have room := S.room
  have five : 5 * Q ≤ m := by
    have f := T.five
    exact_mod_cast f
  refine ⟨Ψ, S, by omega, S.HP, T.H_lt, five, rows, fourCuts, ?_⟩
  obtain ⟨sameCut, cuts | ⟨a, z, Hq, a1, aH, Hz, zQ, width, itemF, itemB, zN, words⟩⟩ :=
    tied_initial_cut_or_shared_item S
  · exact Or.inl cuts
  right
  obtain ⟨D, I⟩ := exists_itemOf h.left itemF (by rw [h.span_left]; exact zN)
  obtain ⟨E, J⟩ := exists_itemOf h.right itemB (by rw [h.span_right]; exact zN)
  have trans : IsTranslate D E := by
    apply isTranslate_of_words I.connected J.connected (I.span_eq.trans J.span_eq.symm)
    intro k hk
    have kl : k ≤ z - a := by rwa [I.span_eq] at hk
    have w := words (a + k) (by omega)
    exact ⟨by rw [J.wordX_eq k kl, I.wordX_eq k kl, w.1],
      by rw [J.wordY_eq k kl, I.wordY_eq k kl, w.2]⟩
  have nonrot : ¬IsNonrotationPair D E := fun p => p.not_same trans
  have extNe : ent (cM h.left h.span_left) a (N - z) ≠ 0 := by
    have ex := I.extreme_ne_zero h.left h.span_left
    rwa [show a + (z - a) = z by omega] at ex
  have eq : ent (cM h.right h.span_right) a (N - z) =
      ent (cM h.left h.span_left) a (N - z) := by
    have x := rows_below_lag h (D := Q) (by omega) S.lag (show a < Q by omega) (N - z)
    rwa [h.ent_xM, sub_eq_zero] at x
  have notCut : ¬IsCut F (N - m) := by
    intro c
    have above := itemF.above (N - m) aH Hz
    have atCut := c.2
    change wordHeight (wordX F) (wordY F) (N - m) = 1 at atCut
    omega
  obtain ⟨notF, notB, _⟩ := crossing notCut
  exact ⟨a, z, D, E, I, J, a1, aH, Hz, zQ, zN, itemF, itemB, I.span_eq, J.span_eq,
    by omega, trans, nonrot, extNe, eq, notF, notB⟩

end SkewExistenceAyb.OneShort
