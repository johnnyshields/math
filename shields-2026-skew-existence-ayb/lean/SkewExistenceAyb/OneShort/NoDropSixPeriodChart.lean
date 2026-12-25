/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropLeastStepChart
import SkewExistenceAyb.Offsets.LongPlacement

/-! The first central-wide regime at the physical least step. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewGluing SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The true stop on both orientations confines a `Q+c`-wide item between the two `2Q`
margins. -/
theorem tied_Qwide_two_sided_margins {F B : Diagram} {m Q c b : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (Q - 1))
    (headF : NaturalHead F (m + c) Q c b)
    (headRotF : NaturalHead (rotate F) (m + c) Q c b)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < m + c) (wide : Q + c < y - x) :
    2 * Q ≤ x ∧ 2 * Q ≤ m + c - y := by
  have Q0 := S.Q0
  have sp := S.span
  have room := S.room
  have head : IsCut F (Q + c) := ⟨by rw [h.span_left]; omega, headF.cut_after⟩
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have mate : IsCut B (Q + c) := (cut_transfer layer S.zero S.one sp S.HP dvd_rfl le_rfl
    (Or.inr rfl) (by omega) (Or.inl head)).2
  have rotBefore : IsCut (rotate F) (Q - 1) :=
    ⟨by rw [span_rotate, h.span_left]; omega, headRotF.cut_before⟩
  have rotHead : IsCut (rotate F) (Q + c) :=
    ⟨by rw [span_rotate, h.span_left]; omega, headRotF.cut_after⟩
  let Sw := swapped_tied_stop_data S
  obtain ⟨Sr, _⟩ := rotated_swapped_stop_data Sw S.headLo head rotBefore
  have rotLayer : LeadingLayer h.swap.rot.swap φ m Q := ⟨Sr.lead, Sr.period⟩
  have rotMate : IsCut (rotate B) (Q + c) :=
    (cut_transfer rotLayer Sr.zero Sr.one Sr.span Sr.HP dvd_rfl le_rfl
      (Or.inr rfl) (by omega) (Or.inl rotHead)).2
  have left := tied_Qwide_item_starts_after_two_heads S head mate item yN wide
  have turned := DescLoad.isPositiveItem_turn h.left h.span_left item yN
  have yR : m + c - x < m + c := by have := item.one_le; omega
  have turnWide : Q + c < (m + c - x) - (m + c - y) := by omega
  have right := tied_Qwide_item_starts_after_two_heads Sr rotHead rotMate turned yR turnWide
  exact ⟨left, right⟩

/-- At `m=6Q`, a genuinely wider item is the unique central interval.  Its actual two
gauges are trivial through `Q-1`, and it is a legal `LongInterval` placement. -/
theorem tied_six_period_central_item {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < m + c) (wide : Q + c < y - x) :
    x = 2 * Q ∧ y = 4 * Q + c ∧
      LongInterval F (m + c) Q c Q ∧
      ∃ (A : Diagram) (I : ItemOf F (2 * Q) (2 * Q + c) A),
        (∀ s, 0 < s → s < Q → coeff s (I.nu h.left) = 0) ∧
        (∀ s, 0 < s → s < Q → coeff s (I.mu h.left) = 0) := by
  have Q0 := S.Q0
  let : NeZero Q := ⟨Nat.ne_of_gt Q0⟩
  obtain ⟨left, right⟩ := tied_Qwide_two_sided_margins S headF headRotF item yN wide
  obtain ⟨A, I⟩ := exists_itemOf h.left item (by rw [h.span_left]; exact yN)
  have pos : IsPositiveItem (wordX F) (wordY F) x (x + (y - x)) := by
    simpa only [Nat.add_sub_of_le item.lt.le] using item
  obtain ⟨aligned, congruent, long, nu, mu⟩ :=
    Offsets.long_item_alignment h SL OffsetGrowth.base I pos wide
  have xe : x = 2 * Q := by omega
  have ye : y = 4 * Q + c := by omega
  have place : LongInterval F (m + c) Q c Q := by
    refine ⟨x, y - x, pos, ?_, ?_, by omega, ?_, Or.inr ⟨rfl, long, by omega⟩⟩
    · simpa only [Nat.add_sub_of_le item.lt.le] using yN
    · intro a' l' pos' proper a'le lend
      have wide' : Q + c < (a' + l') - a' := by omega
      have ⟨lmargin, rmargin⟩ := tied_Qwide_two_sided_margins S headF headRotF pos' proper wide'
      constructor <;> omega
    · omega
  refine ⟨xe, ye, place, ?_⟩
  subst x
  subst y
  have I' : ItemOf F (2 * Q) (2 * Q + c) A := by
    simpa only [show 4 * Q + c - 2 * Q = 2 * Q + c by omega] using I
  have eqc : I'.connected = I.connected := Subsingleton.elim _ _
  refine ⟨A, I', ?_, ?_⟩
  · intro s s0 sQ
    change coeff s (uS I'.connected * (uS h.left)⁻¹) = 0
    rw [eqc]
    exact nu s s0 sQ
  · intro s s0 sQ
    change coeff s (uS (isConnectedSkew_rotate I'.connected) *
      (uS (isConnectedSkew_rotate h.left))⁻¹) = 0
    rw [eqc]
    exact mu s s0 sQ

/-- The central item has a genuine matched partner on the turned comparison. Smaller-span
induction applies only in the explicitly nonrotation alternative, and yields a chart of the
item, not a chart of the ambient word. -/
theorem tied_six_period_central_matched {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (FM : FirstMarkBelow (m + c))
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < m + c) (wide : Q + c < y - x) :
    x = 2 * Q ∧ y = 4 * Q + c ∧ LongInterval F (m + c) Q c Q ∧
      ∃ (A A' : Diagram) (I : ItemOf F (2 * Q) (2 * Q + c) A)
        (_ : Matched (D := A) (D' := A') h.turn (2 * Q) (2 * Q + c)),
        (∀ s, 0 < s → s < Q → coeff s (I.nu h.left) = 0) ∧
        (∀ s, 0 < s → s < Q → coeff s (I.mu h.left) = 0) ∧
        IsPositiveItem (wordX (rotate B)) (wordY (rotate B)) (2 * Q) (4 * Q + c) ∧
        span A = 2 * Q + c ∧ span A' = 2 * Q + c ∧
        (IsTranslate A A' ∨ IsTranslate (rotate A) A' ∨
          ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) := by
  classical
  obtain ⟨xe, ye, place, A, I, nu, mu⟩ :=
    tied_six_period_central_item S six SL headF headRotF item yN wide
  have reach : h.turn.ReachLE c := by
    intro i j iN jN below
    exact SL.reach i j (by omega)
  have pos : IsPositiveItem (wordX F) (wordY F) (2 * Q) (2 * Q + (2 * Q + c)) := by
    rw [xe, ye] at item
    simpa only [show 2 * Q + (2 * Q + c) = 4 * Q + c by omega] using item
  obtain ⟨A', M, matchedPos⟩ := h.turn.reach_match_item reach I pos (by have := S.Q0; omega)
  have mpos : IsPositiveItem (wordX (rotate B)) (wordY (rotate B)) (2 * Q) (4 * Q + c) := by
    simpa only [show 2 * Q + (2 * Q + c) = 4 * Q + c by omega] using matchedPos
  refine ⟨xe, ye, place, A, A', I, M, nu, mu, mpos, I.span_eq, M.right.span_eq, ?_⟩
  by_cases same : IsTranslate A A'
  · exact Or.inl same
  by_cases turn : IsTranslate (rotate A) A'
  · exact Or.inr (Or.inl turn)
  · right
    right
    have nonrot : IsNonrotationPair A A' :=
      ⟨M.coequal.left, M.coequal.right, M.coequal.schur, same, turn⟩
    exact FM (2 * Q + c) (by have := S.Q0; omega) A A' nonrot I.span_eq

/-- At six periods and `H=0`, the actual least-step chart either exists or the unique central
item supplies a genuine maximal long placement and the checked long-placement windows. -/
theorem tied_six_period_chart_or_central {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q) :
    (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = Q ∧ χ.ω.width = c) ∨
      (IsPositiveItem (wordX F) (wordY F) (2 * Q) (4 * Q + c) ∧
       LongInterval F (m + c) Q c Q ∧
       (∃ (A : Diagram) (I : ItemOf F (2 * Q) (2 * Q + c) A),
          (∀ s, 0 < s → s < Q → coeff s (I.nu h.left) = 0) ∧
          ∀ s, 0 < s → s < Q → coeff s (I.mu h.left) = 0) ∧
       ∃ (a l : ℕ) (A : Diagram) (I : ItemOf F a l A),
          Q ∣ a ∧ Q ∣ m + c - (a + l) ∧ 2 * Q + c ≤ l ∧
          (∀ s, 0 < s → s < Q → coeff s (I.nu h.left) = 0) ∧
          (∀ s, 0 < s → s < Q → coeff s (I.mu h.left) = 0) ∧
          (∀ T ≤ Q + c, ∀ x < Q, InWindow (m + c) Q T (a + x)) ∧
          ∀ T ≤ Q + c, ∀ x, x + T ≤ m + c → m + c < x + T + Q →
            InWindow (m + c) Q T (x - (m + c - (a + l)))) := by
  let : NeZero Q := ⟨Nat.ne_of_gt S.Q0⟩
  have room : 2 * Q + 3 * Q + c ≤ m + c := by omega
  rcases least_step_Q_chart_or_far_wide S SL headF headRotF room with chart |
      ⟨x, y, item, yN, wide, _, _⟩
  · exact Or.inl chart
  · obtain ⟨xe, ye, place, gauges⟩ :=
      tied_six_period_central_item S six SL headF headRotF item yN wide
    have central : IsPositiveItem (wordX F) (wordY F) (2 * Q) (4 * Q + c) := by
      rwa [← xe, ← ye]
    have placements := Offsets.long_interval_placements h SL OffsetGrowth.base place
    exact Or.inr ⟨central, place, gauges, placements⟩

/-- The six-period `H=0` exit on the very same selected raw CaseA box. -/
theorem selected_caseA_six_period_chart_or_central {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
          ShorterLists h (m - n) b c d Fu ∧
          (d = Q → m = 6 * Q → n = m →
            (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = Q ∧ χ.ω.width = c) ∨
            IsPositiveItem (wordX F) (wordY F) (2 * Q) (4 * Q + c) ∧
              LongInterval F (m + c) Q c Q ∧
              ∃ (A A' : Diagram) (I : ItemOf F (2 * Q) (2 * Q + c) A)
                (_ : Matched (D := A) (D' := A') h.turn (2 * Q) (2 * Q + c)),
                (∀ s, 0 < s → s < Q → coeff s (I.nu h.left) = 0) ∧
                (∀ s, 0 < s → s < Q → coeff s (I.mu h.left) = 0) ∧
                IsPositiveItem (wordX (rotate B)) (wordY (rotate B)) (2 * Q) (4 * Q + c) ∧
                (IsTranslate A A' ∨ IsTranslate (rotate A) A' ∨
                  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A))) := by
  obtain ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, step, blank, TL, selected⟩ :=
    selected_caseA_raw_shorter_heads_with_growth FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, ch, TL, ?_⟩
  intro empty
  obtain ⟨b, Fu, bQ, SL, growth, headF, headB, headRF, headRB, room⟩ := selected empty
  refine ⟨b, Fu, bQ, SL, ?_⟩
  intro dQ six nmEq
  have bEq : b = Q := Nat.dvd_antisymm bQ (dQ ▸ SL.dvd)
  subst b
  obtain ⟨Ψ, S, cutF, cutB⟩ :=
    no_drop_caseA_settled_stop (by omega) nm data ch low h0 h1 gcd norm empty
  simp only [Nat.add_sub_cancel_left] at S cutF cutB
  have SL' : ShorterLists h 0 Q c Q Fu := by simpa only [dQ, nmEq, Nat.sub_self] using SL
  rcases tied_six_period_chart_or_central S six SL' headF headRF with chart |
    ⟨central, place, gauges, windows⟩
  · exact Or.inl chart
  · obtain ⟨_, _, _, A, A', I, M, nu, mu, matchedPos, _, _, alternative⟩ :=
      tied_six_period_central_matched FM S six SL' headF headRF central
        (by have := S.Q0; omega) (by have := S.Q0; omega)
    exact Or.inr ⟨central, place, A, A', I, M, nu, mu, matchedPos, alternative⟩

end SkewExistenceAyb.OneShort
