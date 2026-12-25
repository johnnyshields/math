/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropSelectedShorterLists
import SkewExistenceAyb.OneShort.NoDropSettledStop
import SkewExistenceAyb.Offsets.LeastStepChart
import SkewExistenceAyb.DescLoad.TurnItem

/-! A least-step chart or the first physical wider-item alternatives. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewGluing SkewRestorationClock SkewRestorationClock.Words
open PowerSeries (coeff)

/-- A genuinely `Q+c`-wide item cannot open before `2Q` in a tied settled stop.  For the
private portion after the head, its mate cut is produced by the actual `literal_tail` before
`no_long_item` is applied. -/
theorem tied_Qwide_item_starts_after_two_heads {F B : Diagram} {N m Q c : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (Q - 1))
    (headF : IsCut F (Q + c)) (headB : IsCut B (Q + c))
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < N) (wide : Q + c < y - x) : 2 * Q ≤ x := by
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have HQ := S.HP
  by_contra early
  have x1 := item.one_le
  have xy := item.lt
  by_cases before : x < Q
  · have a := item.above (Q - 1) (by omega) (by omega)
    have b := S.headLo.2
    change wordHeight (wordX F) (wordY F) (Q - 1) = 1 at b
    omega
  by_cases head : x ≤ Q + c
  · have a := item.above (Q + c) (by omega) (by omega)
    have b := headF.2
    change wordHeight (wordX F) (wordY F) (Q + c) = 1 at b
    omega
  have cutF : IsCut F (x - 1) := ⟨by rw [h.span_left]; omega, item.cut⟩
  let r : ℕ := x - Q - 1
  have rH : c ≤ r := by dsimp [r]; omega
  have rQ : r < Q := by dsimp [r]; omega
  have cutF' : IsCut F (Q + r) := by
    have eq : Q + r = x - 1 := by dsimp [r]; omega
    rwa [eq]
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  obtain ⟨r', _, tr, rle, _, cutB, _⟩ :=
    literal_tail layer S.zero S.one sp dvd_rfl rQ S.lag le_rfl headF headB rH le_rfl
      (by omega) cutF'
  have eqr : r' = r := by omega
  subst r'
  have mate : IsCut B (x - 1) := by
    have eq : Q + r = x - 1 := by dsimp [r]; omega
    rwa [eq] at cutB
  exact no_long_item S dvd_rfl item mate (by omega) (by omega) (by omega) yN

/-- A `Q+c`-wide item also ends before the genuine far head. -/
theorem tied_Qwide_item_ends_before_far_head {F B : Diagram} {N m Q c t : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} (S : StopData h φ m Q Q c t)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < N) (wide : Q + c < y - x) : y < m - Q := by
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have x1 := item.one_le
  have xy := item.lt
  by_contra late
  by_cases before : x ≤ m - Q - 1
  · have above := item.above (m - Q - 1) before (by omega)
    have cut := S.farLo.2
    change wordHeight (wordX F) (wordY F) (m - Q - 1) = 1 at cut
    omega
  by_cases atHead : x ≤ m - Q + c
  · have above := item.above (m - Q + c) atHead (by omega)
    have cut := S.farHi.2
    change wordHeight (wordX F) (wordY F) (m - Q + c) = 1 at cut
    omega
  omega

/-- Reversing the direct comparison preserves the stop with its true far cuts; its X table
changes sign and its physical substitution is unchanged. -/
theorem swapped_tied_stop_data {F B : Diagram} {N m Q c t : ℕ} {h : Coequal F B N}
    {φ : PowerSeries HField} (S : StopData h φ m Q Q c t) : StopData h.swap φ m Q Q c t := by
  have negX : ent h.swap.xM = fun i j => -ent h.xM i j :=
    funext fun i => funext fun j => h.ent_swap i j
  have negSub : ∀ i j, substXY φ (ent h.swap.xM) i j = -substXY φ (ent h.xM) i j := by
    intro i j
    rw [negX]
    simp only [substXY, mul_neg, Finset.sum_neg_distrib]
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have sp := S.span
  have room := S.room
  have Q0 := S.Q0
  have HQ := S.HP
  have before := cut_transfer layer S.zero S.one sp S.HP dvd_rfl le_rfl
    (Or.inl rfl) (by omega) (Or.inl S.headLo)
  have farQ : Q ∣ m - Q := Nat.dvd_sub S.Pm dvd_rfl
  have farLo := cut_transfer layer S.zero S.one sp S.HP farQ (by omega)
    (Or.inl rfl) (by omega) (Or.inl S.farLo)
  have farHi := cut_transfer layer S.zero S.one sp S.HP farQ (by omega)
    (Or.inr rfl) (by omega) (Or.inl S.farHi)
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
      below := fun i j iN jN lt => by rw [h.ent_swap, S.below i j iN jN lt, neg_zero]
      period := fun i im ne => S.period i im (by rwa [h.ent_swap, neg_ne_zero] at ne)
      lead := fun i j ij => by
        rw [negSub, S.lead i j ij, h.ent_swap]
        split_ifs <;> simp
      vanish := fun i j iQ jQ hi hj => by rw [negSub, S.vanish i j iQ jQ hi hj, neg_zero]
      low := S.low
      lag := fun k hk => (S.lag k hk).symm
      headLo := before.2
      farLo := farLo.2
      farHi := farHi.2
      active := by rw [h.ent_swap, neg_ne_zero]; exact S.active }

/-- In the five-period span, true cuts on both orientations exclude every item wider than
`Q+c`; no `ShortItems` or translated-head assumption is made. -/
theorem tied_five_period_short_of_cuts {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (Q - 1)) (five : m = 5 * Q)
    (head : IsCut F (Q + c)) (rotBefore : IsCut (rotate F) (Q - 1))
    (rotHead : IsCut (rotate F) (Q + c)) : ShortItems F (Q + c) := by
  have Q0 := S.Q0
  have sp := S.span
  have room := S.room
  have before : IsCut F (Q - 1) := S.headLo
  have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
  have mate : IsCut B (Q + c) := (cut_transfer layer S.zero S.one sp S.HP dvd_rfl le_rfl
    (Or.inr rfl) (by omega) (Or.inl head)).2
  let Sw := swapped_tied_stop_data S
  obtain ⟨Sr, _⟩ := rotated_swapped_stop_data Sw before head rotBefore
  have rotLayer : LeadingLayer h.swap.rot.swap φ m Q := ⟨Sr.lead, Sr.period⟩
  have rotMate : IsCut (rotate B) (Q + c) :=
    (cut_transfer rotLayer Sr.zero Sr.one Sr.span Sr.HP dvd_rfl le_rfl
      (Or.inr rfl) (by omega) (Or.inl rotHead)).2
  intro x y item yF
  have yN : y < m + c := h.span_left ▸ yF
  by_contra wide
  have big : Q + c < y - x := by omega
  have left := tied_Qwide_item_starts_after_two_heads S head mate item yN big
  have turned := DescLoad.isPositiveItem_turn h.left h.span_left item yN
  have yR : m + c - x < m + c := by have := item.one_le; omega
  have turnWide : Q + c < (m + c - x) - (m + c - y) := by omega
  have right := tied_Qwide_item_starts_after_two_heads Sr rotHead rotMate turned yR turnWide
  omega

/-- The already constructed natural heads supply the three cuts needed for five-period
confinement, without a separate short-item premise. -/
theorem tied_five_period_short_items {F B : Diagram} {m Q c b : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (Q - 1)) (five : m = 5 * Q)
    (headF : NaturalHead F (m + c) Q c b)
    (headRotF : NaturalHead (rotate F) (m + c) Q c b) : ShortItems F (Q + c) := by
  have Q0 := S.Q0
  have room := S.room
  have head : IsCut F (Q + c) := ⟨by rw [h.span_left]; omega, headF.cut_after⟩
  have rotBefore : IsCut (rotate F) (Q - 1) :=
    ⟨by rw [span_rotate, h.span_left]; omega, headRotF.cut_before⟩
  have rotHead : IsCut (rotate F) (Q + c) :=
    ⟨by rw [span_rotate, h.span_left]; omega, headRotF.cut_after⟩
  exact tied_five_period_short_of_cuts S five head rotBefore rotHead

/-- The same five-period confinement holds on both direct physical words. -/
theorem tied_five_period_both_short_items {F B : Diagram} {m Q c b : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField}
    (S : StopData h φ m Q Q c (Q - 1)) (five : m = 5 * Q)
    (headF : NaturalHead F (m + c) Q c b) (headB : NaturalHead B (m + c) Q c b)
    (headRotF : NaturalHead (rotate F) (m + c) Q c b)
    (headRotB : NaturalHead (rotate B) (m + c) Q c b) :
    ShortItems F (Q + c) ∧ ShortItems B (Q + c) := by
  exact ⟨tied_five_period_short_items S five headF headRotF,
    tied_five_period_short_items (swapped_tied_stop_data S) five headB headRotB⟩

/-- An actual least-step chart at `b=Q` in the five-period span. -/
theorem tied_five_period_chart {F B : Diagram} {m Q c H : ℕ}
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (five : m = 5 * Q)
    (SL : ShorterLists h H Q c Q Fu)
    (head : NaturalHead F (m + c) Q c Q) (headRot : NaturalHead (rotate F) (m + c) Q c Q) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = Q ∧ χ.ω.width = c := by
  let : NeZero Q := ⟨Nat.ne_of_gt S.Q0⟩
  have short := tied_five_period_short_items S five head headRot
  exact Offsets.natural_chart_least_step h SL head headRot le_rfl dvd_rfl (by omega) short

/-- For an actual least-step physical list and natural heads, either there is a chart or a
real wider item remains.  If that item opens before `2Q`, its width is at most `Q+c`, so
its only possible obstruction is the intermediate-width class `b+c < width ≤ Q+c`. -/
theorem least_step_chart_or_localized_wide {F B : Diagram} {N m Q c H b : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} {Fu : ℕ → ZMod b → HField}
    (S : StopData h φ m Q Q c (Q - 1))
    (SL : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N) :
    (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c) ∨
      ∃ x y, IsPositiveItem (wordX F) (wordY F) x y ∧ y < N ∧ b + c < y - x ∧
        (y - x ≤ Q + c ∨ 2 * Q ≤ x ∧ y < m - Q) := by
  classical
  have Q0 := S.Q0
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ Q0
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  have b_le : b ≤ Q := Nat.le_of_dvd Q0 bQ
  by_cases short : ShortItems F (b + c)
  · exact Or.inl (Offsets.natural_chart_least_step h SL head headRot b_le bQ room short)
  · right
    have bad : ∃ x y, IsPositiveItem (wordX F) (wordY F) x y ∧ y < span F ∧ b + c < y - x := by
      unfold ShortItems at short
      push Not at short
      exact short
    obtain ⟨x, y, item, yF, wide⟩ := bad
    have yN : y < N := h.span_left ▸ yF
    have headF : IsCut F (Q + c) := ⟨by rw [h.span_left]; omega, head.cut_after⟩
    have headB : IsCut B (Q + c) := by
      have layer : LeadingLayer h φ m Q := ⟨S.lead, S.period⟩
      exact (cut_transfer layer S.zero S.one S.span S.HP dvd_rfl le_rfl
        (Or.inr rfl) (by omega) (Or.inl headF)).2
    refine ⟨x, y, item, yN, wide, ?_⟩
    by_cases big : Q + c < y - x
    · exact Or.inr ⟨tied_Qwide_item_starts_after_two_heads S headF headB item yN big,
        tied_Qwide_item_ends_before_far_head S item yN big⟩
    · exact Or.inl (by omega)

/-- The `b=Q` subcase has no intermediate-width alternative: a chart exists, or a real item
wider than `Q+c` opens at or after `2Q`. -/
theorem least_step_Q_chart_or_far_wide {F B : Diagram} {N m Q c H : ℕ}
    {h : Coequal F B N} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1))
    (SL : ShorterLists h H Q c Q Fu)
    (head : NaturalHead F N Q c Q) (headRot : NaturalHead (rotate F) N Q c Q)
    (room : 2 * Q + 3 * Q + c ≤ N) :
    (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = Q ∧ χ.ω.width = c) ∨
      ∃ x y, IsPositiveItem (wordX F) (wordY F) x y ∧ y < N ∧ Q + c < y - x ∧
        2 * Q ≤ x ∧ y < m - Q := by
  rcases least_step_chart_or_localized_wide S SL head headRot dvd_rfl room with chart |
      ⟨x, y, item, yN, wide, mid | ⟨far, endBefore⟩⟩
  · exact Or.inl chart
  · omega
  · exact Or.inr ⟨x, y, item, yN, wide, far, endBefore⟩

/-- Applied to the actual selected box: in its `CaseA`, `d=b` branch, either the actual word
has the least-step chart or the remaining wide item is localized as above. -/
theorem selected_caseA_least_step_chart_or_wide {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n ≤ m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      (∀ i ≤ m + c, ∀ j ≤ m + c, m < i + j → i + j ≤ m + c → X' i j = 0) ∧
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      (∀ u, 0 < u → u < Q → substXY φ X' (m - Q) (Q + u) = 0) ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧
      (CaseA (boxX X' m φ) (m : ℤ) Q Q →
        ∃ (b : ℕ) (Fu : ℕ → ZMod b → HField), b ∣ Q ∧
          ShorterLists h (m - n) b c d Fu ∧
          (m = 5 * Q → ShortItems F (Q + c) ∧ ShortItems B (Q + c)) ∧
          (d = b →
            (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c) ∨
            ∃ x y, IsPositiveItem (wordX F) (wordY F) x y ∧ y < m + c ∧ b + c < y - x ∧
              (y - x ≤ Q + c ∨ 2 * Q ≤ x ∧ y < m - Q)) ∧
          (d = Q → m = 5 * Q →
            ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = Q ∧ χ.ω.width = c)) := by
  obtain ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, step, blank, TL, selected⟩ :=
    selected_caseA_raw_shorter_heads_with_growth FM OB pair c0 nm lose data interior gcd
  refine ⟨X', Y', φ, d, G, ch, low, h0, h1, norm, TL, ?_⟩
  intro empty
  obtain ⟨b, Fu, bQ, SL, growth, headF, headB, headRF, headRB, room⟩ := selected empty
  obtain ⟨Ψ, S, cutF, cutB⟩ :=
    no_drop_caseA_settled_stop (by omega) nm data ch low h0 h1 gcd norm empty
  simp only [Nat.add_sub_cancel_left] at S cutF cutB
  refine ⟨b, Fu, bQ, SL, (fun five =>
    tied_five_period_both_short_items S five headF headB headRF headRB), ?_, ?_⟩
  · intro db
    have SL' : ShorterLists h (m - n) b c b Fu := by simpa only [db] using SL
    exact least_step_chart_or_localized_wide S SL' headF headRF bQ room
  · intro dQ five
    have bEq : b = Q := Nat.dvd_antisymm bQ (dQ ▸ SL.dvd)
    subst b
    have SL' : ShorterLists h (m - n) Q c Q Fu := by simpa only [dQ] using SL
    exact tied_five_period_chart S five SL' headF headRF

end SkewExistenceAyb.OneShort
