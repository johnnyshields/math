/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropSixPeriodChart
import SkewExistenceAyb.Offsets.LongFiberZeroTarget

/-! The actual high first arm at the unique six-period root terminal. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.FullDiagonal SkewExistenceAyb.Placements
  SkewExistenceAyb.Offsets SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- The unique physical wide item has a real matched central derivative domain. -/
theorem six_period_actual_central_domain {F B : Diagram} {m Q c : ℕ} [NeZero Q]
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q)
    {x y : ℕ} (item : IsPositiveItem (wordX F) (wordY F) x y)
    (yN : y < m + c) (wide : Q + c < y - x) :
    ∃ D E, LongTestDomain h Q c Q Fu (2 * Q) (2 * Q + c) D E := by
  obtain ⟨xe, ye, _, _⟩ :=
    tied_six_period_central_item S six SL headF headRotF item yN wide
  have pos : IsPositiveItem (wordX F) (wordY F) (2 * Q) (2 * Q + (2 * Q + c)) := by
    rw [xe, ye] at item
    simpa only [show 2 * Q + (2 * Q + c) = 4 * Q + c by omega] using item
  let R := LongTestDomain.root h SL (by have := S.Q0; omega)
  obtain ⟨D, E, child⟩ := R.child OffsetGrowth.base pos
    (by rw [h.span_left]; have := S.Q0; omega) (by have := S.Q0; omega)
  exact ⟨D, E, by simpa using child⟩

/-- A genuine central-width domain has no proper wider child. Alignment is applied
to that domain's actual inherited lists, not to a fictitious root-level cut. -/
theorem six_period_central_no_wide_child {F B D E : Diagram} {m Q c a : ℕ}
    [NeZero Q] {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (H : LongTestDomain h Q c Q Fu a (2 * Q + c) D E)
    {p w : ℕ} (pos : IsPositiveItem (wordX D) (wordY D) p (p + w))
    (proper : p + w < span D) : ¬ Q + c < w := by
  intro wide
  let K := itemWord_spec H.pair.left pos proper
  have aligned := long_item_alignment H.pair H.lists OffsetGrowth.base K pos wide
  have span := H.pair.span_left
  have one := pos.one_le
  omega

/-- The actual ordered high residual vanishes in a central-width domain. -/
theorem six_period_central_high_arm_zero {F B D E : Diagram} {m Q c a : ℕ}
    [NeZero Q] {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (H : LongTestDomain h Q c Q Fu a (2 * Q + c) D E)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ Q)
    (ub : Q ≤ u) (I0 : 0 < I) (Il : I < 2 * Q + c)
    (J0 : 0 < J) (Jl : J < 2 * Q + c)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod Q) ≠ 0) (small : Smallest D (Q + c) (2 * Q + c) I J) :
    (H.pair.turn.board (0 + c) H.lists.reach).arms z T t I J u = 0 := by
  by_contra nz
  obtain ⟨p, w, pos, proper, wide, _⟩ :=
    zero_target_high_ordered_residual H OffsetGrowth.base Tc t0 tb ub I0 Il J0 Jl
      ei ej rowpriv small nz
  exact six_period_central_no_wide_child H pos proper wide

/-- At the actual root, a nonzero high ordered arm can only use the extreme central
border. Its moving grade is between `Q` and `2Q`, and its exact multiplier is retained. -/
theorem six_period_root_high_terminal {F B : Diagram} {m Q c : ℕ} [NeZero Q]
    {h : Coequal F B (m + c)} {φ : PowerSeries HField} {Fu : ℕ → ZMod Q → HField}
    (S : StopData h φ m Q Q c (Q - 1)) (six : m = 6 * Q)
    (SL : ShorterLists h 0 Q c Q Fu)
    (headF : NaturalHead F (m + c) Q c Q)
    (headRotF : NaturalHead (rotate F) (m + c) Q c Q)
    {z : ℤ} {I J T t u : ℕ} (Tc : c < T) (t0 : 0 < t) (tb : t ≤ Q)
    (ub : Q ≤ u) (I0 : 0 < I) (Il : I < m + c) (J0 : 0 < J) (Jl : J < m + c)
    (ei : (I : ℤ) = z + t - c) (ej : (J : ℤ) = z + T)
    (rowpriv : (I : ZMod Q) ≠ 0) (small : Smallest F (Q + c) (m + c) I J)
    (nonzero : (h.turn.board (0 + c) SL.reach).arms z T t I J u ≠ 0) :
    ∃ (A : Diagram) (K : ItemOf F (2 * Q) (2 * Q + c) A),
      IsPositiveItem (wordX F) (wordY F) (2 * Q) (4 * Q + c) ∧
      J = 4 * Q + c ∧ (z : ℤ) = 2 * Q + u ∧ T + u = 2 * Q + c ∧
      Q ≤ u ∧ u < 2 * Q ∧
      (u = Q → T = Q + c ∧ z = (3 * Q : ℕ) ∧
        (I : ℤ) = (3 * Q : ℕ) + t - c) ∧
      (h.turn.board (0 + c) SL.reach).arms z T t I J u =
        ((h.turn.board (0 + c) SL.reach).arm u I +
          (h.turn.board (0 + c) SL.reach).arm u (m + c - t)) *
          (-(chi K.connected)⁻¹) ∧
      (h.turn.board (0 + c) SL.reach).arm u I +
        (h.turn.board (0 + c) SL.reach).arm u (m + c - t) ≠ 0 := by
  let R := LongTestDomain.root h SL (by have := S.Q0; omega)
  have nz : (R.pair.turn.board (0 + c) R.lists.reach).arms z T t I J u ≠ 0 := nonzero
  obtain ⟨p, w, pos, proper, wide, terminal, x, xz, px, xJ, offset, border⟩ :=
    zero_target_high_ordered_residual R OffsetGrowth.base Tc t0 tb ub I0 Il J0 Jl
      ei ej rowpriv small nz
  have rootpos : IsPositiveItem (wordX F) (wordY F) p (p + w) := pos
  have rootproper : p + w < m + c := h.span_left ▸ proper
  obtain ⟨pe, ye, _, _⟩ :=
    tied_six_period_central_item S six SL headF headRotF rootpos rootproper (by omega)
  have xe : x = 2 * Q := by rcases offset with eq | high <;> omega
  have uT : T + u = 2 * Q + c := by omega
  have uupper : u < 2 * Q := by omega
  let K := itemWord_spec h.left rootpos (by rw [h.span_left]; exact rootproper)
  have Keq : ItemOf F (2 * Q) (2 * Q + c) (itemWord h.left rootpos
      (by rw [h.span_left]; exact rootproper)) := by
    simpa only [pe, show w = 2 * Q + c by omega] using K
  have nu0 : coeff (x - p) ((itemWord_spec R.pair.left pos proper).nu R.pair.left) = 1 := by
    rw [show x - p = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (constantCoeff_nu _ R.pair.left).1]
  have border' := border
  dsimp only at border'
  rw [nu0, one_mul] at border'
  have ceq : (itemWord_spec R.pair.left pos proper).connected = Keq.connected := Subsingleton.elim _ _
  rw [ceq] at border'
  have mult : (h.turn.board (0 + c) SL.reach).arm u I +
      (h.turn.board (0 + c) SL.reach).arm u (m + c - t) ≠ 0 := by
    intro eq
    apply nonzero
    rw [border', eq, zero_mul]
  refine ⟨_, Keq, ?_, ?_, ?_, uT, ub, uupper, ?_, border', mult⟩
  · rw [pe] at rootpos
    simpa only [show 2 * Q + w = 4 * Q + c by omega] using rootpos
  · omega
  · omega
  · intro ueq
    constructor
    · omega
    constructor <;> omega

/-- At the first unpaid moving grade the multiplier is exactly two fitted entries
of the original turned difference table, not a value supplied by the short profile. -/
theorem six_period_first_high_multiplier {F B : Diagram} {m Q c : ℕ}
    {h : Coequal F B (m + c)} {Fu : ℕ → ZMod Q → HField}
    (six : m = 6 * Q) (SL : ShorterLists h 0 Q c Q Fu)
    {I t : ℕ} (t0 : 0 < t) (tb : t ≤ Q) (Ieq : I = 3 * Q + t - c) :
    (h.turn.board (0 + c) SL.reach).arm Q I +
        (h.turn.board (0 + c) SL.reach).arm Q (m + c - t) =
      ent h.turn.xM (3 * Q + t - c) (4 * Q + c - t) +
        ent h.turn.xM (6 * Q + c - t) (Q + t - c) := by
  have step := SL.step
  change armF (ent h.turn.xM) (m + c) (0 + c) Q I +
      armF (ent h.turn.xM) (m + c) (0 + c) Q (m + c - t) = _
  unfold armF
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 1 <;> congr 1 <;> omega

end SkewExistenceAyb.OneShort
