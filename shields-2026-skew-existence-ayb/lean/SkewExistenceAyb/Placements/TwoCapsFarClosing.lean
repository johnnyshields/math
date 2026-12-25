/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsContinuationFit

/-! # The actual far closing at zero fixed grade

A touched item is used through its real closing. On the zero fixed grade the
far arm reaches each board's true global terminal, so both real entries are
zero without identifying any interior closing with an initial column.
-/

namespace SkewExistenceAyb.Placements.TwoCapsFarClosing

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words

/-- A genuinely touched early item pays the exact stopped-continuation budget:
the stop is beyond its true closing. -/
theorem stop_budget_from_item {F : Diagram} {N t c b L x T A Z : ℕ}
    (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (inHead : t ≤ x+T) (item : IsPositiveItem (wordX F) (wordY F) A Z)
    (early : A < b) (covers : b+(x+T-t) ≤ Z) :
    x+b+T < t+L := by
  have close := S.closings A Z item early
  exact (TwoCapsContinuationFit.translated_stop_budget inHead).2 (by omega)

/-- At zero grade the terminal-contact geometry and a proper direction
`η+s<b` place the translated derivative row beyond the actual after-cut. -/
theorem zero_grade_row_after_cut {t c a b x s T v : ℕ}
    (landing : x+T+s+v = t+c) (zeroGrade : (c-a)+s = T+v)
    (properDirection : (c-a)+s < b) :
    t+c < x+b+s := by omega

/-- The zero-grade contact is the last nonnegative fixed grade, and remains
strictly within the proper direction's measured grade range. -/
theorem last_admissible_grade {η s T v b : ℕ}
    (zeroGrade : η+s = T+v) (properDirection : η+s < b) :
    v = η+s-T ∧ v < b ∧ ∀ w, v < w → η+s < T+w := by
  constructor
  · omega
  constructor
  · omega
  · intro w hw
    omega

/-- A fixed arm that reaches the actual global terminal is zero on the
individual board, independently of any internal-item closing. -/
theorem board_true_terminal {F G : Diagram} {N e q : ℕ} (h : Coequal F G N)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0) (qfit : q ≤ N) :
    (h.board e hr).ent ((N : ℤ)-q) N = 0 := by
  have H := TwoCapsTranslatedContact.board_entry_actual h hr (i := N-q) (j := N) le_rfl
  rw [Nat.sub_self, ent_cM_col_zero] at H
  have pos : (N : ℤ)-q = ((N-q : ℕ) : ℤ) := by omega
  simpa only [pos] using H

/-- At zero fixed grade, the two far entries reach their own genuine global
terminals and agree because each is actually zero. -/
theorem zero_grade_far_fixed {F G P Zs : Diagram} {N t c a s T v : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    (qfit : (c-a)+s ≤ t+c) (zeroGrade : (c-a)+s = T+v) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).ent
      (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ))
      (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) =
    (E.pair.turn.board (c-a) ambientHr).ent
      ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
      ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) := by
  have cap := board_true_terminal (Layers.cap_input E).1.turn capHr (q := (c-a)+s) qfit
  have ambient := board_true_terminal E.pair.turn ambientHr (q := (c-a)+s) (by have := E.room; omega)
  have endCap : (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) = (t+c : ℕ) := by omega
  have endAmbient : ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) = N := by omega
  rw [endCap, endAmbient]
  exact cap.trans ambient.symm

/-- Negative fixed grades require no far-column transport: both actual fixed
entries clip on their own boards. -/
theorem negative_grade_fixed_entries {F G P Zs : Diagram} {N t c a q T v : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    (negative : q < T+v) :
    TwoCapsTranslatedContact.FixedEntries
      ((Layers.cap_input E).1.turn.board (c-a) capHr)
      (E.pair.turn.board (c-a) ambientHr) q T v :=
  TwoCapsTranslatedContact.fixedEntries_of_clipping _ _ negative

/-- At the zero-grade terminal contact, both of the specifically named fixed
entries agree between cap and ambient boards. -/
theorem zero_grade_fixed_entries {F G P Zs : Diagram} {N t c b a : ℕ}
    (E : Layers.CapData F G P Zs N t c) (H : NaturalHead F N t c b) (ct : c < t)
    (capHr : ∀ i j, i+j+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM i j = 0)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (zeroGrade : (c-a)+s = T+v) :
    TwoCapsTranslatedContact.FixedEntries
      ((Layers.cap_input E).1.turn.board (c-a) capHr)
      (E.pair.turn.board (c-a) ambientHr) ((c-a)+s) T v := by
  apply TwoCapsContinuationFit.terminal_contact_fixed_relation E H ct capHr ambientHr
    before inHead landing
  exact zero_grade_far_fixed E capHr ambientHr (by omega) zeroGrade

/-- A real early item whose closing reaches the translated input supplies the
stop budget; in the zero-grade proper-direction contact both fixed entries
compare and the second derivative is fitted on the actual ambient board. -/
theorem zero_grade_stopped_contact
    {F G P Zs : Diagram} {N t c b a L A Z : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (H : NaturalHead F N t c b) (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    {x s T v : ℕ} (ct : c < t) (before : x+s < t)
    (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (zeroGrade : (c-a)+s = T+v)
    (direction : 0 < (c-a)+s) (properDirection : (c-a)+s < b)
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (touch : A ≤ x+b+s-t) (covers : b+(x+T-t) ≤ Z) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let capBoard := (Layers.cap_input E).1.turn.board (c-a) capHr
    let ambientBoard := E.pair.turn.board (c-a) ambientHr
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧
    t+c < x+b+s ∧ x+b+s < x+b+T ∧ x+b+T < t+L ∧
    x+b+s < N ∧ x+b+T < N ∧
    t+A ≤ x+b+s ∧ x+b+T ≤ t+Z ∧ t+Z < t+L ∧
    TwoCapsTranslatedContact.FixedEntries capBoard ambientBoard ((c-a)+s) T v ∧
    ambientBoard.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1),
        ambientBoard.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) +
        quadPart ambientBoard.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) := by
  have afterCut := zero_grade_row_after_cut landing zeroGrade properDirection
  have atStop := stop_budget_from_item S inHead item early covers
  have itemClose := S.closings A Z item early
  have fit := TwoCapsContinuationFit.actual_contact_continuation E H S capReach ambientHr ct
    before inHead beforeClose landing afterCut atStop direction
  have fixed := zero_grade_fixed_entries E H ct
    (TwoCapsContact.board_reach_of_actual capReach (by omega)) ambientHr
    before inHead landing zeroGrade
  rcases fit with ⟨cut₁, cut₂, after, order, stop, rowFit, colFit, _, equation⟩
  exact ⟨cut₁, cut₂, after, order, stop, rowFit, colFit, by omega, by omega, by omega,
    fixed, equation⟩

end SkewExistenceAyb.Placements.TwoCapsFarClosing
