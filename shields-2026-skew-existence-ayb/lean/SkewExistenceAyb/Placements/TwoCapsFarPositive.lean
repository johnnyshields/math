/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsFarClosing

/-! # Positive fixed grades at the far closing

At terminal contact the positive fixed grade forces the retained output just
before the true cut into a negative blank of the measured profile. The far
entry itself is not identified with an initial or terminal column.
-/

namespace SkewExistenceAyb.Placements.TwoCapsFarPositive

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words

/-- The exact negative-profile offset at a positive fixed grade. -/
theorem positive_grade_geometry {t c a x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    0 < t-(x+s) ∧ v < c-a ∧ t-(x+s) ≤ (c-a)-v ∧ s+v ≤ c := by
  omega

/-- The retained output at a positive fixed grade is on a genuine negative
blank of the measured cycle; the zero is not assigned at an exceptional grid
site. -/
theorem positive_profile_blank {F G : Diagram} {N t b c d a : ℕ} [NeZero b]
    {h : Coequal F G N} (f : ℕ → ZMod b → HField)
    (C : CapLists h t b c d a f) (pitch : b ∣ t)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    0 < x+s ∧ v < b ∧ v ≠ b-a ∧ f v (x+s : ℕ) = 0 := by
  obtain ⟨rpos, vη, rbound, _⟩ := positive_grade_geometry before inHead landing positive
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos C.dvd
  have cd := C.lt
  have room := C.room
  have ac := C.le
  have rowpos : 0 < x+s := by omega
  have vb : v < b := by omega
  have vex : v ≠ b-a := by omega
  set r := t-(x+s) with hr
  have Icast : ((x+s : ℕ) : ZMod b) = -(r : ZMod b) := by
    have sum : ((x+s : ℕ) : ZMod b) + (r : ZMod b) = 0 := by
      rw [← Nat.cast_add, show x+s+r = t by omega,
        (ZMod.natCast_eq_zero_iff t b).mpr pitch]
    exact eq_neg_of_add_eq_zero_left sum
  have blank := C.lower_blank v vη (-(r : ℤ))
    (Or.inl ⟨by omega, by omega⟩)
  simp only [Int.cast_neg, Int.cast_natCast] at blank
  refine ⟨rowpos, vb, vex, ?_⟩
  rw [Icast]
  exact blank

/-- The ordinary large-ambient spacing pays the actual translated profile
output bound; it is not inferred from cap fitting alone. -/
theorem ambient_profile_fits {N t b c a x s v : ℕ}
    (room : 2*b ≤ t) (before : x+s < t) (ambientRoom : 2*t+c ≤ N) :
    x+b+s < N ∧ x+b+s+(c-a) ≤ N+v := by omega

/-- At a positive fixed grade both far-arm multipliers are zero on their own
actual measured strips. The ambient retained row is the real translate by
`b`. Thus the far weighted terms agree without asserting equality of the far
kernel entries or copying any terminal column. -/
theorem positive_far_multiplier
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    (pitch : b ∣ t) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (ambientRow : x+b+s < N) (ambientOutput : x+b+s+(c-a) ≤ N+v) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let capBoard := (Layers.cap_input E).1.turn.board (c-a) capHr
    let ambientBoard := E.pair.turn.board (c-a) ambientHr
    capBoard.arm v (x+s) = 0 ∧ ambientBoard.arm v (x+b+s) = 0 := by
  obtain ⟨rowpos, vb, vex, blank⟩ :=
    positive_profile_blank f Ccap pitch before inHead landing positive
  have vη := (positive_grade_geometry before inHead landing positive).2.1
  have Hcap := TwoCapsTranslatedContact.measured_arm f Ccap
    (TwoCapsContact.board_reach_of_actual capReach (by omega)) (i := x+s)
    vb rowpos (by omega) (by omega) (by omega)
    (by intro bad; exact vex bad.1) (by omega)
  have Hamb := TwoCapsTranslatedContact.measured_arm f Camb ambientHr (i := x+b+s)
    vb (by omega) (by omega) (by omega) ambientOutput
    (by intro bad; exact vex bad.1) (by omega)
  have shift : f v ((x+b+s : ℕ) : ZMod b) = 0 := by
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
    simpa only [Nat.cast_add] using blank
  exact ⟨Hcap.trans blank, Hamb.trans shift⟩

/-- The positive-grade far fixed contribution agrees as a weighted
coefficient, with no premise on the two actual far entries. -/
theorem positive_far_weighted
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    (pitch : b ∣ t) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (ambientRow : x+b+s < N) (ambientOutput : x+b+s+(c-a) ≤ N+v) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let capBoard := (Layers.cap_input E).1.turn.board (c-a) capHr
    let ambientBoard := E.pair.turn.board (c-a) ambientHr
    capBoard.arm v (x+s) *
      capBoard.ent (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ))
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) =
    ambientBoard.arm v (x+b+s) *
      ambientBoard.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) := by
  have H := positive_far_multiplier E f Ccap Camb capReach ambientHr pitch
    before inHead landing positive ambientRow ambientOutput
  dsimp only at H ⊢
  rw [H.1, H.2, zero_mul, zero_mul]

/-- At terminal contact, the far weighted coefficients compare at every
grade: positive grades have zero measured multipliers, the zero grade has
true terminal zeros, and negative grades clip. -/
theorem terminal_far_weighted_all
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let capBoard := (Layers.cap_input E).1.turn.board (c-a) capHr
    let ambientBoard := E.pair.turn.board (c-a) ambientHr
    capBoard.arm v (x+s) *
      capBoard.ent (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ))
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) =
    ambientBoard.arm v (x+b+s) *
      ambientBoard.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) := by
  rcases lt_trichotomy (T+v) ((c-a)+s) with positive | zero | negative
  · have fits := ambient_profile_fits Ccap.room before ambientRoom (a := a) (v := v)
    exact positive_far_weighted E f Ccap Camb capReach ambientHr pitch
      before inHead landing positive fits.1 fits.2
  · have qfit : (c-a)+s ≤ t+c := by omega
    have cap := TwoCapsFarClosing.board_true_terminal (Layers.cap_input E).1.turn
      (TwoCapsContact.board_reach_of_actual capReach (by omega)) (q := (c-a)+s) qfit
    have ambient := TwoCapsFarClosing.board_true_terminal E.pair.turn ambientHr
      (q := (c-a)+s) (by have := E.room; omega)
    have endCap : (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) = (t+c : ℕ) := by omega
    have endAmbient : ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) = N := by omega
    dsimp only
    rw [endCap, endAmbient, cap, ambient, mul_zero, mul_zero]
  · have cap := TwoCapsContact.contact_negative_grade_clips
      ((Layers.cap_input E).1.turn.board (c-a)
        (TwoCapsContact.board_reach_of_actual capReach (by omega))) negative
    have ambient := TwoCapsContact.contact_negative_grade_clips
      (E.pair.turn.board (c-a) ambientHr) negative
    have capZero : ((Layers.cap_input E).1.turn.board (c-a)
        (TwoCapsContact.board_reach_of_actual capReach (by omega))).ent
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ))
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) = 0 := cap.2
    have ambientZero : (E.pair.turn.board (c-a) ambientHr).ent
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) = 0 := ambient.2
    dsimp only
    rw [capZero, ambientZero, mul_zero, mul_zero]

/-- A nonzero actual initial continuation entry produces the early item that
pays the stop budget. Its true closing covers the translated input's relative
coordinate; no item is manufactured from a zero entry. -/
theorem early_item_from_nonzero
    {F G P Zs : Diagram} {N t b c x s T : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (bt : b ≤ t) (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (afterCut : t+c < x+b+s)
    (nonzero : ent (cM E.pair.left E.pair.span_left) (x+b+s-t)
      (N-(b+(x+T-t))) ≠ 0) :
    ∃ A Z, IsPositiveItem (wordX F) (wordY F) A Z ∧
      A < b ∧ A ≤ x+b+s-t ∧ b+(x+T-t) ≤ Z := by
  have room := E.room
  obtain ⟨A, Z, left, right, item, _⟩ :=
    exists_item_of_cM_ne_zero E.pair.left E.pair.span_left
      (u := x+b+s-t) (v := b+(x+T-t)) (by omega) (by omega) (by omega) nonzero
  exact ⟨A, Z, item, by omega, left, right⟩

/-- A real nonzero initial coefficient forces an early item's actual closing
past the translated input and therefore forces the continuation stop budget. -/
theorem stop_budget_from_nonzero
    {F G P Zs : Diagram} {N t b c L x s T : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (bt : b ≤ t) (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (afterCut : t+c < x+b+s)
    (nonzero : ent (cM E.pair.left E.pair.span_left) (x+b+s-t)
      (N-(b+(x+T-t))) ≠ 0) :
    x+b+T < t+L := by
  obtain ⟨A, Z, item, early, _, covers⟩ :=
    early_item_from_nonzero E bt before inHead beforeClose afterCut nonzero
  exact TwoCapsFarClosing.stop_budget_from_item S inHead item early covers

/-- A positive-grade terminal contact on the genuine stopped continuation:
the early item's true closing pays the stop budget, both derivative
coordinates fit, the opening fixed entry agrees, and the far *weighted*
coefficient agrees because its two actual multipliers vanish. The derivative
and quadratic terms remain separate. -/
theorem positive_stopped_contact
    {F G P Zs : Diagram} {N t b c d a L A Z : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (H : NaturalHead F N t c b) (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent E.pair.turn.xM i j = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T v : ℕ} (before : x+s < t)
    (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (properDirection : (c-a)+s < b)
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (touch : A ≤ x+b+s-t) (covers : b+(x+T-t) ≤ Z) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let capBoard := (Layers.cap_input E).1.turn.board (c-a) capHr
    let ambientBoard := E.pair.turn.board (c-a) ambientHr
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧
    t+c < x+b+s ∧ x+b+s < x+b+T ∧ x+b+T < t+L ∧
    x+b+s < N ∧ x+b+T < N ∧
    t+A ≤ x+b+s ∧ x+b+T ≤ t+Z ∧ t+Z < t+L ∧
    capBoard.ent (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ) =
      ambientBoard.ent (((((c-a)+s : ℕ) : ℤ))-T-v) ((c-a)+s : ℕ) ∧
    capBoard.arm v (x+s) *
      capBoard.ent (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ))
        (((t+c : ℕ) : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) =
    ambientBoard.arm v (x+b+s) *
      ambientBoard.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
        ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+v) ∧
    ambientBoard.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1),
        ambientBoard.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) +
        quadPart ambientBoard.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have dbound := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  have ct : c < t := by omega
  have direction : 0 < (c-a)+s := by omega
  have afterCut : t+c < x+b+s := by omega
  have atStop := TwoCapsFarClosing.stop_budget_from_item S inHead item early covers
  have itemClose := S.closings A Z item early
  have fit := TwoCapsContinuationFit.actual_contact_continuation E H S capReach ambientHr ct
    before inHead beforeClose landing afterCut atStop direction
  have ambientFits := ambient_profile_fits Ccap.room before ambientRoom (a := a) (v := v)
  have far := positive_far_weighted E f Ccap Camb capReach ambientHr pitch
    before inHead landing positive ambientFits.1 ambientFits.2
  rcases fit with ⟨cut₁, cut₂, after, order, stop, rowFit, colFit, openEq, equation⟩
  exact ⟨cut₁, cut₂, after, order, stop, rowFit, colFit, by omega, by omega, by omega,
    openEq, far, equation⟩

end SkewExistenceAyb.Placements.TwoCapsFarPositive
