/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsFarPositive
import SkewExistenceAyb.Placements.Quadratic

/-! # Derivative and quadratic terms at a terminal contact

Only the profile grades consumed by the actual quadratic and derivative are
read. The true closing is never filled from an initial column.
-/

namespace SkewExistenceAyb.Placements.TwoCapsContactDerivative

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- In a positive-grade terminal contact the reflected end rows used by the
quadratic term lie strictly before the actual opening, even though the
translated derivative lies on the stopped continuation. -/
theorem used_grade_geometry {t b c a x s T v u : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s)
    (short : c < b) (room : 2*b ≤ t) (lowReach : T ≤ c-a)
    (grade : u ≤ (c-a)-T) :
    0 < s+u ∧ 0 < x+T+u-(c-a) ∧ x+T+u-(c-a) < t ∧
      u < b-a ∧ s+u < t := by omega

/-- Two actual private profile readings at rows separated by `b`. Only this
grade and these physical positions are used. -/
theorem measured_shift_pair
    {F G P Zs : Diagram} {N t b c d a i u : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ub : u < b) (ipos : 0 < i) (before : i < t)
    (low : u ≤ i+(c-a)) (capFit : i+(c-a) ≤ t+c+u)
    (ambientFit : i+b+(c-a) ≤ N+u) (rowfit : i+b ≤ N)
    (safe : u ≠ b-a) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).arm u i =
      (E.pair.turn.board (c-a) ambientHr).arm u (i+b) := by
  have cap := TwoCapsTranslatedContact.measured_arm f Ccap capHr
    ub ipos (by omega) low capFit (by intro bad; exact safe bad.1) (by omega)
  have ambient := TwoCapsTranslatedContact.measured_arm f Camb ambientHr (i := i+b)
    ub (by omega) (by omega) (by omega) ambientFit
    (by intro bad; exact safe bad.1) (by omega)
  rw [cap, ambient]
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The private-row variant keeps the actual exceptional grade but excludes
its grid output on both translated rows. -/
theorem measured_private_shift_pair
    {F G P Zs : Diagram} {N t b c d a i u : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ub : u < b) (ipos : 0 < i) (before : i < t)
    (low : u ≤ i+(c-a)) (capFit : i+(c-a) ≤ t+c+u)
    (ambientFit : i+b+(c-a) ≤ N+u) (rowfit : i+b ≤ N)
    (safe : ¬ (u = b-a ∧ b ∣ i)) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).arm u i =
      (E.pair.turn.board (c-a) ambientHr).arm u (i+b) := by
  have cap := TwoCapsTranslatedContact.measured_arm f Ccap capHr
    ub ipos (by omega) low capFit safe (by omega)
  have ambient := TwoCapsTranslatedContact.measured_arm f Camb ambientHr (i := i+b)
    ub (by omega) (by omega) (by omega) ambientFit
    (by
      rintro ⟨eq, bad⟩
      exact safe ⟨eq, (Nat.dvd_add_left (dvd_refl b)).mp bad⟩) rowfit
  rw [cap, ambient]
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The same actual positive profile row on the cap and its ambient parent. -/
theorem measured_common_row
    {F G P Zs : Diagram} {N t b c d a i u : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ub : u < b) (ipos : 0 < i) (window : i < t+b)
    (low : u ≤ i+(c-a)) (capFit : i+(c-a) ≤ t+c+u)
    (ambientFit : i+(c-a) ≤ N+u)
    (safe : u ≠ b-a) (row : i ≤ t+c) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).arm u i =
      (E.pair.turn.board (c-a) ambientHr).arm u i := by
  have cap := TwoCapsTranslatedContact.measured_arm f Ccap capHr
    ub ipos window low capFit (by intro bad; exact safe bad.1) row
  have ambient := TwoCapsTranslatedContact.measured_arm f Camb ambientHr
    ub ipos window low ambientFit (by intro bad; exact safe bad.1) (by have := E.room; omega)
  exact cap.trans ambient.symm

/-- All and only the three profile families used by the quadratic block, on
the actual cap and the genuine translated ambient position. The exceptional
grade is excluded by the inequalities, not assigned a value. -/
theorem used_quadratic_arms
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) (proper : (c-a)+s < b)
    (lowReach : T ≤ c-a) {u : ℕ} (grade : u ≤ (c-a)-T) :
    let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
    let B₂ := E.pair.turn.board (c-a) ambientHr
    B₁.arm u (x+s) = B₂.arm u (x+b+s) ∧
    B₁.arm u ((t+c)-((c-a)+s)) = B₂.arm u (N-((c-a)+s)) ∧
    B₁.arm u ((t+c)-(x+T)) = B₂.arm u (N-(x+b+T)) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  have short : c < b := by omega
  have geom := used_grade_geometry before inHead landing positive short room lowReach grade
  have ub : u < b := by omega
  have safe : u ≠ b-a := by omega
  have rowpos : 0 < x+s := by omega
  have rJpos : 0 < x+T+u-(c-a) := geom.2.1
  have rJlt : x+T+u-(c-a) < t := geom.2.2.1
  have pairI := measured_shift_pair E f Ccap Camb capHr ambientHr (i := x+s) (u := u)
    ub rowpos before (by omega) (by omega) (by omega) (by omega) safe
  have pairQ := measured_common_row E f Ccap Camb capHr ambientHr (i := s+u) (u := u)
    ub geom.1 (by omega) (by omega) (by omega) (by omega) safe (by omega)
  have pairJ := measured_shift_pair E f Ccap Camb capHr ambientHr
    (i := x+T+u-(c-a)) (u := u) ub rJpos rJlt (by omega) (by omega) (by omega) (by omega) safe
  have capQ := ((Layers.cap_input E).1.turn.board (c-a) capHr).arm_skew
    (u := u) (i := (t+c)-((c-a)+s)) (j := s+u)
      (by change (t+c-((c-a)+s))+(s+u)+(c-a)=t+c+u; omega)
  have ambQ := (E.pair.turn.board (c-a) ambientHr).arm_skew
    (u := u) (i := N-((c-a)+s)) (j := s+u)
      (by change (N-((c-a)+s))+(s+u)+(c-a)=N+u; omega)
  have capJ := ((Layers.cap_input E).1.turn.board (c-a) capHr).arm_skew
    (u := u) (i := (t+c)-(x+T)) (j := x+T+u-(c-a))
      (by change (t+c-(x+T))+(x+T+u-(c-a))+(c-a)=t+c+u; omega)
  have ambJ := (E.pair.turn.board (c-a) ambientHr).arm_skew
    (u := u) (i := N-(x+b+T)) (j := (x+T+u-(c-a))+b)
      (by change (N-(x+b+T))+(x+T+u-(c-a)+b)+(c-a)=N+u; omega)
  dsimp only
  constructor
  · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using pairI
  constructor
  · rw [capQ, ambQ, pairQ]
  · rw [capJ, ambJ, pairJ]

/-- At positive fixed grade the reflected end row is the negative phase
`-(s-a)`, inside the genuine lower-list blank. -/
theorem positive_open_profile_blank
    {F G : Diagram} {N t b c d a : ℕ} [NeZero b]
    {h : Coequal F G N} (f : ℕ → ZMod b → HField)
    (C : CapLists h t b c d a f) (pitch : b ∣ t)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (landing : x+T+s+v = t+c) (positive : T+v < (c-a)+s) :
    0 < x+T+v-(c-a) ∧ x+T+v-(c-a) < t ∧ v < b ∧ v ≠ b-a ∧
      f v ((x+T+v-(c-a) : ℕ) : ZMod b) = 0 := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos C.dvd
  have cd := C.lt
  have ac := C.le
  have room := C.room
  have vη : v < c-a := by omega
  have s_gt : a < s := by omega
  have sbound : s+v ≤ c := by omega
  have vb : v < b := by omega
  have vex : v ≠ b-a := by omega
  let r := s-a
  have rpos : 0 < r := by dsimp [r]; omega
  have rbound : r ≤ (c-a)-v := by dsimp [r]; omega
  have roweq : x+T+v-(c-a) = t-r := by dsimp [r]; omega
  have rowpos : 0 < x+T+v-(c-a) := by omega
  have rowlt : x+T+v-(c-a) < t := by omega
  have castRow : ((x+T+v-(c-a) : ℕ) : ZMod b) = -(r : ZMod b) := by
    have sum : ((x+T+v-(c-a) : ℕ) : ZMod b) + (r : ZMod b) = 0 := by
      rw [← Nat.cast_add, show (x+T+v-(c-a))+r = t by omega,
        (ZMod.natCast_eq_zero_iff t b).mpr pitch]
    exact eq_neg_of_add_eq_zero_left sum
  have blank := C.lower_blank v vη (-(r : ℤ)) (Or.inl ⟨by omega, by omega⟩)
  simp only [Int.cast_neg, Int.cast_natCast] at blank
  refine ⟨rowpos, rowlt, vb, vex, ?_⟩
  rw [castRow]
  exact blank

/-- At positive fixed grade the two opening-fixed multipliers vanish on their
own measured rows, after applying real skewness on each domain. -/
theorem positive_open_multipliers
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).arm v ((t+c)-(x+T)) = 0 ∧
    (E.pair.turn.board (c-a) ambientHr).arm v (N-(x+b+T)) = 0 := by
  obtain ⟨rowpos, rowlt, vb, vex, blank⟩ :=
    positive_open_profile_blank f Ccap pitch before inHead landing positive
  have room := Ccap.room
  have ac := Ccap.le
  let i := x+T+v-(c-a)
  have iVal : f v (i : ℕ) = 0 := blank
  have cap := TwoCapsTranslatedContact.measured_arm f Ccap capHr (i := i) (v := v)
    vb rowpos (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by intro bad; exact vex bad.1) (by omega)
  have amb := TwoCapsTranslatedContact.measured_arm f Camb ambientHr (i := i+b) (v := v)
    vb (by omega) (by omega) (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by intro bad; exact vex bad.1) (by omega)
  have shift : f v ((i+b : ℕ) : ZMod b) = 0 := by
    simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using iVal
  have skewCap := ((Layers.cap_input E).1.turn.board (c-a) capHr).arm_skew
    (u := v) (i := (t+c)-(x+T)) (j := i)
    (by change (t+c-(x+T))+i+(c-a)=t+c+v; dsimp [i]; omega)
  have skewAmb := (E.pair.turn.board (c-a) ambientHr).arm_skew
    (u := v) (i := N-(x+b+T)) (j := i+b)
    (by change (N-(x+b+T))+(i+b)+(c-a)=N+v; dsimp [i]; omega)
  rw [skewCap, skewAmb, cap, amb, iVal, shift, neg_zero]
  exact ⟨rfl, rfl⟩

/-- The real cap compensator transfers a unit normalized through degree `g-1`
to equality of the two inverse paired weights in that range. -/
theorem inverse_weights_from_cap_units {F G P Zs : Diagram} {N t c g : ℕ}
    (E : Layers.CapData F G P Zs N t c)
    (gpos : 0 < g) (gt : g ≤ t)
    (flat : ∀ k < g,
      coeff k (uS (isConnectedSkew_rotate E.right) * (uS E.left)⁻¹) =
        coeff k (1 : PowerSeries HField)) :
    ∀ k < g, coeff k (wS E.left)⁻¹ = coeff k (wS E.pair.left)⁻¹ := by
  have first := (Caps.row_lag E.pair E.left E.capF E.capG E.room E.lag).1
  have ratio : Agree (g-1) (wS E.left * (wS E.pair.left)⁻¹) 1 := by
    intro k hk
    rw [TwoCapsContact.cap_low_units E first k (by omega)]
    exact flat k (by omega)
  have same : Agree (g-1) (wS E.left) (wS E.pair.left) := by
    have H := ratio.mul (show Agree (g-1) (wS E.pair.left) (wS E.pair.left) from
      fun _ _ => rfl)
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_wS _), mul_one, one_mul] at H
    exact H
  have inv := same.inv (constantCoeff_wS _) (constantCoeff_wS _)
  intro k hk
  exact inv k (by omega)

/-- If the translated arms meet the two actual cuts bounding the stopped
continuation, both ambient moving entries vanish on that board. No endpoint is
substituted from the cap. -/
theorem stopped_continuation_moving_zero
    {F G : Diagram} {N t b c e L : ℕ} {h : Coequal F G N}
    (H : NaturalHead F N t c b) (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (hr : ∀ i j, i+j+e < N → ent h.xM i j = 0)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (short : c < b) (landing : x+T+s+v = t+c)
    (atStop : x+b+T < t+L) (stopBound : L ≤ b+c)
    (firstCross : ((x+b : ℕ) : ℤ)-v ≤ t+c) :
    (h.board e hr).ent (((x+b : ℕ) : ℤ)-v) (x+b+T) = 0 ∧
    (h.board e hr).ent (x+b+s) (((x+b+T : ℕ) : ℤ)+s+v) = 0 := by
  have cuts := TwoCapsContinuationFit.actual_stopped_cuts h.span_left H
    S.c_lt S.fit S.original_stop S.words
  constructor
  · apply TwoCapsEndTests.clipped_crossing (q := t+c+1) hr (by omega)
      (by simpa using cuts.1) <;> omega
  · have stop : IsCut F (t+L-1) := by
      simpa only [show t+L-1 = t+(L-1) by omega] using cuts.2
    apply TwoCapsEndTests.clipped_crossing (q := t+L) hr (by omega) stop <;> omega

/-- The actual differentiated profile entry agrees on the two fitted
placements. At the exceptional grade the retained row is required private. -/
theorem terminal_differentiated_entry
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T) (beforeClose : x+T < t+c)
    (proper : (c-a)+s < b) (nonnegative : T ≤ (c-a)+s)
    (safe : ¬ ((((c-a)+s)-T) = b-a ∧ b ∣ x+s)) :
    ent (Layers.cap_input E).1.turn.xM (x+s) ((t+c)-(x+T)) =
      ent E.pair.turn.xM (x+b+s) (N-(x+b+T)) ∧
    ent (Layers.cap_input E).1.turn.xM (x+s) ((t+c)-(x+T)) =
      f (((c-a)+s)-T) (x+s : ℕ) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  have rowpos : 0 < x+s := by omega
  have gradeb : ((c-a)+s)-T < b := by omega
  have low : ((c-a)+s)-T ≤ x+s+(c-a) := by omega
  have capFit : x+s+(c-a) ≤ t+c+(((c-a)+s)-T) := by omega
  have ambFit : x+s+b+(c-a) ≤ N+(((c-a)+s)-T) := by omega
  have rowfit : x+s+b ≤ N := by omega
  have pair := measured_private_shift_pair E f Ccap Camb capHr ambientHr
    (i := x+s) (u := ((c-a)+s)-T) gradeb rowpos before low capFit ambFit rowfit safe
  have measured := TwoCapsTranslatedContact.measured_arm f Ccap capHr
    (i := x+s) (v := ((c-a)+s)-T) gradeb rowpos (by omega) low capFit
    safe (by omega)
  have capVal : ((Layers.cap_input E).1.turn.board (c-a) capHr).arm (((c-a)+s)-T) (x+s) =
      ent (Layers.cap_input E).1.turn.xM (x+s) ((t+c)-(x+T)) := by
    change armF (ent (Layers.cap_input E).1.turn.xM) (t+c) (c-a)
      (((c-a)+s)-T) (x+s) = _
    rw [armF, ite_eq_left (by omega)]
    congr 1
    omega
  have ambVal : (E.pair.turn.board (c-a) ambientHr).arm (((c-a)+s)-T) (x+s+b) =
      ent E.pair.turn.xM (x+b+s) (N-(x+b+T)) := by
    change armF (ent E.pair.turn.xM) N (c-a) (((c-a)+s)-T) (x+s+b) = _
    rw [armF, ite_eq_left (by omega)]
    congr 1
    · omega
    · omega
  rw [capVal, ambVal] at pair
  rw [capVal] at measured
  exact ⟨pair, measured⟩

/-- The actual derivative grade, when nonnegative, lies on the measured
negative blank of the retained row. This uses `s<T` forced by the true
before-cut and contact input, not an invented zero-axis value. -/
theorem terminal_derivative_profile_blank
    {F G : Diagram} {N t b c d a : ℕ} [NeZero b]
    {h : Coequal F G N} (f : ℕ → ZMod b → HField)
    (C : CapLists h t b c d a f) (pitch : b ∣ t)
    {x s T : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (proper : (c-a)+s < b) (nonnegative : T ≤ (c-a)+s) :
    0 < x+s ∧ ((c-a)+s)-T < b-a ∧
      f (((c-a)+s)-T) (x+s : ℕ) = 0 := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos C.dvd
  have cd := C.lt
  have room := C.room
  have ac := C.le
  have rowpos : 0 < x+s := by omega
  let w := ((c-a)+s)-T
  let r := t-(x+s)
  have wη : w < c-a := by dsimp [w]; omega
  have wb : w < b-a := by dsimp [w]; omega
  have rpos : 0 < r := by dsimp [r]; omega
  have rbound : r ≤ (c-a)-w := by dsimp [r, w]; omega
  have castRow : ((x+s : ℕ) : ZMod b) = -(r : ZMod b) := by
    have sum : ((x+s : ℕ) : ZMod b) + (r : ZMod b) = 0 := by
      rw [← Nat.cast_add, show x+s+r = t by dsimp [r]; omega,
        (ZMod.natCast_eq_zero_iff t b).mpr pitch]
    exact eq_neg_of_add_eq_zero_left sum
  have blank := C.lower_blank w wη (-(r : ℤ)) (Or.inl ⟨by omega, by omega⟩)
  simp only [Int.cast_neg, Int.cast_natCast] at blank
  refine ⟨rowpos, wb, ?_⟩
  change f w ((x+s : ℕ) : ZMod b) = 0
  rw [castRow]
  exact blank

/-- At a terminal contact with `b ∣ t` the actual differentiated entries,
and hence both derivatives, are zero. For nonnegative grade the row lies in
the measured negative blank; the exceptional grid is never read. -/
theorem terminal_derivatives_zero
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (proper : (c-a)+s < b) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).deriv
      (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 ∧
    (E.pair.turn.board (c-a) ambientHr).deriv
      (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  have z₁ : ent (Layers.cap_input E).1.turn.xM (x+s) ((t+c)-(x+T)) = 0 := by
    by_cases neg : (c-a)+s < T
    · exact capHr _ _ (by omega)
    · have nonnegative : T ≤ (c-a)+s := by omega
      have blank := terminal_derivative_profile_blank f Ccap pitch before inHead proper nonnegative
      have entry := terminal_differentiated_entry E f Ccap Camb capHr ambientHr ambientRoom
        before inHead beforeClose proper nonnegative (by intro bad; omega)
      exact entry.2.trans blank.2.2
  have z₂ : ent E.pair.turn.xM (x+b+s) (N-(x+b+T)) = 0 := by
    by_cases neg : (c-a)+s < T
    · exact ambientHr _ _ (by omega)
    · have nonnegative : T ≤ (c-a)+s := by omega
      have entry := terminal_differentiated_entry E f Ccap Camb capHr ambientHr ambientRoom
        before inHead beforeClose proper nonnegative (by
          have blank := terminal_derivative_profile_blank f Ccap pitch before inHead proper nonnegative
          intro bad
          omega)
      exact entry.1.symm.trans z₁
  exact ⟨Coequal.board_deriv_zero _ _ z₁, Coequal.board_deriv_zero _ _ z₂⟩

/-- Equality of the actual cap and continuation derivatives. At a nonnegative
derivative grade only its one measured private profile value, its letter
cutoff, and the real low-unit compensator are used. -/
theorem terminal_derivative_agree
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ambientRoom : 2*t+c ≤ N)
    (flat : ∀ k < b,
      coeff k (uS (isConnectedSkew_rotate E.right) * (uS E.left)⁻¹) =
        coeff k (1 : PowerSeries HField))
    {x s T : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (proper : (c-a)+s < b)
    (privateRow : T ≤ (c-a)+s → ¬b ∣ x+s)
    (letters : T ≤ (c-a)+s → ∀ n, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (x+s : ℕ)) = 0) :
    ((Layers.cap_input E).1.turn.board (c-a) capHr).deriv
      (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
    (E.pair.turn.board (c-a) ambientHr).deriv
      (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have room := Ccap.room
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  by_cases neg : (c-a)+s < T
  · have z₁ : ent (Layers.cap_input E).1.turn.xM (x+s) ((t+c)-(x+T)) = 0 :=
      capHr _ _ (by omega)
    have z₂ : ent E.pair.turn.xM (x+b+s) (N-(x+b+T)) = 0 :=
      ambientHr _ _ (by omega)
    rw [Coequal.board_deriv_zero _ _ z₁, Coequal.board_deriv_zero _ _ z₂]
  · have nonnegative : T ≤ (c-a)+s := by omega
    have entry := terminal_differentiated_entry E f Ccap Camb capHr ambientHr ambientRoom
      before inHead beforeClose proper nonnegative (by
        intro bad
        exact privateRow nonnegative bad.2)
    have weights := inverse_weights_from_cap_units E bpos (by omega) flat
    have valLow : ∀ n, b+(((c-a)+s)-T) ≤ n →
        dh n.toPNat' (ent (Layers.cap_input E).1.turn.xM (x+s) ((t+c)-(x+T))) = 0 := by
      intro n hn
      rw [entry.2]
      exact letters nonnegative n hn
    have derivative := deriv_eq_deriv (Layers.cap_input E).1.turn E.pair.turn capHr ambientHr
      (a := x+s) (b := (t+c)-(x+T)) (a' := x+b+s) (b' := N-(x+b+T))
      (t := (c-a)+s) (L := b+(((c-a)+s)-T))
      (by omega) (by omega) (by omega) (by omega) entry.1 valLow
      (fun k hk => weights k (by omega))
    exact derivative

/-- The two actual quadratic blocks agree at the positive-grade terminal
contact. Negative total grade gives two zeros; otherwise only the explicitly
fitted proper grades `0,…,η-T` are used. -/
theorem terminal_quadratic_agree
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capHr : ∀ r k, r+k+(c-a) < t+c → ent (Layers.cap_input E).1.turn.xM r k = 0)
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (ambientRoom : 2*t+c ≤ N) {x s T v : ℕ}
    (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) (proper : (c-a)+s < b) :
    let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
    let B₂ := E.pair.turn.board (c-a) ambientHr
    quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) := by
  let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
  let B₂ := E.pair.turn.board (c-a) ambientHr
  change quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
    quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s))
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  by_cases high : c-a < T
  · have z₁ : quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 := by
      apply B₁.quadPart_eq_zero
      change x+s+(t+c-(x+T))+(t+c-((c-a)+s))+2*(c-a) < 2*(t+c)
      omega
    have z₂ : quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 := by
      apply B₂.quadPart_eq_zero
      change x+b+s+(N-(x+b+T))+(N-((c-a)+s))+2*(c-a) < 2*N
      omega
    exact z₁.trans z₂.symm
  · have low : T ≤ c-a := by omega
    have e₁ := B₁.quadPart_eq_arms (a := x+s) (b := (t+c)-(x+T))
      (k := (t+c)-((c-a)+s)) (m := (c-a)-T)
      (by change x+s+(t+c-(x+T))+(t+c-((c-a)+s))+2*(c-a) =
          2*(t+c)+((c-a)-T); omega)
    have e₂ := B₂.quadPart_eq_arms (a := x+b+s) (b := N-(x+b+T))
      (k := N-((c-a)+s)) (m := (c-a)-T)
      (by change x+b+s+(N-(x+b+T))+(N-((c-a)+s))+2*(c-a) =
          2*N+((c-a)-T); omega)
    rw [e₁, e₂]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u ≤ (c-a)-T := by have := Finset.mem_range.mp hu; omega
    have hv' : (c-a)-T-u ≤ (c-a)-T := Nat.sub_le _ _
    have H := used_quadratic_arms E f Ccap Camb capHr ambientHr ambientRoom before inHead
      beforeClose landing positive proper low hu'
    have H' := used_quadratic_arms E f Ccap Camb capHr ambientHr ambientRoom before inHead
      beforeClose landing positive proper low hv'
    dsimp only at H H'
    dsimp only [B₁, B₂]
    rw [H.1, H.2.2, H'.2.1, H'.2.2]

/-- At the positive contact grade, both fixed terms vanish on each actual
board. Their multipliers are read from their own fitted negative blanks; no
comparison of either fixed kernel entry is required. -/
theorem terminal_positive_fixed_zero
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c) (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
    let B₂ := E.pair.turn.board (c-a) ambientHr
    TwoCapsFixedArms.fixedTerm B₁ (x+s) (x+T) ((c-a)+s) T v = 0 ∧
      TwoCapsFixedArms.fixedTerm B₂ (x+b+s) (x+b+T) ((c-a)+s) T v = 0 := by
  have capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
  have openZeros := positive_open_multipliers E f Ccap Camb capHr ambientHr pitch ambientRoom
    before inHead beforeClose landing positive
  have ambientFits := TwoCapsFarPositive.ambient_profile_fits Ccap.room before ambientRoom
    (a := a) (v := v)
  have farZeros := TwoCapsFarPositive.positive_far_multiplier E f Ccap Camb capReach ambientHr pitch
    before inHead landing positive ambientFits.1 ambientFits.2
  dsimp only at farZeros ⊢
  unfold TwoCapsFixedArms.fixedTerm
  have op₁ : ((Layers.cap_input E).1.turn.board (c-a) capHr).arm v
      (((Layers.cap_input E).1.turn.board (c-a) capHr).l-(x+T)) = 0 := openZeros.1
  have op₂ : (E.pair.turn.board (c-a) ambientHr).arm v
      ((E.pair.turn.board (c-a) ambientHr).l-(x+b+T)) = 0 := openZeros.2
  simp only [op₁, op₂, farZeros.1, farZeros.2, zero_mul, sub_self, and_self]

/-- At the contact grade, if the translated moving arms meet the two actual
stopped cuts, both four-arm terms vanish on their own boards. -/
theorem terminal_contact_grade_zero
    {F G P Zs : Diagram} {N t b c d a L : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (H : NaturalHead F N t c b) (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) (proper : (c-a)+s < b)
    (atStop : x+b+T < t+L) (stopBound : L ≤ b+c)
    (firstCross : ((x+b : ℕ) : ℤ)-v ≤ t+c) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
    let B₂ := E.pair.turn.board (c-a) ambientHr
    B₁.arms x T ((c-a)+s) (x+s) (x+T) v = 0 ∧
      B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) v = 0 := by
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  have short : c < b := by omega
  have cap := TwoCapsContact.actual_contact_arms E capReach before inHead beforeClose (by omega) landing
  have fixed := terminal_positive_fixed_zero E f Ccap Camb capReach ambientHr pitch ambientRoom
    before inHead beforeClose landing positive
  have moving := stopped_continuation_moving_zero (h := E.pair.turn) H S ambientHr
    before inHead short landing atStop stopBound firstCross
  dsimp only at cap fixed ⊢
  constructor
  · rw [cap, fixed.1]
  · unfold Board.arms
    have first : (E.pair.turn.board (c-a) ambientHr).ent
        (((x+b : ℕ) : ℤ)-v) (((x+b+T : ℕ) : ℤ)) = 0 := by
      simpa only [Nat.cast_add] using moving.1
    have second : (E.pair.turn.board (c-a) ambientHr).ent (x+b+s)
        (((x+b+T : ℕ) : ℤ)+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)+v) = 0 := by
      convert moving.2 using 1; congr 1; push_cast; ring
    have second' : (E.pair.turn.board (c-a) ambientHr).ent
        (((x+b+s : ℕ) : ℤ))
        (((x+b+T : ℕ) : ℤ)+(((c-a)+s : ℕ) : ℤ)-
          ((E.pair.turn.board (c-a) ambientHr).e : ℤ)+v) = 0 := by
      change (E.pair.turn.board (c-a) ambientHr).ent
        (((x+b+s : ℕ) : ℤ))
        (((x+b+T : ℕ) : ℤ)+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)+v) = 0
      simpa only [Nat.cast_add] using second
    rw [first, second', mul_zero, mul_zero]
    have fixed₂ := fixed.2
    unfold TwoCapsFixedArms.fixedTerm at fixed₂
    simpa only [zero_sub, neg_zero, zero_add, Nat.cast_add] using fixed₂

/-- The two actual fitted ordered equations have equal derivative and
quadratic sides, hence equal complete linear sums. Derivatives vanish by the
actual measured blank; no last-column equality is used. -/
theorem terminal_ordered_comparison
    {F G P Zs : Diagram} {N t b c d a L : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (H : NaturalHead F N t c b) (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) (proper : (c-a)+s < b)
    (atStop : x+b+T < t+L) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
    let B₂ := E.pair.turn.board (c-a) ambientHr
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧ x+b+s < N ∧ x+b+T < N ∧
    B₁.deriv (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      B₂.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) ∧
    quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) =
      ∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u := by
  let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
  let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
  let B₂ := E.pair.turn.board (c-a) ambientHr
  have bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd bpos Ccap.dvd
  have cd := Ccap.lt
  have room := Ccap.room
  have dirpos : 0 < (c-a)+s := by omega
  have afterCut : t+c < x+b+s := by omega
  have fit := TwoCapsContinuationFit.fitted_continuation_equation E.pair.turn H S ambientHr
    before inHead afterCut atStop (Nat.sub_le _ _) dirpos
  rcases fit with ⟨cut₁, cut₂, _, _, _, rowFit, colFit, _, _, _⟩
  have zeroDerivatives := terminal_derivatives_zero E f Ccap Camb capHr ambientHr pitch ambientRoom
    before inHead beforeClose proper
  have derivative := zeroDerivatives.1.trans zeroDerivatives.2.symm
  have quadratic := terminal_quadratic_agree E f Ccap Camb capHr ambientHr ambientRoom
    before inHead beforeClose landing positive proper
  have equations := TwoCapsTranslatedContact.paired_ordered_equations B₁ B₂
    (η := c-a) (x₁ := x) (x₂ := x+b) (s := s) (T := T) (U := N+(c-a)+1)
    rfl rfl (by change x+s ≤ t+c; omega) (by change x+b+s ≤ N; omega)
    (by change x+T ≤ t+c; omega) (by change x+b+T ≤ N; omega)
    dirpos (by change (c-a)+s ≤ t+c; omega) (by change (c-a)+s ≤ N; omega)
    (by change (c-a)+(t+c) < N+(c-a)+1; omega)
    (by change (c-a)+N < N+(c-a)+1; omega)
  have sums :
      (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) =
      ∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u := by
    have h₁ := equations.1
    have h₂ := equations.2
    change B₁.deriv (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) +
        quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) at h₁
    change B₂.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) +
        quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) at h₂
    linear_combination -h₁ + derivative - quadratic + h₂
  exact ⟨cut₁, cut₂, rowFit, colFit, derivative, quadratic, sums⟩

/-- Complete positive-grade terminal-contact comparison on the two actual
fitted boards. The two derivatives vanish, the paired quadratics agree, the
complete ordered linear sums agree, and the two contact-grade arm expressions
vanish by the genuine stopped cuts. -/
theorem terminal_complete_contact
    {F G P Zs : Diagram} {N t b c d a L : ℕ} [NeZero b]
    (E : Layers.CapData F G P Zs N t c)
    (H : NaturalHead F N t c b) (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (f : ℕ → ZMod b → HField)
    (Ccap : CapLists (Layers.cap_input E).1 t b c d a f)
    (Camb : CapLists E.pair t b c d a f)
    (capReach : (Layers.cap_input E).1.turn.ReachLE (c-a))
    (ambientHr : ∀ r k, r+k+(c-a) < N → ent E.pair.turn.xM r k = 0)
    (pitch : b ∣ t) (ambientRoom : 2*t+c ≤ N)
    {x s T v : ℕ} (before : x+s < t) (inHead : t ≤ x+T)
    (beforeClose : x+T < t+c) (landing : x+T+s+v = t+c)
    (positive : T+v < (c-a)+s) (proper : (c-a)+s < b)
    (atStop : x+b+T < t+L) (stopBound : L ≤ b+c)
    (firstCross : ((x+b : ℕ) : ℤ)-v ≤ t+c) :
    let capHr := TwoCapsContact.board_reach_of_actual capReach (by omega)
    let B₁ := (Layers.cap_input E).1.turn.board (c-a) capHr
    let B₂ := E.pair.turn.board (c-a) ambientHr
    IsCut F (t+c) ∧ IsCut F (t+(L-1)) ∧ x+b+s < N ∧ x+b+T < N ∧
    B₁.deriv (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) = 0 ∧
    B₂.deriv (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) = 0 ∧
    quadPart B₁.X (x+s) ((t+c)-(x+T)) ((t+c)-((c-a)+s)) =
      quadPart B₂.X (x+b+s) (N-(x+b+T)) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+(c-a)+1), B₁.arms x T ((c-a)+s) (x+s) (x+T) u) =
      (∑ u ∈ Finset.range (N+(c-a)+1), B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) u) ∧
    B₁.arms x T ((c-a)+s) (x+s) (x+T) v = 0 ∧
      B₂.arms (x+b : ℕ) T ((c-a)+s) (x+b+s) (x+b+T) v = 0 := by
  have compared := terminal_ordered_comparison E H S f Ccap Camb capReach ambientHr pitch
    ambientRoom before inHead beforeClose landing positive proper atStop
  have grades := terminal_contact_grade_zero E H S f Ccap Camb capReach ambientHr pitch
    ambientRoom before inHead beforeClose landing positive proper atStop stopBound firstCross
  have zeros := terminal_derivatives_zero E f Ccap Camb
    (TwoCapsContact.board_reach_of_actual capReach (by omega)) ambientHr pitch ambientRoom
    before inHead beforeClose proper
  rcases compared with ⟨cut₁, cut₂, rowFit, colFit, _, quad, sums⟩
  exact ⟨cut₁, cut₂, rowFit, colFit, zeros.1, zeros.2, quad, sums, grades.1, grades.2⟩

end SkewExistenceAyb.Placements.TwoCapsContactDerivative
