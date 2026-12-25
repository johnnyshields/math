/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentActualPairLower

/-! Complementary actual fits for a changed terminal slab pair. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.OneShort
  SkewGluing SkewRestorationClock.Words Finset

/-- The forward private-window margin contains the entire unwrapped part
of the phase orbit, on the actual pair. -/
theorem terminal_pair_forward_margin {N b c i j : ℕ} [NeZero b]
    (span : c ≤ N ∧ b ∣ N - c)
    (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0) :
    b - (i : ZMod b).val ≤ N - (j + c + b) := by
  let a : ZMod b := i
  let R := N - (j + c + b)
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have ap : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr off)
  have Nphase : (N : ZMod b) = c := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 span.2
    rwa [Nat.cast_sub span.1, sub_eq_zero] at e
  have rphase : (R : ZMod b) = -a := by
    dsimp [R, a]
    rw [Nat.cast_sub (by have := wj.2; omega), Nat.cast_add, Nat.cast_add,
      Nphase, ZMod.natCast_self, add_zero, ← same]
    ring
  have div : b ∣ R + a.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_add, rphase, ZMod.natCast_zmod_val]
    exact neg_add_cancel a
  have large := Nat.le_of_dvd (by omega : 0 < R + a.val) div
  dsimp [R, a] at *
  omega

/-- All forward shifts through the unwrapped threshold have the two real
private windows; no corner difference is relocated. -/
theorem terminal_pair_forward_windows {N b c i j t : ℕ} [NeZero b]
    (span : c ≤ N ∧ b ∣ N - c)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (short : t ≤ b - (i : ZMod b).val) :
    InWindow N b c (i + t) ∧ InWindow N b c (j + t) := by
  have margin := terminal_pair_forward_margin span wj same off
  exact (actual_pair_arrival_fit_interval wi wj ij).2 (by omega)

/-- Actual half-turns reverse the pair, remain in the private window and have
phase `-a`, with no assumption about equality of corner differences. -/
theorem terminal_pair_rotated_windows {N b c i j : ℕ} [NeZero b]
    (span : c ≤ N ∧ b ∣ N - c)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) :
    InWindow N b c (N - (j + c)) ∧ InWindow N b c (N - (i + c)) ∧
      N - (j + c) ≤ N - (i + c) ∧
      ((N - (j + c) : ℕ) : ZMod b) = -(i : ZMod b) ∧
      ((N - (i + c) : ℕ) : ZMod b) = -(i : ZMod b) := by
  have Nphase : (N : ZMod b) = c := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 span.2
    rwa [Nat.cast_sub span.1, sub_eq_zero] at e
  have p : ((N - (j + c) : ℕ) : ZMod b) = -(i : ZMod b) := by
    rw [Nat.cast_sub (by have := wj.2; omega), Nat.cast_add, Nphase, ← same]
    ring
  have q : ((N - (i + c) : ℕ) : ZMod b) = -(i : ZMod b) := by
    rw [Nat.cast_sub (by have := wi.2; omega), Nat.cast_add, Nphase]
    ring
  refine ⟨?_, ?_, by omega, p, q⟩
  · dsimp [InWindow] at *; omega
  · dsimp [InWindow] at *; omega

/-- Wrapping a forward shift produces a strictly shorter complementary shift;
its grade fits whenever the original grade fits. -/
theorem terminal_pair_complementary_phase {H b : ℕ} [NeZero b] (a t : ZMod b)
    (out : a + t ≠ 0) (wrap : b ≤ a.val + t.val)
    (tfit : H + t.val < b) :
    (a + t).val = a.val + t.val - b ∧
      0 < (a + t).val ∧ (a + t).val < a.val ∧ H + (a + t).val < b := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have small : a.val + t.val - b < b := by omega
  have cast : (((a.val + t.val - b : ℕ) : ZMod b)) = a + t := by
    rw [Nat.cast_sub wrap, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
  have val : (a + t).val = a.val + t.val - b := by rw [← cast, ZMod.val_natCast_of_lt small]
  have pos : 0 < (a + t).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero (a + t)).not.mpr out)
  exact ⟨val, pos, by omega, by omega⟩

/-- The actual turned pair fits the complementary shift whenever the original
forward shift wraps; the grade fit and strict shift positivity are retained. -/
theorem terminal_pair_wrapped_windows {N H b c i j : ℕ} [NeZero b]
    (span : c ≤ N ∧ b ∣ N - c)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0) (t : ZMod b)
    (out : (i : ZMod b) + t ≠ 0) (wrap : b ≤ (i : ZMod b).val + t.val)
    (tfit : H + t.val < b) :
    let s := ((i : ZMod b) + t).val
    0 < s ∧ s < (i : ZMod b).val ∧ H + s < b ∧
      InWindow N b c (N - (j + c) + s) ∧
      InWindow N b c (N - (i + c) + s) ∧
      ((N - (j + c) : ℕ) : ZMod b) + s = t := by
  let a : ZMod b := i
  let s := (a + t).val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have ap : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr off)
  have comp := terminal_pair_complementary_phase a t out wrap tfit
  have rotated := terminal_pair_rotated_windows span wi wj ij same
  have negCast : (((b - a.val : ℕ) : ZMod b)) = -a := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp
  have negVal : (-a).val = b - a.val := by
    rw [← negCast, ZMod.val_natCast_of_lt (by omega)]
  have offTurn : ((N - (j + c) : ℕ) : ZMod b) ≠ 0 := by
    rw [rotated.2.2.2.1]
    exact neg_ne_zero.mpr off
  have sameTurn : ((N - (j + c) : ℕ) : ZMod b) = (N - (i + c) : ℕ) :=
    rotated.2.2.2.1.trans rotated.2.2.2.2.symm
  have fitShort : s ≤ b - (((N - (j + c) : ℕ) : ZMod b)).val := by
    rw [rotated.2.2.2.1, negVal]
    dsimp [s]
    omega
  have fits := terminal_pair_forward_windows span rotated.1 rotated.2.1 rotated.2.2.1
    sameTurn offTurn fitShort
  have phase : ((N - (j + c) : ℕ) : ZMod b) + s = t := by
    rw [rotated.2.2.2.1]
    dsimp [s]
    simp only [ZMod.natCast_zmod_val]
    abel
  exact ⟨comp.2.1, comp.2.2.1, comp.2.2.2, fits.1, fits.2, phase⟩

/-- A turned test only consumes the complementary grade fit; the original
wrapped grade itself need not fit. -/
theorem terminal_pair_wrapped_windows_of_complement_fit {N H b c i j : ℕ} [NeZero b]
    (span : c ≤ N ∧ b ∣ N - c)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0) (t : ZMod b)
    (out : (i : ZMod b) + t ≠ 0) (wrap : b ≤ (i : ZMod b).val + t.val)
    (fit : H + ((i : ZMod b) + t).val < b) :
    let s := ((i : ZMod b) + t).val
    0 < s ∧ s < (i : ZMod b).val ∧ H + s < b ∧
      InWindow N b c (N - (j + c) + s) ∧
      InWindow N b c (N - (i + c) + s) ∧
      ((N - (j + c) : ℕ) : ZMod b) + s = t := by
  have tv := ZMod.val_lt t
  have e := terminal_pair_wrapped_windows (H := 0) span wi wj ij same off t out wrap (by omega)
  dsimp only at e ⊢
  exact ⟨e.1, e.2.1, fit, e.2.2.2⟩

/-- A turned shifted corner difference is the negative of the original pair's
literal backward difference, not its forward translated difference. -/
theorem terminal_pair_turn_arrival {F B : Diagram} {N b c i j s : ℕ}
    {h : Coequal F B N} (wi : InWindow N b c i) (wj : InWindow N b c j)
    (si : s ≤ i) (sj : s ≤ j) :
    actualPairArrival h.rot c (N - (j + c)) (N - (i + c)) s =
      -actualPairArrival h c (i - s) (j - s) 0 := by
  have fitJ : N - (j + c) + s + c ≤ N := by have := wj.2; omega
  have fitI : N - (i + c) + s + c ≤ N := by have := wi.2; omega
  have first := entryAt_turn h.left h.span_left h.rot.left h.rot.span_left
    (T := c) (y := N - (j + c) + s) fitJ
  have second := entryAt_turn h.left h.span_left h.rot.left h.rot.span_left
    (T := c) (y := N - (i + c) + s) fitI
  have castJ : N - (N - (j + c) + s) - c = j - s := by have := wj.2; omega
  have castI : N - (N - (i + c) + s) - c = i - s := by have := wi.2; omega
  rw [castJ] at first
  rw [castI] at second
  unfold actualPairArrival
  simp only [Nat.add_zero]
  rw [first, second]
  ring

/-- At grade H the turned measured profile is the original profile reflected
in phase; this is an identity of completed lists, not a missing grid read. -/
theorem terminal_pair_turned_profile {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (x : ZMod b) :
    -Fu H x = Fu H (-x) := by
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have Hb : H < b := by have := S.step; omega
  simpa only [sub_self, zero_sub] using (S.reflect H Hb x).symm

/-- At a wrapped direction the genuinely turned ordered test gives a reverse
weighted relation. Its arriving coefficient is the original pair's literal
backward difference, which is not identified with the forward arrival. -/
theorem terminal_pair_wrapped_reverse_row {F B : Diagram} {N H Q b c d L i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L)
    (t : ZMod b) (out : (i : ZMod b) + t ≠ 0)
    (wrap : b ≤ (i : ZMod b).val + t.val) (Hc : H ≤ c)
    (complementFit : H + ((i : ZMod b) + t).val < b)
    (delay : H ≤ delayAt Fu (i : ZMod b)) :
    let s := ((i : ZMod b) + t).val;
    -actualPairArrival h c i j 0 *
        (Fu H ((i : ZMod b) + t) - Fu H t) +
      (Fu H ((i : ZMod b) + t) - Fu H i) *
        actualPairArrival h c (i - s) (j - s) 0 = 0 := by
  let a : ZMod b := i
  let s := (a + t).val
  let p := N - (j + c)
  let q := N - (i + c)
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by omega
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  change b ≤ a.val + t.val at wrap
  have t0 : t ≠ 0 := by
    intro tz
    have val := congrArg ZMod.val tz
    simp only [ZMod.val_zero] at val
    omega
  have geometry := terminal_pair_wrapped_windows_of_complement_fit S.span wi wj ij same off
    t out wrap complementFit
  change 0 < s ∧ s < a.val ∧ H + s < b ∧
    InWindow N b c (p + s) ∧ InWindow N b c (q + s) ∧ (p : ZMod b) + s = t at geometry
  have turns := terminal_pair_rotated_windows S.span wi wj ij same
  have phaseP : (p : ZMod b) = -a := turns.2.2.2.1
  have phaseQ : (q : ZMod b) = -a := turns.2.2.2.2
  have sameTurn : (p : ZMod b) = q := phaseP.trans phaseQ.symm
  have offTurn : (p : ZMod b) ≠ 0 := by rw [phaseP]; exact neg_ne_zero.mpr off
  have haTurn : (p : ZMod b) ∈ Slab.H b L := by
    rw [phaseP]
    exact (Slab.H b L).neg_mem ha
  have outTurn : (p : ZMod b) + s ≠ 0 := by
    rw [geometry.2.2.2.2.2]
    exact t0
  have earlier : ∀ u < H, Function.Periodic (Fu u) a :=
    (le_delayAt Hb.le).1 delay
  have delayTurn : H ≤ delayAt (fun u r => -Fu u r) (p : ZMod b) := by
    apply (le_delayAt Hb.le).2
    intro u uH z
    rw [phaseP]
    exact congrArg Neg.neg ((earlier u uH).neg z)
  have headFF : NaturalHead (rotate (rotate F)) N Q c b := by simpa only [rotate_rotate] using headF
  have shortTurn : ShortItems (rotate F) (b + c) := shortItems_turn h shortF
  have row := actual_pair_paid_row (shorter_lists_rot h S) H0 headRF headFF bQ dvd room
    shortTurn (offsetGrowth_neg growth) HL Lb turns.1 turns.2.1
    geometry.2.2.2.1 geometry.2.2.2.2.1 sameTurn offTurn haTurn outTurn
    Hc geometry.1 geometry.2.2.1 delayTurn
  have si : s ≤ i := by have := wi.1; have := geometry.2.1; omega
  have sj : s ≤ j := by have := wj.1; have := geometry.2.1; omega
  have orig := terminal_pair_turn_arrival (h := h) wi wj (s := 0) (by omega) (by omega)
  have back := terminal_pair_turn_arrival (h := h) wi wj (s := s) si sj
  change actualPairArrival h.rot c p q 0 = -actualPairArrival h c i j 0 at orig
  change actualPairArrival h.rot c p q s = -actualPairArrival h c (i - s) (j - s) 0 at back
  rw [orig, back, geometry.2.2.2.2.2, phaseP] at row
  have sPhase : (s : ZMod b) = a + t := ZMod.natCast_zmod_val _
  rw [sPhase] at row
  have refl (x : ZMod b) : -Fu H x = Fu H (-x) := terminal_pair_turned_profile S x
  simp only [refl, neg_neg] at row
  have refl2 (x : ZMod b) : Fu H (-x) = -Fu H x := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb x
  rw [refl2 t, refl2 (a + t)] at row
  dsimp only
  linear_combination row

/-- The reverse row propagates a zero from destination to source when the
original pair really changes. It does not assert the converse propagation. -/
theorem terminal_pair_reverse_zero_implication {K : Type*} [Field K]
    {w source destination backward : K} (w0 : w ≠ 0)
    (row : -w * (destination - source) + destination * backward = 0)
    (destinationZero : destination = 0) : source = 0 := by
  rw [destinationZero] at row
  have prod : w * source = 0 := by linear_combination row
  exact (mul_eq_zero.mp prod).resolve_left w0

/-- The opposite zero propagation would require control of the literal
backward coefficient, not merely the existence of the reverse test. -/
theorem terminal_pair_reverse_zero_obstruction {K : Type*} [Field K]
    {w source destination backward : K}
    (row : -w * (destination - source) + destination * backward = 0)
    (sourceZero : source = 0) :
    destination * (backward - w) = 0 := by
  rw [sourceZero] at row
  linear_combination row

/-- A nonzero literal backward arrival forces the original source profile
to vanish. The reflected pair's genuine shifted windows give the two original
backward private windows; no translated corner value is identified. -/
theorem terminal_pair_backward_arrival_forces_source_zero
    {F B : Diagram} {N H Q b c d i j : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (t : ZMod b) (out : (i : ZMod b) + t ≠ 0)
    (wrap : b ≤ (i : ZMod b).val + t.val)
    (complementFit : H + ((i : ZMod b) + t).val < b)
    (nonzero : actualPairArrival h c
      (i - ((i : ZMod b) + t).val) (j - ((i : ZMod b) + t).val) 0 ≠ 0) :
    Fu H t = 0 := by
  let a : ZMod b := i
  let s := (a + t).val
  let p := N - (j + c)
  let q := N - (i + c)
  change actualPairArrival h c (i - s) (j - s) 0 ≠ 0 at nonzero
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  have av := ZMod.val_lt a
  have geometry := terminal_pair_wrapped_windows_of_complement_fit S.span wi wj ij same off
    t out wrap complementFit
  change 0 < s ∧ s < a.val ∧ H + s < b ∧
    InWindow N b c (p + s) ∧ InWindow N b c (q + s) ∧ (p : ZMod b) + s = t at geometry
  have si : s ≤ i := by have := wi.1; have := geometry.2.1; omega
  have sj : s ≤ j := by have := wj.1; have := geometry.2.1; omega
  have wbI : InWindow N b c (i - s) := by
    have qfit := geometry.2.2.2.2.1
    dsimp [InWindow, q] at *
    omega
  have wbJ : InWindow N b c (j - s) := by
    have pfit := geometry.2.2.2.1
    dsimp [InWindow, p] at *
    omega
  have sPhase : (s : ZMod b) = a + t := ZMod.natCast_zmod_val _
  have backPhase : ((i - s : ℕ) : ZMod b) = -t := by
    rw [Nat.cast_sub si, sPhase]
    change a - (a + t) = -t
    abel
  have sameBack : ((i - s : ℕ) : ZMod b) = (j - s : ℕ) := by
    rw [Nat.cast_sub si, Nat.cast_sub sj, same]
  have t0 : t ≠ 0 := by
    intro eq
    have tv := congrArg ZMod.val eq
    simp only [ZMod.val_zero] at tv
    change b ≤ a.val + t.val at wrap
    omega
  have offBack : ((i - s : ℕ) : ZMod b) ≠ 0 := by
    rw [backPhase]
    exact neg_ne_zero.mpr t0
  have close : ((i - s : ℕ) : ZMod b) + c ≠ c := by
    intro eq
    apply offBack
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have changed : entryAt h.left h.span_left c (i - s) ≠
      entryAt h.left h.span_left c (j - s) := by
    intro eq
    apply nonzero
    simp only [actualPairArrival, Nat.add_zero, eq, sub_self]
  have zero := natural_private_changing_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth S.width wbI wbJ sameBack offBack close changed
  have z : Fu H (-t) = 0 := by simpa only [backPhase] using zero.2.2.2.1
  have reflection : Fu H (-t) = -Fu H t := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb t
  rw [reflection, neg_eq_zero] at z
  exact z

/-- The wrapped test pays equality at a nonzero source and propagates zeros
only backward. At a zero source its exact remaining coefficient is retained. -/
theorem terminal_pair_wrapped_test {F B : Diagram} {N H Q b c d L i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j)
    (t : ZMod b) (out : (i : ZMod b) + t ≠ 0)
    (wrap : b ≤ (i : ZMod b).val + t.val) (Hc : H ≤ c)
    (complementFit : H + ((i : ZMod b) + t).val < b)
    (delay : H ≤ delayAt Fu (i : ZMod b)) :
    let P := Fu H
    let s := ((i : ZMod b) + t).val
    let w := actualPairArrival h c i j 0
    let v := actualPairArrival h c (i - s) (j - s) 0
    (P ((i : ZMod b) + t) = 0 → P t = 0) ∧
      (P t ≠ 0 → P ((i : ZMod b) + t) = P t) ∧
      (P t = 0 → P ((i : ZMod b) + t) * (v - w) = 0) := by
  have base := actual_pair_changed_corner_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth wi wj same off changed
  have row := terminal_pair_wrapped_reverse_row S H0 headF headRF bQ dvd room shortF growth
    HL Lb wi wj ij same off ha t out wrap Hc complementFit delay
  dsimp only at row ⊢
  rw [base.2, sub_zero] at row
  have zback := terminal_pair_backward_arrival_forces_source_zero S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth wi wj ij same off t out wrap complementFit
  constructor
  · intro destZero
    exact terminal_pair_reverse_zero_implication base.1 row destZero
  constructor
  · intro sourceNe
    have backZero : actualPairArrival h c (i - ((i : ZMod b) + t).val)
        (j - ((i : ZMod b) + t).val) 0 = 0 := by
      by_contra ne
      exact sourceNe (zback ne)
    rw [backZero, mul_zero, add_zero] at row
    have diff : Fu H ((i : ZMod b) + t) - Fu H t = 0 := by
      have prod := (mul_eq_zero.mp row).resolve_left (neg_ne_zero.mpr base.1)
      exact prod
    exact sub_eq_zero.mp diff
  · intro sourceZero
    exact terminal_pair_reverse_zero_obstruction row sourceZero

/-- A nonzero phase and its negative have the usual complementary natural
representatives, including at the terminal seam. -/
theorem terminal_pair_neg_val {b : ℕ} [NeZero b] (x : ZMod b) (x0 : x ≠ 0) :
    (-x).val = b - x.val := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have xv := ZMod.val_lt x
  have xp : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr x0)
  have cast : (((b - x.val : ℕ) : ZMod b)) = -x := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp
  rw [← cast, ZMod.val_natCast_of_lt (by omega)]

/-- Pairing a wrapped reverse test with the genuinely fitted reflected reverse
test gives the missing zero implication. Thus the original wrapped grade-H
values agree without identifying the two physical arrival coefficients. -/
theorem terminal_pair_wrapped_comparison {F B : Diagram} {N H Q b c d L i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j)
    (t : ZMod b) (out : (i : ZMod b) + t ≠ 0)
    (wrap : b ≤ (i : ZMod b).val + t.val) (Hc : H ≤ c)
    (tfit : H + t.val < b) (delay : H ≤ delayAt Fu (i : ZMod b)) :
    Fu H ((i : ZMod b) + t) = Fu H t := by
  let a : ZMod b := i
  let x : ZMod b := a + t
  let r : ZMod b := -x
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have t0 : t ≠ 0 := by
    intro eq
    have v := congrArg ZMod.val eq
    simp only [ZMod.val_zero] at v
    change b ≤ a.val + t.val at wrap
    omega
  have x0 : x ≠ 0 := out
  have comp := terminal_pair_complementary_phase a t out wrap tfit
  have xsmall : x.val < a.val := comp.2.2.1
  have margin := coincident_nonzero_subgroup_bounds Lb ha off
  change L ≤ a.val ∧ a.val + L ≤ b at margin
  have tlarge : H < t.val := by change b ≤ a.val + t.val at wrap; omega
  have rval : r.val = b - x.val := terminal_pair_neg_val x x0
  have negt : (-t).val = b - t.val := terminal_pair_neg_val t t0
  have outR : a + r = -t := by dsimp [r, x]; abel
  have outR0 : a + r ≠ 0 := by rw [outR]; exact neg_ne_zero.mpr t0
  have wrapR : b ≤ a.val + r.val := by rw [rval]; omega
  have fitR : H + (a + r).val < b := by rw [outR, negt]; omega
  have fitT : H + x.val < b := comp.2.2.2
  have first := terminal_pair_wrapped_test S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb wi wj ij same off ha changed t out wrap Hc fitT delay
  have second := terminal_pair_wrapped_test S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth HL Lb wi wj ij same off ha changed r outR0 wrapR Hc fitR delay
  dsimp only at first second
  have reflection (z : ZMod b) : Fu H (-z) = -Fu H z := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb z
  by_cases source : Fu H t = 0
  · have negSource : Fu H (a + r) = 0 := by rw [outR, reflection, source, neg_zero]
    have negDest := second.1 negSource
    change Fu H (-x) = 0 at negDest
    rw [reflection, neg_eq_zero] at negDest
    exact negDest.trans source.symm
  · exact first.2.1 source

/-- A nonwrapped direction uses the original actual pair and its real
forward shifted windows, with every ordered residual paid. -/
theorem terminal_pair_forward_paid_row {F B : Diagram} {N H Q b c d L i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (t : ZMod b) (t0 : t ≠ 0)
    (out : (i : ZMod b) + t ≠ 0) (nowrap : (i : ZMod b).val + t.val ≤ b)
    (Hc : H ≤ c) (tfit : H + t.val < b) (delay : H ≤ delayAt Fu (i : ZMod b)) :
    actualPairArrival h c i j 0 * (Fu H ((i : ZMod b) + t) - Fu H t) +
      (Fu H i + Fu H t) * actualPairArrival h c i j t.val = 0 := by
  have windows := terminal_pair_forward_windows S.span wi wj ij same off (t := t.val) (by omega)
  have pos : 0 < t.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr t0)
  have out' : (i : ZMod b) + (t.val : ZMod b) ≠ 0 := by
    simpa only [ZMod.natCast_zmod_val] using out
  have row := actual_pair_paid_row S H0 headF headRF bQ dvd room shortF growth
    HL Lb wi wj windows.1 windows.2 same off ha out' Hc pos tfit delay
  simpa only [ZMod.natCast_zmod_val] using row

/-- On any coset with the real grade fit at every representative, the
original changed pair preserves the whole grade-H profile. Forward tests pay
unwrapped directions; paired reflected reverse tests pay wrapped directions. -/
theorem terminal_pair_fitted_coset_comparison {F B : Diagram} {N H Q b c d L i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j)
    (Hc : H ≤ c) (delay : H ≤ delayAt Fu (i : ZMod b))
    (r : ZMod b) (cosetFit : ∀ t : ZMod b, t - r ∈ Slab.H b L → H + t.val < b) :
    ∀ t : ZMod b, t - r ∈ Slab.H b L → Fu H ((i : ZMod b) + t) = Fu H t := by
  let a : ZMod b := i
  let C : Set (ZMod b) := {t | t - r ∈ Slab.H b L}
  let Z : Set (ZMod b) := {t | t ∈ C ∧ Fu H t = 0}
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by omega
  have zero := coincident_profile_zero_class S
  have base := actual_pair_changed_corner_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth wi wj same off changed
  have aZero : Fu H a = 0 := base.2
  have stable : ∀ t ∈ C, a + t ∈ C := by
    intro t ht
    change t - r ∈ Slab.H b L at ht
    change a + t - r ∈ Slab.H b L
    have sum := (Slab.H b L).add_mem ha ht
    convert sum using 1
    abel
  have wrapped : ∀ t ∈ C, a + t ≠ 0 → b ≤ a.val + t.val → Fu H (a + t) = Fu H t := by
    intro t ht out wrap
    exact terminal_pair_wrapped_comparison S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth HL Lb wi wj ij same off ha changed t out wrap Hc (cosetFit t ht) delay
  have row : ∀ t ∈ C, t ≠ 0 → a + t ≠ 0 → a.val + t.val ≤ b →
      actualPairArrival h c i j 0 * (Fu H (a + t) - Fu H t) +
        (Fu H a + Fu H t) * actualPairArrival h c i j t.val = 0 := by
    intro t ht tz out nw
    exact terminal_pair_forward_paid_row S H0 headF headRF bQ dvd room shortF growth
      HL Lb wi wj ij same off ha t tz out nw Hc (cosetFit t ht) delay
  have maps : Set.MapsTo (fun t => a + t) Z Z := by
    rintro t ⟨ht, tz⟩
    refine ⟨stable t ht, ?_⟩
    by_cases t0 : t = 0
    · simpa only [t0, add_zero] using aZero
    by_cases out : a + t = 0
    · simpa only [out] using zero
    by_cases wrap : b ≤ a.val + t.val
    · rw [wrapped t ht out wrap, tz]
    · have e := row t ht t0 out (by omega)
      rw [aZero, tz, sub_zero, add_zero, zero_mul, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left base.1
  have onto : Set.SurjOn (fun t => a + t) Z Z :=
    ((Set.toFinite Z).injOn_iff_bijOn_of_mapsTo maps).1
      (add_right_injective a).injOn |>.surjOn
  intro t ht
  by_cases tz : Fu H t = 0
  · rw [(maps ⟨ht, tz⟩).2, tz]
  have target : Fu H (a + t) ≠ 0 := fun eq => by
    obtain ⟨u, hu, e⟩ := onto ⟨stable t ht, eq⟩
    exact tz (add_right_injective a e ▸ hu.2)
  have t0 : t ≠ 0 := by intro eq; apply tz; simpa only [eq] using zero
  have out : a + t ≠ 0 := by intro eq; apply target; simpa only [eq] using zero
  by_cases wrap : b ≤ a.val + t.val
  · exact wrapped t ht out wrap
  change ¬b ≤ (i : ZMod b).val + t.val at wrap
  have windows := terminal_pair_forward_windows S.span wi wj ij same off
    (t := t.val) (by omega)
  have arrivalZero : actualPairArrival h c i j t.val = 0 := by
    by_contra ne
    have out' : (i : ZMod b) + (t.val : ZMod b) ≠ 0 := by
      simpa only [ZMod.natCast_zmod_val] using out
    have z := actual_pair_arrival_forces_zero S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth windows.1 windows.2 same out' ne
    apply target
    simpa only [ZMod.natCast_zmod_val] using z
  have nw : a.val + t.val ≤ b := by dsimp [a]; omega
  have e := row t ht t0 out nw
  rw [arrivalZero, mul_zero, add_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left base.1)

/-- For a genuinely chosen changed pair of private windows, including a last
root, a delay-H discrepancy is impossible in the branch `0<H≤c`. -/
theorem terminal_pair_delay_ne_height {F B : Diagram} {N H Q b c d i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j)
    (Hc : H ≤ c) : delayAt Fu (i : ZMod b) ≠ H := by
  intro delay
  let a : ZMod b := i
  change delayAt Fu a = H at delay
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have Hb : H < b := by omega
  obtain ⟨L, Lb, dL, HL, LP, exactGroup, member⟩ :=
    exists_exact_earlier_period_generator S H0
  have ha : a ∈ Slab.H b L := (member a).1 (by rw [delay])
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos Lb b0
  have d_le := Nat.le_of_dvd L0 dL
  have wide : 2 * H < L := by omega
  have period : Function.Periodic (Fu H) a := by
    intro r
    by_cases high : L ≤ r.val % L + H
    · have outside : r ∉ Slab.H b L := by
        intro hr
        have div : L ∣ r.val := (Slab.mem_H_nat (b := b) Lb r.val).1 (by
          simpa only [ZMod.natCast_zmod_val] using hr)
        have rem := Nat.mod_eq_zero_of_dvd div
        omega
      obtain ⟨out', low⟩ := reflected_high_endpoint_remainder Lb a r ha outside high
      let s : ZMod b := -a - r
      have fits : ∀ t : ZMod b, t - s ∈ Slab.H b L → H + t.val < b := by
        intro t ht
        exact low_endpoint_coset_fits Lb wide s t low ht
      have comparison := terminal_pair_fitted_coset_comparison S H0 headF headRF headB headRB
        bQ dvd room shortF shortRB growth HL Lb wi wj ij same off ha changed Hc
        (by rw [delay]) s fits s (by simpa only [sub_self] using (Slab.H b L).zero_mem)
      have reflection (x : ZMod b) : Fu H (-x) = -Fu H x := by
        simpa only [sub_self, zero_sub] using S.reflect H Hb x
      have e1 : a + s = -r := by dsimp [s]; abel
      have e2 : s = -(a + r) := by dsimp [s]; abel
      rw [e1, e2, reflection, reflection] at comparison
      have eq : Fu H (a + r) = Fu H r := neg_injective comparison.symm
      simpa only [add_comm] using eq
    · have fitCoset : ∀ t : ZMod b, t - r ∈ Slab.H b L → H + t.val < b := by
        intro t ht
        by_cases low : r.val % L ≤ H
        · exact low_endpoint_coset_fits Lb wide r t low ht
        · have lo : H < r.val % L := by omega
          have hi : r.val % L + H < L := by omega
          exact (coincident_middle_coset_fits H0 HL Lb r t lo hi ht).2
      have eq := terminal_pair_fitted_coset_comparison S H0 headF headRF headB headRB
        bQ dvd room shortF shortRB growth HL Lb wi wj ij same off ha changed Hc
        (by rw [delay]) r fitCoset r
          (by simpa only [sub_self] using (Slab.H b L).zero_mem)
      simpa only [add_comm] using eq
  have earlier : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hb.le).1 (by rw [delay])
  have all : ∀ u < H + 1, Function.Periodic (Fu u) a := by
    intro u hu
    rcases lt_or_eq_of_le (by omega : u ≤ H) with lt | eq
    · exact earlier u lt
    · simpa only [eq] using period
  have larger : H + 1 ≤ delayAt Fu a := (le_delayAt (by omega)).2 all
  omega

/-- On the selected reduced profile, every genuinely changed ordered pair of
private windows, including an adjacent last-root pair, avoids delay `m-n`. -/
theorem selected_reduced_terminal_pair_delay_ne_height {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)} (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n < m) (Hc : m - n ≤ c)
    (lose : TwoReadingsLose F B) (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧ b ∣ Q ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        (ShortItems F (b + c) → ShortItems (rotate B) (b + c) →
          ∀ i j : ℕ, InWindow (m + c) b c i → InWindow (m + c) b c j → i ≤ j →
            (i : ZMod b) = j → (i : ZMod b) ≠ 0 →
            entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j →
            delayAt Fu (i : ZMod b) ≠ m - n)) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 (by omega) lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  refine ⟨S, growth, ?_⟩
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have d0 : 0 < d := by have := S.step; omega
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  let : NeZero d := ⟨Nat.ne_of_gt d0⟩
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have five : 5 * Q ≤ m := by have f := TL.five; exact_mod_cast f
  have room : 2 * Q + 3 * b + c ≤ m + c := by omega
  intro shortF shortRB i j wi wj ij same off changed
  exact terminal_pair_delay_ne_height S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth wi wj ij same off changed Hc

end SkewExistenceAyb.Offsets
