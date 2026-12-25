/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropChangingCornerConsume
import SkewExistenceAyb.Placements.CellRow
import SkewExistenceAyb.Placements.TwoCapsTranslatedContact

/-! A real ordered test at the positive coincident grade. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewGluing SkewRestorationClock.Words Finset

/-- The auxiliary zero is forced by reflection in the completed cyclic profile;
it is not a physical gridded sample. -/
theorem coincident_profile_zero_class {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) : Fu H 0 = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  have e := S.reflect H Hb (0 : ZMod b)
  simp only [sub_self] at e
  have two : (2 : HField) * Fu H 0 = 0 := by linear_combination e
  exact (mul_eq_zero.mp two).resolve_left two_ne_zero

/-- In the no-wrap range the two actual shifted corners are exactly the two
entries defining the existing physical arrival, not an unproved relocated copy. -/
theorem coincident_arrival_no_wrap {F B : Diagram} {N b c t : ℕ} [NeZero b]
    (h : Coequal F B N) (a : ZMod b) (nowrap : a.val + t < b) :
    physicalCoincidentArrival h b c (a + t) =
      entryAt h.left h.span_left c (b + a.val + t) -
        entryAt h.left h.span_left c (2 * b + a.val + t) := by
  have val : (a + (t : ZMod b)).val = a.val + t := by
    have e : a + (t : ZMod b) = ((a.val + t : ℕ) : ZMod b) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast_of_lt nowrap]
  simp only [physicalCoincidentArrival, val, Nat.add_assoc]

/-- A wrapped shift lands on the next two physical slabs, not on the two slabs
used in `physicalCoincidentArrival`. The precise missing relocation is visible. -/
theorem coincident_arrival_wrap {F B : Diagram} {N b c t : ℕ} [NeZero b]
    (h : Coequal F B N) (a : ZMod b) (tb : t < b) (wrap : b ≤ a.val + t) :
    let r := (a + t).val
    entryAt h.left h.span_left c (b + a.val + t) -
        entryAt h.left h.span_left c (2 * b + a.val + t) =
      entryAt h.left h.span_left c (2 * b + r) -
        entryAt h.left h.span_left c (3 * b + r) ∧
    physicalCoincidentArrival h b c (a + t) =
      entryAt h.left h.span_left c (b + r) -
        entryAt h.left h.span_left c (2 * b + r) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have low : a.val + t - b < b := by omega
  have eq : (((a.val + t - b : ℕ) : ZMod b)) = a + t := by
    rw [Nat.cast_sub wrap, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
  have rv : (a + (t : ZMod b)).val = a.val + t - b := by
    rw [← eq, ZMod.val_natCast_of_lt low]
  dsimp only
  rw [rv]
  have first : b + a.val + t = 2 * b + (a.val + t - b) := by omega
  have second : 2 * b + a.val + t = 3 * b + (a.val + t - b) := by omega
  refine ⟨by rw [first, second], ?_⟩
  unfold physicalCoincidentArrival
  rw [rv]

/-- The three real multipliers at the coincident grade in the paper's
direction `c+t`. Every coincident list read is off the b-grid. -/
theorem coincident_grade_H_arm_reads {F B : Diagram} {N H b c d y t : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (t0 : 0 < t) (tfit : H + t < b)
    (y0 : 0 < y) (fit : y + c + t < N)
    (offY : ¬b ∣ y) (offYT : ¬b ∣ y + t) :
    let D := h.turn.board (H + c) S.reach
    D.arm H (y + t) = Fu H (y + t) ∧
      D.arm H (N - (c + t)) = -Fu H t ∧
      D.arm H (N - (y + c)) = -Fu H y := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have Hb : H < b := by omega
  have tB : t < b := by omega
  have toff : ¬b ∣ t := Nat.not_dvd_of_pos_of_lt t0 tB
  have yt := S.lists H Hb (y + t) (by omega) (by omega) (by omega) (fun _ => offYT) (by omega)
  have yt' : ent h.turn.xM (y + t) (N - c - (y + t)) = Fu H (y + t) := by
    simpa only [show N + H - (H + c) - (y + t) = N - c - (y + t) by omega,
      Nat.cast_add] using yt
  have yRead := S.lists H Hb y y0 (by omega) (by omega) (fun _ => offY) (by omega)
  have yRead' : ent h.turn.xM y (N - c - y) = Fu H y := by
    simpa only [show N + H - (H + c) - y = N - c - y by omega] using yRead
  have tRead := S.lists H Hb t t0 (by omega) (by omega) (fun _ => toff) (by omega)
  have tRead' : ent h.turn.xM t (N - c - t) = Fu H t := by
    simpa only [show N + H - (H + c) - t = N - c - t by omega] using tRead
  dsimp only
  constructor
  · change armF (ent h.turn.xM) N (H + c) H (y + t) = _
    rw [armF, ite_eq_left (by omega),
      show N + H - (H + c) - (y + t) = N - c - (y + t) by omega, yt']
  constructor
  · change armF (ent h.turn.xM) N (H + c) H (N - (c + t)) = _
    rw [armF, ite_eq_left (by omega),
      show N + H - (H + c) - (N - (c + t)) = t by omega,
      h.turn.ent_skew, show N - (c + t) = N - c - t by omega, tRead']
  · change armF (ent h.turn.xM) N (H + c) H (N - (y + c)) = _
    rw [armF, ite_eq_left (by omega),
      show N + H - (H + c) - (N - (y + c)) = y by omega,
      h.turn.ent_skew, show N - (y + c) = N - c - y by omega, yRead']

/-- The two grade-H moving weights are the actual F entries at `[y,y+c]`
and `[y+t,y+t+c]` on the literal board. -/
theorem coincident_grade_H_moving_entries {F B : Diagram} {N H b c d y t : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (fit : y + c + t < N) :
    let D := h.turn.board (H + c) S.reach
    D.ent ((y : ℤ) + H - H) (y + c : ℕ) = entryAt h.left h.span_left c y ∧
      D.ent (y + t : ℕ) ((y + c : ℤ) + (c + t : ℕ) - (H + c : ℕ) + H) =
        entryAt h.left h.span_left c (y + t) := by
  dsimp only
  have left := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y) (j := y + c) (by omega)
  have right := TwoCapsTranslatedContact.board_entry_actual h.turn S.reach
    (i := y + t) (j := y + t + c) (by omega)
  have eqL : h.turn.left = h.left := Subsingleton.elim _ _
  have eqS : h.turn.span_left = h.span_left := Subsingleton.elim _ _
  rw [eqL, eqS] at left right
  rw [entryAt_eq h.left h.span_left (T := c) (z := y) (by omega),
    entryAt_eq h.left h.span_left (T := c) (z := y + t) (by omega)]
  constructor
  · simpa only [add_sub_cancel_right] using left
  · have cast : ((y + c : ℕ) : ℤ) + (c + t : ℕ) - (H + c : ℕ) + H =
        ((y + t + c : ℕ) : ℤ) := by push_cast; ring
    push_cast at cast
    simp only [Nat.cast_add] at right ⊢
    rw [cast]
    exact right

/-- The two fixed families at the actual `u=H` ordered test, retained verbatim. -/
noncomputable def coincidentFixed {F B : Diagram} {N H b c d y t : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) : HField :=
  let D := h.turn.board (H + c) S.reach
  D.arm H (N - (y + c)) * D.ent ((c + t : ℤ) - ((c : ℤ) - H) - H) (c + t : ℕ) -
    D.arm H (y + t) *
      D.ent ((N : ℤ) - (c + t : ℕ)) ((N : ℤ) - (c + t : ℕ) + ((c : ℤ) - H) + H)

/-- The `u=H` term of the actual signed-reach ordered test, with fixed families
left separate from the two physically measured moving terms. -/
theorem coincident_grade_H_actual_arm {F B : Diagram} {N H b c d y t : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (t0 : 0 < t) (tfit : H + t < b)
    (y0 : 0 < y) (fit : y + c + t < N)
    (offY : ¬b ∣ y) (offYT : ¬b ∣ y + t) :
    let D := h.turn.board (H + c) S.reach
    D.armsZ ((y : ℤ) + H) ((c : ℤ) - H) (c + t) (y + t) (y + c) H =
      (Fu H (y + t) - Fu H t) * entryAt h.left h.span_left c y +
        (Fu H y + Fu H t) * entryAt h.left h.span_left c (y + t) +
        coincidentFixed (y := y) (t := t) S := by
  have arms := coincident_grade_H_arm_reads S H0 t0 tfit y0 fit offY offYT
  have entries := coincident_grade_H_moving_entries S fit
  dsimp only at arms entries ⊢
  unfold Board.armsZ coincidentFixed
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  rw [arms.1, arms.2.1, arms.2.2, entries.1]
  simp only [Nat.cast_add] at entries ⊢
  rw [entries.2]
  ring

/-- At the coincident grade the two fixed-family terms actually agree between
same-residue fitted placements, so their difference is paid without a cut assumption. -/
theorem coincident_fixed_same_residue {F B : Diagram} {N H b c d y y' t : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (t0 : 0 < t) (tfit : H + t < b)
    (y0 : 0 < y) (y'0 : 0 < y') (fit : y + c + t < N) (fit' : y' + c + t < N)
    (same : (y : ZMod b) = y') (offY : ¬b ∣ y) (offY' : ¬b ∣ y')
    (offYT : ¬b ∣ y + t) (offY'T : ¬b ∣ y' + t) :
    coincidentFixed (y := y) (t := t) S = coincidentFixed (y := y') (t := t) S := by
  have A := coincident_grade_H_arm_reads S H0 t0 tfit y0 fit offY offYT
  have B := coincident_grade_H_arm_reads S H0 t0 tfit y'0 fit' offY' offY'T
  dsimp only at A B
  unfold coincidentFixed
  dsimp only
  rw [A.1, A.2.2, B.1, B.2.2]
  simp only [Nat.cast_add, same]

/-- The difference of the two genuine ordered equations. The differentiated
entries agree because they are measured at the same grade `H+t<b`. -/
theorem coincident_actual_ordered_difference {F B : Diagram} {N H b c d y y' t : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (t0 : 0 < t) (tfit : H + t < b)
    (y0 : 0 < y) (y'0 : 0 < y') (fit : y + c + t < N) (fit' : y' + c + t < N)
    (same : (y : ZMod b) = y') :
    let D := h.turn.board (H + c) S.reach
    let U := N + (H + c) + 1
    (∑ u ∈ range U,
      (D.armsZ ((y : ℤ) + H) ((c : ℤ) - H) (c + t) (y + t) (y + c) u -
       D.armsZ ((y' : ℤ) + H) ((c : ℤ) - H) (c + t) (y' + t) (y' + c) u)) +
      (quadPart D.X (y + t) (N - (y + c)) (N - (c + t)) -
       quadPart D.X (y' + t) (N - (y' + c)) (N - (c + t))) = 0 := by
  let D := h.turn.board (H + c) S.reach
  let U := N + (H + c) + 1
  have e1 := S.lists (H + t) tfit (y + t) (by omega) (by omega) (by omega)
    (fun eq => by omega) (by omega)
  have e2 := S.lists (H + t) tfit (y' + t) (by omega) (by omega) (by omega)
    (fun eq => by omega) (by omega)
  have classes : ((y + t : ℕ) : ZMod b) = y' + t := by
    simp only [Nat.cast_add, same]
  rw [show N + (H + t) - (H + c) - (y + t) = N - (y + c) by omega] at e1
  rw [show N + (H + t) - (H + c) - (y' + t) = N - (y' + c) by omega] at e2
  simp only [Nat.cast_add] at e1 e2 classes
  rw [← classes] at e2
  have Xeq : ent h.turn.xM (y + t) (N - (y + c)) =
      ent h.turn.xM (y' + t) (N - (y' + c)) := e1.trans e2.symm
  have derivEq : D.deriv (y + t) (N - (y + c)) (N - (c + t)) =
      D.deriv (y' + t) (N - (y' + c)) (N - (c + t)) := by
    change (∑ n ∈ Ico 1 N, ent (hankelInv N (wS h.turn.left)) n (N - (c + t)) *
        dh n.toPNat' (ent h.turn.xM (y + t) (N - (y + c)))) =
      ∑ n ∈ Ico 1 N, ent (hankelInv N (wS h.turn.left)) n (N - (c + t)) *
        dh n.toPNat' (ent h.turn.xM (y' + t) (N - (y' + c)))
    rw [Xeq]
  have first := D.ordered_armsZ (x := (y : ℤ) + H) (T := (c : ℤ) - H)
    (t := c + t) (I := y + t) (J := y + c) (U := U)
    (by change ((y + t : ℕ) : ℤ) = (y : ℤ) + H + ((c + t : ℕ) : ℤ) -
        ((H + c : ℕ) : ℤ); push_cast; ring) (by push_cast; ring)
    (by change y + t ≤ N; omega) (by change y + c ≤ N; omega)
    (by have := S.width; omega) (by change c + t ≤ N; omega)
    (by change H + c + N < N + (H + c) + 1; omega)
  have second := D.ordered_armsZ (x := (y' : ℤ) + H) (T := (c : ℤ) - H)
    (t := c + t) (I := y' + t) (J := y' + c) (U := U)
    (by change ((y' + t : ℕ) : ℤ) = (y' : ℤ) + H + ((c + t : ℕ) : ℤ) -
        ((H + c : ℕ) : ℤ); push_cast; ring) (by push_cast; ring)
    (by change y' + t ≤ N; omega) (by change y' + c ≤ N; omega)
    (by have := S.width; omega) (by change c + t ≤ N; omega)
    (by change H + c + N < N + (H + c) + 1; omega)
  dsimp only
  change (∑ u ∈ range U, (D.armsZ ((y : ℤ) + H) ((c : ℤ) - H) (c + t) (y + t) (y + c) u -
       D.armsZ ((y' : ℤ) + H) ((c : ℤ) - H) (c + t) (y' + t) (y' + c) u)) +
      (quadPart D.X (y + t) (N - (y + c)) (N - (c + t)) -
       quadPart D.X (y' + t) (N - (y' + c)) (N - (c + t))) = 0
  rw [sum_sub_distrib]
  have l : D.l = N := rfl
  rw [l] at first second
  linear_combination -first + second + derivEq

/-- The actual difference of ordered arms for the two adjacent physical slabs. -/
noncomputable def coincidentArmDifference {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a : ZMod b) (t u : ℕ) : HField :=
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  D.armsZ ((y : ℤ) + H) ((c : ℤ) - H) (c + t) (y + t) (y + c) u -
    D.armsZ ((y' : ℤ) + H) ((c : ℤ) - H) (c + t) (y' + t) (y' + c) u

/-- The exact unremoved quadratic difference in the two real ordered tests. -/
noncomputable def coincidentQuadraticDifference {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a : ZMod b) (t : ℕ) : HField :=
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  quadPart D.X (y + t) (N - (y + c)) (N - (c + t)) -
    quadPart D.X (y' + t) (N - (y' + c)) (N - (c + t))

/-- Two fitted ordered tests have the same quadratic part when their two
moving arms agree at every participating grade. The fixed K arm is literally
the same physical arm in both tests, with no additional fit assumption. -/
theorem coincident_quadratic_equal_moving_arms {F B : Diagram} {N H b c d i j t : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (fit : i + c + t < N) (fit' : j + c + t < N)
    (moving : ∀ u ≤ 2 * H,
      (h.turn.board (H + c) S.reach).arm u (i + t) =
        (h.turn.board (H + c) S.reach).arm u (j + t))
    (reflected : ∀ u ≤ 2 * H,
      (h.turn.board (H + c) S.reach).arm u (N - (i + c)) =
        (h.turn.board (H + c) S.reach).arm u (N - (j + c))) :
    let D := h.turn.board (H + c) S.reach
    quadPart D.X (i + t) (N - (i + c)) (N - (c + t)) -
      quadPart D.X (j + t) (N - (j + c)) (N - (c + t)) = 0 := by
  let D := h.turn.board (H + c) S.reach
  have first := D.quadPart_eq_arms
    (a := i + t) (b := N - (i + c)) (k := N - (c + t)) (m := 2 * H)
    (by change (i + t) + (N - (i + c)) + (N - (c + t)) +
        2 * (H + c) = 2 * N + 2 * H; omega)
  have second := D.quadPart_eq_arms
    (a := j + t) (b := N - (j + c)) (k := N - (c + t)) (m := 2 * H)
    (by change (j + t) + (N - (j + c)) + (N - (c + t)) +
        2 * (H + c) = 2 * N + 2 * H; omega)
  change quadPart D.X (i + t) (N - (i + c)) (N - (c + t)) -
    quadPart D.X (j + t) (N - (j + c)) (N - (c + t)) = 0
  rw [first, second, neg_sub_neg, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro u hu
  have bound : u ≤ 2 * H := by have := Finset.mem_range.mp hu; omega
  rw [moving u bound, reflected u bound, reflected (2 * H - u) (Nat.sub_le _ _)]

/-- The exact two fixed-family difference at the current grade. -/
noncomputable def coincidentFixedDifference {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a : ZMod b) (t : ℕ) : HField :=
  coincidentFixed (y := b + a.val) (t := t) S -
    coincidentFixed (y := 2 * b + a.val) (t := t) S

/-- Exact no-wrap physical balance: lower grades, higher grades, fixed terms and
the quadratic are retained individually, not declared cancelled. -/
theorem coincident_physical_no_wrap_balance {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (_bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a : ZMod b) (a0 : a ≠ 0)
    {t : ℕ} (t0 : 0 < t) (tfit : H + t < b) (nowrap : a.val + t < b) :
    physicalCoincidentArrival h b c a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * physicalCoincidentArrival h b c (a + t) +
      (∑ u ∈ range H, coincidentArmDifference S a t u) +
      (∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t u) +
      coincidentFixedDifference S a t + coincidentQuadraticDifference S a t = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have av0 : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr a0)
  let y := b + a.val
  let y' := 2 * b + a.val
  have y0 : 0 < y := by dsimp [y]; omega
  have y'0 : 0 < y' := by dsimp [y']; omega
  have fit : y + c + t < N := by dsimp [y]; omega
  have fit' : y' + c + t < N := by dsimp [y']; omega
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have same : (y : ZMod b) = y' := cy.trans cy'.symm
  have offY : ¬b ∣ y := fun e => a0 (cy.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have offY' : ¬b ∣ y' := fun e => a0 (cy'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have nonzeroAT : (a + (t : ZMod b)) ≠ 0 := by
    intro eq
    have v := congrArg ZMod.val eq
    have sumval : (a + (t : ZMod b)).val = a.val + t := by
      have e : a + (t : ZMod b) = ((a.val + t : ℕ) : ZMod b) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast_of_lt nowrap]
    rw [sumval, ZMod.val_zero] at v
    omega
  have offYT : ¬b ∣ y + t := by
    intro e
    apply nonzeroAT
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy] using z
  have offY'T : ¬b ∣ y' + t := by
    intro e
    apply nonzeroAT
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy'] using z
  have first := coincident_grade_H_actual_arm S H0 t0 tfit y0 fit offY offYT
  have second := coincident_grade_H_actual_arm S H0 t0 tfit y'0 fit' offY' offY'T
  have main := coincident_actual_ordered_difference S t0 tfit y0 y'0 fit fit' same
  dsimp only at first second main
  simp only [cy, cy'] at first second
  have arrival : physicalCoincidentArrival h b c a =
      entryAt h.left h.span_left c y - entryAt h.left h.span_left c y' := by
    rfl
  have arrivalT : physicalCoincidentArrival h b c (a + t) =
      entryAt h.left h.span_left c (y + t) - entryAt h.left h.span_left c (y' + t) := by
    simpa only [y, y'] using coincident_arrival_no_wrap h a nowrap
  let U := N + (H + c) + 1
  have split := sum_range_add_sum_Ico (coincidentArmDifference S a t) (m := H + 1) (n := U)
    (by dsimp [U]; omega)
  rw [sum_range_succ] at split
  change (∑ u ∈ range U, coincidentArmDifference S a t u) +
    coincidentQuadraticDifference S a t = 0 at main
  rw [← split] at main
  have thisH : coincidentArmDifference S a t H =
      (Fu H (a + t) - Fu H t) * physicalCoincidentArrival h b c a +
        (Fu H a + Fu H t) * physicalCoincidentArrival h b c (a + t) +
          coincidentFixedDifference S a t := by
    dsimp only [coincidentArmDifference, coincidentFixedDifference]
    rw [first, second, arrival, arrivalT]
    ring
  rw [thisH] at main
  linear_combination main
/-- In that same physical no-wrap test, the current fixed difference vanishes
because both relevant grade-H multipliers are equal on the two fitted rows. -/
theorem coincident_physical_fixed_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (_bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a : ZMod b) (a0 : a ≠ 0)
    {t : ℕ} (t0 : 0 < t) (tfit : H + t < b) (nowrap : a.val + t < b) :
    coincidentFixedDifference S a t = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have av0 : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr a0)
  let y := b + a.val
  let y' := 2 * b + a.val
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have offY : ¬b ∣ y := fun e => a0 (cy.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have offY' : ¬b ∣ y' := fun e => a0 (cy'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have nonzeroAT : (a + (t : ZMod b)) ≠ 0 := by
    intro eq
    have v := congrArg ZMod.val eq
    have sumval : (a + (t : ZMod b)).val = a.val + t := by
      have e : a + (t : ZMod b) = ((a.val + t : ℕ) : ZMod b) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast_of_lt nowrap]
    rw [sumval, ZMod.val_zero] at v
    omega
  have offYT : ¬b ∣ y + t := by
    intro e
    apply nonzeroAT
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy] using z
  have offY'T : ¬b ∣ y' + t := by
    intro e
    apply nonzeroAT
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy'] using z
  have eq := coincident_fixed_same_residue S H0 t0 tfit (y := y) (y' := y')
    (by dsimp [y]; omega) (by dsimp [y']; omega)
    (by dsimp [y]; omega) (by dsimp [y']; omega)
    (cy.trans cy'.symm) offY offY' offYT offY'T
  change coincidentFixed (y := y) (t := t) S - coincidentFixed (y := y') (t := t) S = 0
  rw [eq, sub_self]

/-- A nonzero no-wrap shift satisfies the exact desired cyclic equation once the
three still-unpaid physical remainders vanish. The fixed families are already paid. -/
theorem coincident_measured_one_shift {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a : ZMod b) (a0 : a ≠ 0)
    {t : ℕ} (t0 : 0 < t) (tfit : H + t < b) (nowrap : a.val + t < b)
    (low : ∑ u ∈ range H, coincidentArmDifference S a t u = 0)
    (high : ∑ u ∈ Ico (H + 1) (N + (H + c) + 1),
      coincidentArmDifference S a t u = 0)
    (quadratic : coincidentQuadraticDifference S a t = 0) :
    physicalCoincidentArrival h b c a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * physicalCoincidentArrival h b c (a + t) = 0 := by
  have eq := coincident_physical_no_wrap_balance S H0 bQ room a a0 t0 tfit nowrap
  have fixed := coincident_physical_fixed_zero S H0 bQ room a a0 t0 tfit nowrap
  rw [low, high, fixed, quadratic] at eq
  simpa using eq

/-- One real nonzero direction is paid if its arriving corner is unchanged or
the actual source class is zero, in addition to the explicit ordered remainders. -/
theorem coincident_nonzero_shift_comparison {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b) (a0 : a ≠ 0)
    (changed : physicalCoincidentArrival h b c a ≠ 0)
    {t : ℕ} (t0 : 0 < t) (tfit : H + t < b) (nowrap : a.val + t < b)
    (low : ∑ u ∈ range H, coincidentArmDifference S a t u = 0)
    (high : ∑ u ∈ Ico (H + 1) (N + (H + c) + 1),
      coincidentArmDifference S a t u = 0)
    (quadratic : coincidentQuadraticDifference S a t = 0)
    (landing : physicalCoincidentArrival h b c (a + t) = 0 ∨ Fu H t = 0) :
    Fu H (a + t) = Fu H t := by
  have aZero := (physical_coincident_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a a0 changed).1
  have equation := coincident_measured_one_shift S H0 bQ room a a0 t0 tfit nowrap low high quadratic
  rcases landing with arrival | value
  · rw [arrival, mul_zero, add_zero] at equation
    exact sub_eq_zero.mp ((mul_eq_zero.mp equation).resolve_left changed)
  · rw [aZero, value, add_zero, zero_mul, add_zero] at equation
    have z : Fu H (a + t) = 0 := by
      simpa using (mul_eq_zero.mp equation).resolve_left changed
    exact z.trans value.symm

/-- The exact coincident-grade consumer with the real ordered tests as its
measured input. Only the three distinct residual families and no-wrap fits
remain premises; the omitted zero class and fixed terms are proved. -/
theorem physical_coincident_grade_from_ordered {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (K : AddSubgroup (ZMod b)) {a : ZMod b}
    (ha : a ∈ K) (a0 : a ≠ 0) (changed : physicalCoincidentArrival h b c a ≠ 0)
    (fits : ∀ t ∈ K, t ≠ 0 → a + t ≠ 0 → H + t.val < b ∧ a.val + t.val < b)
    (low : ∀ t ∈ K, t ≠ 0 → a + t ≠ 0 →
      ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0)
    (high : ∀ t ∈ K, t ≠ 0 → a + t ≠ 0 →
      ∑ u ∈ Ico (H + 1) (N + (H + c) + 1),
        coincidentArmDifference S a t.val u = 0)
    (quadratic : ∀ t ∈ K, t ≠ 0 → a + t ≠ 0 →
      coincidentQuadraticDifference S a t.val = 0) :
    ∀ t ∈ K, Fu H (a + t) = Fu H t := by
  have zeroClass := coincident_profile_zero_class S
  have changedZero := (physical_coincident_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a a0 changed).1
  apply physical_coincident_grade_consumer S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth K ha changed zeroClass changed
  intro t ht out
  by_cases tzero : t = 0
  · simp [tzero, changedZero, zeroClass]
  · have tv0 : 0 < t.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr tzero)
    have fit := fits t ht tzero out
    have eq := coincident_measured_one_shift S H0 bQ room a a0 tv0 fit.1 fit.2
      (low t ht tzero out) (high t ht tzero out) (quadratic t ht tzero out)
    simpa only [ZMod.natCast_zmod_val] using eq

end SkewExistenceAyb.Offsets
