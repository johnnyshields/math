/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the physical quadratic-arm calibration adapts
-- NoDropCoincidentQuadratic.anchored_quadratic_fitted_arms to off-subgroup shifts.
-- TODO-COPIED: the tail-cut comparison adapts
-- NoDropCoincidentHigh.coincident_high_second_weight_zero to an off-subgroup target.
import SkewExistenceAyb.Offsets.NoDropCoincidentPeriod

/-! Actual off-subgroup ordered rows at the positive coincident grade. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- The paper's shifted profile, on the actual cyclic list. -/
noncomputable def coincidentShiftedProfile {b : ℕ} (Fu : ℕ → ZMod b → HField)
    (H u : ℕ) (r : ZMod b) : HField := Fu u (r + u - H)

/-- At every lower grade, the shifted profile vanishes at zero and at any
actual earlier-period shift. No grade-H value is used. -/
theorem shifted_lower_zero_at_period {F B : Diagram} {N H b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (uH : u < H) (a : ZMod b)
    (per : Function.Periodic (Fu u) a) :
    coincidentShiftedProfile Fu H u 0 = 0 ∧ coincidentShiftedProfile Fu H u a = 0 := by
  have blank := S.lower_blank u (by omega) ((u : ℤ) - H)
    (Or.inr (Or.inr ⟨uH, by omega, by omega⟩)) (fun eq => by omega)
  have z : Fu u ((u : ZMod b) - H) = 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using blank
  constructor
  · simpa only [coincidentShiftedProfile, zero_add] using z
  · have e := per ((u : ZMod b) - H)
    have eq : a + u - H = ((u : ZMod b) - H) + a := by ring
    simpa only [coincidentShiftedProfile, eq, e] using z

/-- Every multiplier of the lower actual test, read from the genuine fitted
profiles, with the fixed c+t leg reflected only after its positive mate fits. -/
theorem off_subgroup_lower_arm_reads {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (uH : u < H) (tH : H < t.val) (tfit : H + t.val < b) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    D.arm u (y + t.val) = Fu u (a + t) ∧
      D.arm u (y' + t.val) = Fu u (a + t) ∧
      D.arm u (N - (y + c)) = -coincidentShiftedProfile Fu H u a ∧
      D.arm u (N - (y' + c)) = -coincidentShiftedProfile Fu H u a ∧
      D.arm u (N - (c + t.val)) = -coincidentShiftedProfile Fu H u t := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have ub : u < b := by omega
  have fit : y + c + t.val < N := by dsimp [y]; omega
  have fit' : y' + c + t.val < N := by dsimp [y']; omega
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have row := coincident_fitted_physical_arm S ub (i := y + t.val) (by dsimp [y]; omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have row' := coincident_fitted_physical_arm S ub (i := y' + t.val) (by dsimp [y']; omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have rowClass : ((y + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have rowClass' : ((y' + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  rw [rowClass] at row
  rw [rowClass'] at row'
  have reflected : ∀ q, H < q → q + c < N →
      D.arm u (N - (q + c)) = -coincidentShiftedProfile Fu H u q := by
    intro q qH qfit
    have sample := S.lists u ub (q + u - H) (by omega) (by omega) (by omega)
      (fun eq => by omega) (by omega)
    have pair : N + u - (H + c) - (q + u - H) = N - (q + c) := by omega
    rw [pair] at sample
    have castEq : ((q + u - H : ℕ) : ZMod b) = (q : ZMod b) + u - H := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [castEq] at sample
    change armF (ent h.turn.xM) N (H + c) u (N - (q + c)) = _
    rw [armF, ite_eq_left (by omega),
      show N + u - (H + c) - (N - (q + c)) = q + u - H by omega,
      h.turn.ent_skew, sample]
    rfl
  have left := reflected y (by dsimp [y]; omega) (by omega)
  have right := reflected y' (by dsimp [y']; omega) (by omega)
  have fixed := reflected t.val tH (by omega)
  simp only [coincidentShiftedProfile, cy, cy', ZMod.natCast_zmod_val] at left right fixed
  exact ⟨row, row', left, right, by
    simpa only [coincidentShiftedProfile, Nat.add_comm] using fixed⟩

/-- The true lower first-arm weight difference, kept on the physical board. -/
noncomputable def offSubgroupFirstWeight {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a _t : ZMod b) (u : ℕ) : HField :=
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  D.ent ((y : ℤ) + H - u) (y + c : ℕ) -
    D.ent ((y' : ℤ) + H - u) (y' + c : ℕ)

/-- The true lower second-arm weight difference, including signed or padded ends. -/
noncomputable def offSubgroupSecondWeight {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a t : ZMod b) (u : ℕ) : HField :=
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  D.ent (y + t.val : ℕ) ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) -
    D.ent (y' + t.val : ℕ) ((y' + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u)

/-- At every actual lower grade, the ordered arm is precisely the two
phase-shifted profile differences times the real moving-weight differences.
The fixed families cancel, and no off-subgroup profile is assumed zero. -/
theorem off_subgroup_lower_arm_expression {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (uH : u < H) (tH : H < t.val) (tfit : H + t.val < b)
    (per : Function.Periodic (Fu u) a) :
    coincidentArmDifference S a t.val u =
      (coincidentShiftedProfile Fu H u (t + H - u) - coincidentShiftedProfile Fu H u t) *
          offSubgroupFirstWeight S a t u +
        coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u := by
  have R := off_subgroup_lower_arm_reads S bQ room a t uH tH tfit
  dsimp only at R
  obtain ⟨A, A', B, B', K⟩ := R
  have aZero := (shifted_lower_zero_at_period S uH a per).2
  have move : Fu u (a + t) = Fu u t := by simpa only [add_comm] using per t
  have source : coincidentShiftedProfile Fu H u (t + H - u) = Fu u t := by
    unfold coincidentShiftedProfile
    congr 1
    ring
  unfold coincidentArmDifference Board.armsZ offSubgroupFirstWeight offSubgroupSecondWeight
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  rw [A, A', B, B', K, aZero, neg_zero, move, source]
  simp only [Nat.cast_add]
  ring

/-- The actual three quadratic legs fit through `2H` for any shift with
`t.val>H`; its subgroup membership is not needed. -/
theorem off_subgroup_quadratic_fitted_arms {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (twoH : 2 * H < b)
    (a t : ZMod b) (a0 : a ≠ 0) (tH : H < t.val) (out : a + t ≠ 0) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    ∀ u, u ≤ 2 * H →
      D.arm u (y + t.val) = Fu u (a + t) ∧
      D.arm u (y' + t.val) = Fu u (a + t) ∧
      D.arm u (N - (y + c)) = Fu u (-a) ∧
      D.arm u (N - (y' + c)) = Fu u (-a) ∧
      D.arm u (N - (c + t.val)) = Fu u (-t) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have t0 : t ≠ 0 := by
    intro eq
    rw [eq, ZMod.val_zero] at tH
    omega
  have Nphase : (N : ZMod b) = c := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  let y := b + a.val
  let y' := 2 * b + a.val
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have fit : y + c + t.val < N := by dsimp [y]; omega
  have fit' : y' + c + t.val < N := by dsimp [y']; omega
  have A : ((y + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have A' : ((y' + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  have B : ((N - (y + c) : ℕ) : ZMod b) = -a := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, cy]
    ring
  have B' : ((N - (y' + c) : ℕ) : ZMod b) = -a := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, cy']
    ring
  have K : ((N - (c + t.val) : ℕ) : ZMod b) = -t := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, ZMod.natCast_zmod_val]
    ring
  dsimp only
  intro u uH
  have ub : u < b := by omega
  have offA : ¬b ∣ y + t.val := fun dv => out (A.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offA' : ¬b ∣ y' + t.val := fun dv => out (A'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offB : ¬b ∣ N - (y + c) := fun dv => (neg_ne_zero.mpr a0)
    (B.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offB' : ¬b ∣ N - (y' + c) := fun dv => (neg_ne_zero.mpr a0)
    (B'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offK : ¬b ∣ N - (c + t.val) := fun dv => (neg_ne_zero.mpr t0)
    (K.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have pA := coincident_fitted_physical_arm S ub (i := y + t.val) (by dsimp [y]; omega)
    (by omega) (by omega) (by omega) (fun _ => offA)
  have pA' := coincident_fitted_physical_arm S ub (i := y' + t.val) (by dsimp [y']; omega)
    (by omega) (by omega) (by omega) (fun _ => offA')
  have pB := coincident_fitted_physical_arm S ub (i := N - (y + c)) (by omega)
    (by omega) (by omega) (by omega) (fun _ => offB)
  have pB' := coincident_fitted_physical_arm S ub (i := N - (y' + c)) (by omega)
    (by omega) (by omega) (by omega) (fun _ => offB')
  have pK := coincident_fitted_physical_arm S ub (i := N - (c + t.val)) (by omega)
    (by omega) (by omega) (by omega) (fun _ => offK)
  rw [A] at pA
  rw [A'] at pA'
  rw [B] at pB
  rw [B'] at pB'
  rw [K] at pK
  exact ⟨pA, pA', pB, pB', pK⟩

/-- The full `2H` quadratic difference cancels on the actual off-subgroup
test under the genuine small-grade and positive-mate bounds. -/
theorem off_subgroup_quadratic_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (twoH : 2 * H < b)
    (a t : ZMod b) (a0 : a ≠ 0) (tH : H < t.val) (out : a + t ≠ 0) :
    coincidentQuadraticDifference S a t.val = 0 := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have fitted := off_subgroup_quadratic_fitted_arms S bQ room twoH a t a0 tH out
  dsimp only at fitted
  have first := D.quadPart_eq_arms
    (a := y + t.val) (b := N - (y + c)) (k := N - (c + t.val)) (m := 2 * H)
    (by change (y + t.val) + (N - (y + c)) + (N - (c + t.val)) +
        2 * (H + c) = 2 * N + 2 * H; dsimp [y]; omega)
  have second := D.quadPart_eq_arms
    (a := y' + t.val) (b := N - (y' + c)) (k := N - (c + t.val)) (m := 2 * H)
    (by change (y' + t.val) + (N - (y' + c)) + (N - (c + t.val)) +
        2 * (H + c) = 2 * N + 2 * H; dsimp [y']; omega)
  change quadPart D.X (y + t.val) (N - (y + c)) (N - (c + t.val)) -
    quadPart D.X (y' + t.val) (N - (y' + c)) (N - (c + t.val)) = 0
  rw [first, second, neg_sub_neg, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro u hu
  have uH : u ≤ 2 * H := by have := Finset.mem_range.mp hu; omega
  have vH : 2 * H - u ≤ 2 * H := Nat.sub_le _ _
  obtain ⟨Au, Au', Bu, Bu', Ku⟩ := fitted u uH
  obtain ⟨Av, Av', Bv, Bv', Kv⟩ := fitted (2 * H - u) vH
  rw [Au, Au', Bu, Bu', Bv, Bv']

/-- The second high weight is paid for an off-subgroup target whose actual
representative reaches the pre-head cut; the large-reach case is unconditional. -/
theorem off_subgroup_high_second_weight_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (out : a + t ≠ 0) (targetFit : H ≤ c + (a + t).val)
    {y u : ℕ} (yFit : y + t.val + c < N) (yClass : (y : ZMod b) = a)
    (ub : b ≤ u) :
    (h.turn.board (H + c) S.reach).ent (y + t.val : ℕ)
      ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u) = 0 := by
  let z := y + t.val
  let R := c + u - H
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have Rc : c < R := by dsimp [R]; omega
  have zN : z + c < N := by dsimp [z]; omega
  have zClass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, yClass, ZMod.natCast_zmod_val]
  have priv : (z : ZMod b) ≠ 0 ∨ (z : ZMod b) + R ≠ c :=
    Or.inl (by rw [zClass]; exact out)
  have zero : entryAt h.left h.span_left R z = 0 := by
    by_cases largeR : b ≤ R
    · exact (natural_vanishing h S headF headRF bQ dvd room short growth largeR zN priv).1
    have smallR : R < b := by omega
    let ref := Q - b + (a + t).val
    have refStart : ref ≤ Q - 1 := by dsimp [ref]; have := ZMod.val_lt (a + t); omega
    have refEnd : Q - 1 < ref + R := by dsimp [ref, R]; omega
    have refN : ref + c < N := by dsimp [ref]; have := ZMod.val_lt (a + t); omega
    have same : (z : ZMod b) = ref := by
      have Qzero : ((Q - b : ℕ) : ZMod b) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
      rw [zClass]
      dsimp [ref]
      simp only [Nat.cast_add, Qzero, zero_add, ZMod.natCast_zmod_val]
    have large := large_of_shortItems h.left h.span_left short
    have reloc := pairReloc_of_heads h.left h.span_left headF headRF bQ dvd cb room
    have cmp := (natural_compared_growth h S headF headRF bQ dvd room large growth dvd_rfl R Rc).1
    have equal := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) cmp zN refN same priv
    have refFit : ref + R ≤ N := by
      have rv := ZMod.val_lt (a + t)
      dsimp [ref]
      omega
    have refZero : entryAt h.left h.span_left R ref = 0 := by
      rw [entryAt_eq h.left h.span_left refFit]
      have cut : IsCut F (Q - 1) := ⟨by rw [h.span_left]; omega, headF.cut_before⟩
      exact cM_eq_zero_of_cut h.left h.span_left cut refStart refEnd refFit
    exact equal.trans refZero
  have endEq : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      ((z + R : ℕ) : ℤ) := by dsimp [z, R]; omega
  simp only [Nat.cast_add] at endEq ⊢
  rw [endEq]
  exact (coincident_board_entryAt (z := z) (T := R) S).trans zero

/-- If the target lies short of the head-cut threshold, the first problematic
high grade is exactly `u=b`: its real comparison interval ends before Q. -/
theorem off_subgroup_first_short_cut_obstruction {H Q b c r : ℕ}
    (Hb : H < b) (bQ : b ≤ Q) (rc : r + c < H) :
    let R := c + b - H
    let ref := Q - b + r
    c < R ∧ R < b ∧ ref + R < Q := by
  dsimp only
  omega

/-- The high tail is genuinely zero on one board test when the off-subgroup
target reaches the true head cut. -/
theorem off_subgroup_high_tail_single_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (out : a + t ≠ 0) (targetFit : H ≤ c + (a + t).val) (tfit : H + t.val < b)
    {y u : ℕ} (yFit : y + t.val + c < N) (yClass : (y : ZMod b) = a) (ub : b ≤ u) :
    (h.turn.board (H + c) S.reach).armsZ ((y : ℤ) + H) ((c : ℤ) - H)
      (c + t.val) (y + t.val) (y + c) u = 0 := by
  have W1 := coincident_high_first_weight_zero S headF headRF bQ dvd room short growth
    HL Lb a a0 ha (y := y) (u := u) (by omega) yClass ub
  have W2 := off_subgroup_high_second_weight_zero S headF headRF bQ dvd room short growth
    a t out targetFit (y := y) (u := u) yFit yClass ub
  have fixed := coincident_high_fixed_padding S t tfit ub
  dsimp only at fixed
  unfold Board.armsZ
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  simp only [Nat.cast_add] at W1 W2 fixed ⊢
  rw [W1, W2, fixed.1, fixed.2]
  ring

/-- On this genuine off-subgroup fitted range the complete high-arm sum is
paid when the target crosses the true head cut. -/
theorem off_subgroup_high_sum_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0)
    (targetFit : H ≤ c + (a + t).val) (tfit : H + t.val < b) :
    ∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  let y := b + a.val
  let y' := 2 * b + a.val
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have fit : y + t.val + c < N := by dsimp [y]; omega
  have fit' : y' + t.val + c < N := by dsimp [y']; omega
  apply Finset.sum_eq_zero
  intro u hu
  have bounds := Finset.mem_Ico.mp hu
  by_cases low : u < b
  · exact coincident_mid_high_arm_zero S headF headRF bQ dvd room short growth a t a0 out
      (by omega) low
  · have ub : b ≤ u := by omega
    have first := off_subgroup_high_tail_single_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha out targetFit tfit fit cy ub
    have second := off_subgroup_high_tail_single_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha out targetFit tfit fit' cy' ub
    change (h.turn.board (H + c) S.reach).armsZ ((y : ℤ) + H) ((c : ℤ) - H)
      (c + t.val) (y + t.val) (y + c) u -
        (h.turn.board (H + c) S.reach).armsZ ((y' : ℤ) + H) ((c : ℤ) - H)
          (c + t.val) (y' + t.val) (y' + c) u = 0
    rw [first, second, sub_self]

/-- The positive lower first-arm reach has two private endpoints: its start is
`a+(H-u)` off the earlier subgroup, and its closing is `a+c`. -/
theorem off_subgroup_lower_first_weight_zero {F B : Diagram} {N H Q b c d L u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (uH : u < H) (reachPositive : H < c + u) :
    offSubgroupFirstWeight S a t u = 0 := by
  let y := b + a.val
  let y' := 2 * b + a.val
  let z := y + H - u
  let z' := y' + H - u
  let R := c + u - H
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have R0 : 0 < R := by dsimp [R]; omega
  have Rc : R < c := by dsimp [R]; omega
  have endEq : z + R = y + c := by dsimp [z, R]; omega
  have endEq' : z' + R = y' + c := by dsimp [z', R]; omega
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have zClass : (z : ZMod b) = a + (H - u : ℕ) := by
    dsimp [z]
    rw [show y + H - u = y + (H - u) by omega, Nat.cast_add, cy]
  have z'Class : (z' : ZMod b) = a + (H - u : ℕ) := by
    dsimp [z']
    rw [show y' + H - u = y' + (H - u) by omega, Nat.cast_add, cy']
  have same : (z : ZMod b) = z' := zClass.trans z'Class.symm
  have off : (z : ZMod b) ≠ 0 := by
    intro eq
    have hmem : ((H - u : ℕ) : ZMod b) ∈ Slab.H b L := by
      have e : ((H - u : ℕ) : ZMod b) = -a := by
        rw [zClass] at eq
        linear_combination eq
      rw [e]
      exact (Slab.H b L).neg_mem ha
    have div : L ∣ H - u := (Slab.mem_H_nat (b := b) Lb (H - u)).1 hmem
    have lower := Nat.le_of_dvd (by omega : 0 < H - u) div
    omega
  have close : (z : ZMod b) + R ≠ c := by
    intro eq
    apply a0
    rw [← Nat.cast_add, endEq, Nat.cast_add, cy] at eq
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have wi : InWindow N b R z := by dsimp [InWindow, z, y, R]; omega
  have wj : InWindow N b R z' := by dsimp [InWindow, z', y', R]; omega
  have equal : entryAt h.left h.span_left R z = entryAt h.left h.span_left R z' := by
    by_contra ne
    have conflict := natural_private_slab_corner h S headF headRF bQ dvd room short growth
      R0 wi wj same off close ne
    omega
  have zInt : ((y : ℤ) + H - u) = (z : ℤ) := by dsimp [z]; omega
  have z'Int : ((y' : ℤ) + H - u) = (z' : ℤ) := by dsimp [z']; omega
  unfold offSubgroupFirstWeight
  dsimp only
  change (h.turn.board (H + c) S.reach).ent ((y : ℤ) + H - u) (y + c : ℕ) -
    (h.turn.board (H + c) S.reach).ent ((y' : ℤ) + H - u) (y' + c : ℕ) = 0
  rw [zInt, z'Int, ← endEq, ← endEq', coincident_board_entryAt S, coincident_board_entryAt S,
    equal, sub_self]

/-- A positive lower second-arm reach strictly below c has equal real weights
at both placements unless its actual closing lands on the omitted grid. -/
theorem off_subgroup_lower_second_weight_zero {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (out : a + t ≠ 0)
    (uH : u < H) (reachPositive : H < c + u)
    (closingOff : a + t + u - H ≠ 0) :
    offSubgroupSecondWeight S a t u = 0 := by
  let y := b + a.val
  let y' := 2 * b + a.val
  let z := y + t.val
  let z' := y' + t.val
  let R := c + u - H
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have R0 : 0 < R := by dsimp [R]; omega
  have Rc : R < c := by dsimp [R]; omega
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have zClass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have z'Class : (z' : ZMod b) = a + t := by
    dsimp [z']
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  have same : (z : ZMod b) = z' := zClass.trans z'Class.symm
  have off : (z : ZMod b) ≠ 0 := by rw [zClass]; exact out
  have close : (z : ZMod b) + R ≠ c := by
    intro eq
    apply closingOff
    rw [zClass] at eq
    change a + t + ((c + u - H : ℕ) : ZMod b) = c at eq
    rw [Nat.cast_sub (by omega), Nat.cast_add] at eq
    linear_combination eq
  have wi : InWindow N b R z := by dsimp [InWindow, z, y, R]; omega
  have wj : InWindow N b R z' := by dsimp [InWindow, z', y', R]; omega
  have equal : entryAt h.left h.span_left R z = entryAt h.left h.span_left R z' := by
    by_contra ne
    have conflict := natural_private_slab_corner h S headF headRF bQ dvd room short growth
      R0 wi wj same off close ne
    omega
  have endEq : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      ((z + R : ℕ) : ℤ) := by dsimp [z, R]; omega
  have endEq' : ((y' + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u =
      ((z' + R : ℕ) : ℤ) := by dsimp [z', R]; omega
  unfold offSubgroupSecondWeight
  dsimp only
  change (h.turn.board (H + c) S.reach).ent (z : ℕ)
      ((y + c : ℕ) + (c + t.val : ℕ) - (H + c : ℕ) + u : ℤ) -
    (h.turn.board (H + c) S.reach).ent (z' : ℕ)
      ((y' + c : ℕ) + (c + t.val : ℕ) - (H + c : ℕ) + u : ℤ) = 0
  rw [endEq, endEq', coincident_board_entryAt S, coincident_board_entryAt S, equal, sub_self]

/-- Every positive-reach lower grade is paid: at an omitted closing-grid
landing the actual multiplier is zero, rather than assigning the missing entry. -/
theorem off_subgroup_positive_reach_lower_arm_zero {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0) (uH : u < H)
    (reachPositive : H < c + u) (tH : H < t.val) (tfit : H + t.val < b)
    (per : Function.Periodic (Fu u) a) :
    coincidentArmDifference S a t.val u = 0 := by
  have eq := off_subgroup_lower_arm_expression S bQ room a t uH tH tfit per
  have first := off_subgroup_lower_first_weight_zero S headF headRF bQ dvd room short growth
    HL Lb a t a0 ha uH reachPositive
  rw [first, mul_zero, zero_add] at eq
  by_cases close : a + t + u - H = 0
  · have zero := coincident_lower_zero_class S uH
    have negPeriod := per.neg 0
    have negZero : Fu u (-a) = 0 := by simpa only [zero_add, zero] using negPeriod
    have arg : t + u - H = -a := by linear_combination close
    have mult : coincidentShiftedProfile Fu H u t = 0 := by
      unfold coincidentShiftedProfile
      rw [arg, negZero]
    rw [mult, zero_mul] at eq
    exact eq
  · have second := off_subgroup_lower_second_weight_zero S headF headRF bQ dvd room short growth
      a t out uH reachPositive close
    rw [second, mul_zero] at eq
    exact eq

/-- At the zero-reach boundary, the first physical diagonal pair is private
on both phases and is compared by the existing diagonal theorem. -/
theorem off_subgroup_zero_reach_first_weight_zero {F B : Diagram} {N H Q b c d L u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (_uH : u < H) (axis : H = c + u) :
    offSubgroupFirstWeight S a t u = 0 := by
  let y := b + a.val
  let y' := 2 * b + a.val
  let z := y + c
  let z' := y' + c
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have zClass : (z : ZMod b) = a + c := by dsimp [z]; rw [Nat.cast_add, cy]
  have z'Class : (z' : ZMod b) = a + c := by dsimp [z']; rw [Nat.cast_add, cy']
  have same : (z : ZMod b) = z' := zClass.trans z'Class.symm
  have off : (z : ZMod b) ≠ 0 := by
    intro eq
    have mem : (c : ZMod b) ∈ Slab.H b L := by
      have cEq : (c : ZMod b) = -a := by rw [zClass] at eq; linear_combination eq
      rw [cEq]
      exact (Slab.H b L).neg_mem ha
    have div : L ∣ c := (Slab.mem_H_nat (b := b) Lb c).1 mem
    have lower := Nat.le_of_dvd S.width div
    omega
  have close : (z : ZMod b) ≠ c := by
    intro eq
    apply a0
    rw [zClass] at eq
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have equal := natural_diagonal_private_phases h S headF headRF bQ dvd room short growth
    (y := z) (y' := z') (by dsimp [z, y]; omega) (by dsimp [z', y']; omega) same off close
  have zInt : ((y : ℤ) + H - u) = (z : ℤ) := by dsimp [z]; omega
  have z'Int : ((y' : ℤ) + H - u) = (z' : ℤ) := by dsimp [z']; omega
  unfold offSubgroupFirstWeight
  dsimp only
  change (h.turn.board (H + c) S.reach).ent ((y : ℤ) + H - u) (y + c : ℕ) -
    (h.turn.board (H + c) S.reach).ent ((y' : ℤ) + H - u) (y' + c : ℕ) = 0
  rw [zInt, z'Int]
  change (h.turn.board (H + c) S.reach).ent z (z + 0 : ℕ) -
    (h.turn.board (H + c) S.reach).ent z' (z' + 0 : ℕ) = 0
  rw [coincident_board_entryAt S, coincident_board_entryAt S, equal, sub_self]

/-- The zero-reach second diagonal is compared unless its actual phase is c;
the excluded phase is handled by the multiplier in the next lemma. -/
theorem off_subgroup_zero_reach_second_weight_zero {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (out : a + t ≠ 0) (axis : H = c + u)
    (closingOff : a + t + u - H ≠ 0) :
    offSubgroupSecondWeight S a t u = 0 := by
  let y := b + a.val
  let y' := 2 * b + a.val
  let z := y + t.val
  let z' := y' + t.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have cy : (y : ZMod b) = a := by
    dsimp [y]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have cy' : (y' : ZMod b) = a := by
    dsimp [y']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
  have zClass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have z'Class : (z' : ZMod b) = a + t := by
    dsimp [z']
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  have same : (z : ZMod b) = z' := zClass.trans z'Class.symm
  have off : (z : ZMod b) ≠ 0 := by rw [zClass]; exact out
  have close : (z : ZMod b) ≠ c := by
    intro eq
    apply closingOff
    rw [zClass] at eq
    rw [axis]
    push_cast
    linear_combination eq
  have equal := natural_diagonal_private_phases h S headF headRF bQ dvd room short growth
    (y := z) (y' := z') (by dsimp [z, y]; omega) (by dsimp [z', y']; omega) same off close
  have endEq : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u = (z : ℤ) := by
    dsimp [z]; omega
  have endEq' : ((y' + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + u = (z' : ℤ) := by
    dsimp [z']; omega
  unfold offSubgroupSecondWeight
  dsimp only
  change (h.turn.board (H + c) S.reach).ent (z : ℕ)
      ((y + c : ℕ) + (c + t.val : ℕ) - (H + c : ℕ) + u : ℤ) -
    (h.turn.board (H + c) S.reach).ent (z' : ℕ)
      ((y' + c : ℕ) + (c + t.val : ℕ) - (H + c : ℕ) + u : ℤ) = 0
  rw [endEq, endEq']
  change (h.turn.board (H + c) S.reach).ent z (z + 0 : ℕ) -
    (h.turn.board (H + c) S.reach).ent z' (z' + 0 : ℕ) = 0
  rw [coincident_board_entryAt S, coincident_board_entryAt S, equal, sub_self]

/-- At zero reach the diagonal weights are paid, or the coincident-grid
multiplier vanishes; no grid entry is read. -/
theorem off_subgroup_zero_reach_lower_arm_zero {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0) (uH : u < H)
    (axis : H = c + u) (tH : H < t.val) (tfit : H + t.val < b)
    (per : Function.Periodic (Fu u) a) :
    coincidentArmDifference S a t.val u = 0 := by
  have eq := off_subgroup_lower_arm_expression S bQ room a t uH tH tfit per
  have first := off_subgroup_zero_reach_first_weight_zero S headF headRF bQ dvd room short growth
    HL Lb a t a0 ha uH axis
  rw [first, mul_zero, zero_add] at eq
  by_cases close : a + t + u - H = 0
  · have zero := coincident_lower_zero_class S uH
    have negPeriod := per.neg 0
    have negZero : Fu u (-a) = 0 := by simpa only [zero_add, zero] using negPeriod
    have arg : t + u - H = -a := by linear_combination close
    have mult : coincidentShiftedProfile Fu H u t = 0 := by
      unfold coincidentShiftedProfile
      rw [arg, negZero]
    rw [mult, zero_mul] at eq
    exact eq
  · have second := off_subgroup_zero_reach_second_weight_zero S headF headRF bQ dvd room
      short growth a t out axis close
    rw [second, mul_zero] at eq
    exact eq

/-- If `H≤c`, every lower reach is positive or the paid diagonal boundary,
so the entire lower-arm sum vanishes on the actual off-subgroup test. -/
theorem off_subgroup_low_sum_zero_of_width {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0)
    (Hc : H ≤ c) (tH : H < t.val) (tfit : H + t.val < b)
    (delay : H ≤ delayAt Fu a) :
    ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0 := by
  have Hle : H ≤ b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have periods : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hle).1 delay
  apply Finset.sum_eq_zero
  intro u hu
  have uH := Finset.mem_range.mp hu
  rcases lt_or_eq_of_le (show H ≤ c + u by omega) with positive | axis
  · exact off_subgroup_positive_reach_lower_arm_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha out uH positive tH tfit (periods u uH)
  · exact off_subgroup_zero_reach_lower_arm_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha out uH axis tH tfit (periods u uH)

/-- The exact shifted lower-grade remainder on the two actual fitted boards. -/
noncomputable def offSubgroupLowerResidual {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a t : ZMod b) : HField :=
  ∑ u ∈ range H,
    ((coincidentShiftedProfile Fu H u (t + H - u) - coincidentShiftedProfile Fu H u t) *
        offSubgroupFirstWeight S a t u +
      coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u)

/-- The real off-subgroup row equation in the fitted, head-crossing range.
The low remainder is explicit; all high arms and the true quadratic difference
are already paid, with no off-subgroup period assumed. -/
theorem off_subgroup_actual_shifted_row {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (delay : H ≤ delayAt Fu a)
    (tOutside : t ∉ Slab.H b L) (tH : H < t.val) (tfit : H + t.val < b)
    (targetFit : H ≤ c + (a + t).val) :
    anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) +
      offSubgroupLowerResidual S a t = 0 := by
  have t0 : t ≠ 0 := fun eq => tOutside (by rw [eq]; exact (Slab.H b L).zero_mem)
  have out : a + t ≠ 0 := by
    intro eq
    have mem : t ∈ Slab.H b L := by
      have zeroMem : a + t ∈ Slab.H b L := by rw [eq]; exact (Slab.H b L).zero_mem
      have h := (Slab.H b L).sub_mem zeroMem ha
      simpa only [add_sub_cancel_left] using h
    exact tOutside mem
  have Hle : H ≤ b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have periods : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hle).1 delay
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  have twoH : 2 * H < b := by omega
  have high := off_subgroup_high_sum_zero S headF headRF bQ dvd room short growth HL Lb a t
    a0 ha out targetFit tfit
  have quad := off_subgroup_quadratic_zero S bQ room twoH a t a0 tH out
  have eq := anchored_coincident_ordered_balance S H0 bQ room a t a0 t0 out tfit
  rw [high, quad] at eq
  simp only [add_zero] at eq
  have lower : (∑ u ∈ range H, coincidentArmDifference S a t.val u) =
      offSubgroupLowerResidual S a t := by
    unfold offSubgroupLowerResidual
    refine Finset.sum_congr rfl fun u hu => ?_
    have uH := Finset.mem_range.mp hu
    exact off_subgroup_lower_arm_expression S bQ room a t uH tH tfit (periods u uH)
  rw [lower] at eq
  exact eq

/-- In the genuine `H≤c` off-subgroup range all lower reaches are nonnegative.
The actual row proves the comparison whenever the arriving physical difference
is not the original changed difference. -/
theorem off_subgroup_comparison_of_distinct_arrival {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (delay : H ≤ delayAt Fu a)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (tOutside : t ∉ Slab.H b L) (Hc : H ≤ c) (tH : H < t.val) (tfit : H + t.val < b)
    (distinct : anchoredCoincidentArrival h b c a (a + t) ≠ anchoredCoincidentArrival h b c a a) :
    Fu H (a + t) = Fu H t := by
  have out : a + t ≠ 0 := by
    intro eq
    have mem : t ∈ Slab.H b L := by
      have zeroMem : a + t ∈ Slab.H b L := by rw [eq]; exact (Slab.H b L).zero_mem
      have h := (Slab.H b L).sub_mem zeroMem ha
      simpa only [add_sub_cancel_left] using h
    exact tOutside mem
  have low := off_subgroup_low_sum_zero_of_width S headF headRF bQ dvd room shortF growth
    HL Lb a t a0 ha out Hc tH tfit delay
  have eq := off_subgroup_actual_shifted_row S H0 headF headRF bQ dvd room shortF growth
    HL Lb a t a0 ha delay tOutside tH tfit (by omega)
  have Hle : H ≤ b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have periods : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hle).1 delay
  have lowerEq : offSubgroupLowerResidual S a t =
      ∑ u ∈ range H, coincidentArmDifference S a t.val u := by
    unfold offSubgroupLowerResidual
    refine (Finset.sum_congr rfl fun u hu => ?_).symm
    have uH := Finset.mem_range.mp hu
    exact off_subgroup_lower_arm_expression S bQ room a t uH tH tfit (periods u uH)
  rw [lowerEq, low, add_zero] at eq
  have aZero := (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a a a0 changed).1
  by_cases arrive : anchoredCoincidentArrival h b c a (a + t) = 0
  · rw [arrive, mul_zero, add_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left changed)
  · have targetZero := (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
      bQ dvd room shortF shortRB growth a (a + t) out arrive).1
    rw [aZero, targetZero, zero_add, zero_sub] at eq
    have prod : (anchoredCoincidentArrival h b c a (a + t) -
        anchoredCoincidentArrival h b c a a) * Fu H t = 0 := by
      linear_combination eq
    have tZero := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr distinct)
    exact targetZero.trans tZero.symm

/-- If the target misses the cut threshold, the exact first unpaid term is the
second moving weight at grade b; its reference interval ends before Q. -/
theorem off_subgroup_first_unpaid_high_term {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q) (a t : ZMod b)
    (shortTarget : (a + t).val + c < H) :
    let R := c + b - H
    let ref := Q - b + (a + t).val
    c < R ∧ R < b ∧ ref + R < Q := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  exact off_subgroup_first_short_cut_obstruction Hb bQ shortTarget

end SkewExistenceAyb.Offsets
