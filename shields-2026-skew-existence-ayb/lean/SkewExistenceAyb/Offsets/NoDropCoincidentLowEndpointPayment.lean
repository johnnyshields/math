/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentOffOrbit

/-! Payment of actual ordered residuals on low endpoint cosets. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- Both moving pairs in the quadratic sum are genuine measured samples.
The fixed K arm is identical on the two boards and is not assigned a value. -/
theorem low_endpoint_quadratic_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (twoH : 2 * H < b)
    (a t : ZMod b) (a0 : a ≠ 0) (out : a + t ≠ 0) :
    coincidentQuadraticDifference S a t.val = 0 := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have Nphase : (N : ZMod b) = c := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have cy : (y : ZMod b) = a := by simp [y]
  have cy' : (y' : ZMod b) = a := by simp [y']
  have A : ((y + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have A' : ((y' + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  have B : ((N - (y + c) : ℕ) : ZMod b) = -a := by
    rw [Nat.cast_sub (by dsimp [y]; omega), Nat.cast_add, Nphase, cy]; ring
  have B' : ((N - (y' + c) : ℕ) : ZMod b) = -a := by
    rw [Nat.cast_sub (by dsimp [y']; omega), Nat.cast_add, Nphase, cy']; ring
  have fitted : ∀ u, u ≤ 2 * H →
      D.arm u (y + t.val) = Fu u (a + t) ∧
      D.arm u (y' + t.val) = Fu u (a + t) ∧
      D.arm u (N - (y + c)) = Fu u (-a) ∧
      D.arm u (N - (y' + c)) = Fu u (-a) := by
    intro u uH
    have ub : u < b := by omega
    have offA : ¬b ∣ y + t.val := fun dv => out (A.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
    have offA' : ¬b ∣ y' + t.val := fun dv => out (A'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
    have offB : ¬b ∣ N - (y + c) := fun dv => (neg_ne_zero.mpr a0)
      (B.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
    have offB' : ¬b ∣ N - (y' + c) := fun dv => (neg_ne_zero.mpr a0)
      (B'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
    have pA := coincident_fitted_physical_arm S ub (i := y + t.val) (by dsimp [y]; omega)
      (by dsimp [y]; omega) (by dsimp [y]; omega) (by dsimp [y]; omega) (fun _ => offA)
    have pA' := coincident_fitted_physical_arm S ub (i := y' + t.val) (by dsimp [y']; omega)
      (by dsimp [y']; omega) (by dsimp [y']; omega) (by dsimp [y']; omega) (fun _ => offA')
    have pB := coincident_fitted_physical_arm S ub (i := N - (y + c)) (by dsimp [y]; omega)
      (by dsimp [y]; omega) (by dsimp [y]; omega) (by dsimp [y]; omega) (fun _ => offB)
    have pB' := coincident_fitted_physical_arm S ub (i := N - (y' + c)) (by dsimp [y']; omega)
      (by dsimp [y']; omega) (by dsimp [y']; omega) (by dsimp [y']; omega) (fun _ => offB')
    rw [A] at pA
    rw [A'] at pA'
    rw [B] at pB
    rw [B'] at pB'
    exact ⟨pA, pA', pB, pB'⟩
  change quadPart D.X (y + t.val) (N - (y + c)) (N - (c + t.val)) -
    quadPart D.X (y' + t.val) (N - (y' + c)) (N - (c + t.val)) = 0
  apply coincident_quadratic_equal_moving_arms S (by dsimp [y]; omega)
    (by dsimp [y']; omega)
  · intro u bound
    obtain ⟨A, A', _, _⟩ := fitted u bound
    exact A.trans A'.symm
  · intro u bound
    obtain ⟨_, _, B, B'⟩ := fitted u bound
    exact B.trans B'.symm

/-- The lower fixed leg is a reflected actual sample when its mate is
positive; at and before the input axis it and the shifted profile both vanish. -/
theorem low_endpoint_fixed_lower_read {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (t : ZMod b) (uH : u < H)
    (tfit : H + t.val < b) :
    (h.turn.board (H + c) S.reach).arm u (N - (c + t.val)) =
      -coincidentShiftedProfile Fu H u t := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have tv := ZMod.val_lt t
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have ub : u < b := by omega
  by_cases pos : H < t.val + u
  · have sample := S.lists u ub (t.val + u - H) (by omega) (by omega) (by omega)
      (fun eq => by omega) (by omega)
    have pair : N + u - (H + c) - (t.val + u - H) = N - (t.val + c) := by omega
    rw [pair] at sample
    have castEq : ((t.val + u - H : ℕ) : ZMod b) = t + u - H := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val]
    rw [castEq] at sample
    change armF (ent h.turn.xM) N (H + c) u (N - (c + t.val)) = _
    rw [armF, ite_eq_left (by omega),
      show N + u - (H + c) - (N - (c + t.val)) = t.val + u - H by omega,
      h.turn.ent_skew, show c + t.val = t.val + c by omega, sample]
    rfl
  · have blank := S.lower_blank u (by omega) ((t.val : ℤ) + u - H)
      (Or.inr (Or.inr ⟨uH, by omega, by omega⟩)) (fun eq => by omega)
    have profile : coincidentShiftedProfile Fu H u t = 0 := by
      unfold coincidentShiftedProfile
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val] using blank
    rw [profile, neg_zero]
    change armF (ent h.turn.xM) N (H + c) u (N - (c + t.val)) = 0
    by_cases strict : t.val + u < H
    · rw [armF, ite_eq_right (by omega)]
    · rw [armF, ite_eq_left (by omega),
        show N + u - (H + c) - (N - (c + t.val)) = 0 by omega,
        h.turn.ent_skew, neg_eq_zero]
      unfold ent
      split_ifs
      · exact h.turn.xM_zero_row _
      · rfl

/-- The exact lower arm expression remains valid even when the reflected fixed
leg reaches the zero axis or padding. -/
theorem low_endpoint_lower_arm_expression {F B : Diagram} {N H Q b c d u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (uH : u < H) (tfit : H + t.val < b)
    (per : Function.Periodic (Fu u) a) :
    coincidentArmDifference S a t.val u =
      (coincidentShiftedProfile Fu H u (t + H - u) - coincidentShiftedProfile Fu H u t) *
          offSubgroupFirstWeight S a t u +
        coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have ub : u < b := by omega
  have cy : (y : ZMod b) = a := by simp [y]
  have cy' : (y' : ZMod b) = a := by simp [y']
  have A := coincident_fitted_physical_arm S ub (i := y + t.val) (by dsimp [y]; omega)
    (by dsimp [y]; omega) (by dsimp [y]; omega) (by dsimp [y]; omega) (fun eq => by omega)
  have A' := coincident_fitted_physical_arm S ub (i := y' + t.val) (by dsimp [y']; omega)
    (by dsimp [y']; omega) (by dsimp [y']; omega) (by dsimp [y']; omega) (fun eq => by omega)
  have rowClass : ((y + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have rowClass' : ((y' + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  rw [rowClass] at A
  rw [rowClass'] at A'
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
  have B := reflected y (by dsimp [y]; omega) (by dsimp [y]; omega)
  have B' := reflected y' (by dsimp [y']; omega) (by dsimp [y']; omega)
  have K := low_endpoint_fixed_lower_read S bQ room t uH tfit
  simp only [cy, cy'] at B B'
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

/-- Every lower grade is paid at the actual fitted row, including the
diagonal-reach case and the omitted closing-grid case. -/
theorem low_endpoint_lower_sum_zero {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0)
    (Hc : H ≤ c) (tfit : H + t.val < b) (delay : H ≤ delayAt Fu a) :
    ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0 := by
  have Hle : H ≤ b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have periods : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hle).1 delay
  apply Finset.sum_eq_zero
  intro u hu
  have uH := Finset.mem_range.mp hu
  have per := periods u uH
  have eq := low_endpoint_lower_arm_expression S bQ room a t uH tfit per
  rcases lt_or_eq_of_le (show H ≤ c + u by omega) with positive | axis
  · have first := off_subgroup_lower_first_weight_zero S headF headRF bQ dvd room short growth
      HL Lb a t a0 ha uH positive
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
        a t out uH positive close
      rw [second, mul_zero] at eq
      exact eq
  · have first := off_subgroup_zero_reach_first_weight_zero S headF headRF bQ dvd room short growth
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

/-- Every representative in a low endpoint coset has the genuine
`H+t.val<b` fit, not merely its shortest representative. -/
theorem low_endpoint_coset_fits {H L b : ℕ} [NeZero b]
    (Lb : L ∣ b) (wide : 2 * H < L) (r t : ZMod b)
    (low : r.val % L ≤ H) (same : t - r ∈ Slab.H b L) :
    H + t.val < b := by
  have L0 : 0 < L := by omega
  have tv := ZMod.val_lt t
  have remeq := coincident_coset_remainder Lb same
  have rem : t.val % L ≤ H := by rw [remeq]; exact low
  have div : L ∣ b - (t.val - t.val % L) :=
    Nat.dvd_sub Lb (Nat.dvd_sub_mod t.val)
  have bound := Nat.le_of_dvd (by have := Nat.mod_le t.val L; omega :
    0 < b - (t.val - t.val % L)) div
  have := Nat.mod_le t.val L
  omega

/-- The complete actual row on any fitted off-subgroup shift: no residual is
assumed, and no exceptional grid value is assigned. -/
theorem low_endpoint_paid_row {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (t0 : t ≠ 0) (out : a + t ≠ 0)
    (Hc : H ≤ c) (tfit : H + t.val < b) (delay : H ≤ delayAt Fu a) :
    anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) = 0 := by
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  have twoH : 2 * H < b := by omega
  have low := low_endpoint_lower_sum_zero S headF headRF bQ dvd room short growth
    HL Lb a t a0 ha out Hc tfit delay
  have high := off_subgroup_high_sum_zero S headF headRF bQ dvd room short growth
    HL Lb a t a0 ha out (by omega) tfit
  have quad := low_endpoint_quadratic_zero S bQ room twoH a t a0 out
  have eq := anchored_coincident_ordered_balance S H0 bQ room a t a0 t0 out tfit
  rw [low, high, quad] at eq
  simpa only [add_zero] using eq

/-- The complete low endpoint coset is invariant under the actual changed
shift. The finite-set argument pays the original discrepancy, not just its
small representative. -/
theorem low_endpoint_coset_comparison {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (Lb : L ∣ b) (dL : d ∣ L)
    (a r : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (delay : H ≤ delayAt Fu a) (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (outside : r ∉ Slab.H b L) (low : r.val % L ≤ H) (Hc : H ≤ c) :
    ∀ t : ZMod b, t - r ∈ Slab.H b L → Fu H (a + t) = Fu H t := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos Lb b0
  have d_le := Nat.le_of_dvd L0 dL
  have step := S.step
  have HL : H < L := by omega
  have wide : 2 * H < L := by omega
  let C : Set (ZMod b) := {t | t - r ∈ Slab.H b L}
  have stable : ∀ t ∈ C, a + t ∈ C := by
    intro t ht
    change t - r ∈ Slab.H b L at ht
    change a + t - r ∈ Slab.H b L
    have sum := (Slab.H b L).add_mem ha ht
    convert sum using 1
    abel
  have outC : ∀ t ∈ C, t ∉ Slab.H b L := by
    intro t ht member
    change t - r ∈ Slab.H b L at ht
    apply outside
    have e := (Slab.H b L).sub_mem member ht
    simpa only [sub_sub_cancel] using e
  have nonzero : ∀ t ∈ C, t ≠ 0 := by
    intro t ht e
    apply outC t ht
    rw [e]
    exact (Slab.H b L).zero_mem
  have changing := (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a a a0 changed).1
  have corner : ∀ t ∈ C, anchoredCoincidentArrival h b c a t ≠ 0 → Fu H t = 0 := by
    intro t ht nz
    exact (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
      bQ dvd room shortF shortRB growth a t (nonzero t ht) nz).1
  have eqn : ∀ t ∈ C,
      anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
        (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) = 0 := by
    intro t ht
    have fit := low_endpoint_coset_fits Lb wide r t low ht
    exact low_endpoint_paid_row S H0 headF headRF bQ dvd room shortF growth HL Lb a t
      a0 ha (nonzero t ht) (nonzero (a + t) (stable t ht)) Hc fit delay
  have result := coincident_finite_invariant_set C stable (Fu H)
    (anchoredCoincidentArrival h b c a) changed changing corner eqn
  intro t ht
  exact result t ht

/-- In particular the original low endpoint discrepancy cannot occur. -/
theorem low_endpoint_phase_comparison {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (Lb : L ∣ b) (dL : d ∣ L)
    (a r : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (delay : H ≤ delayAt Fu a) (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (outside : r ∉ Slab.H b L) (low : r.val % L ≤ H) (Hc : H ≤ c) :
    Fu H (a + r) = Fu H r := by
  apply low_endpoint_coset_comparison S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth Lb dL a r a0 ha delay changed outside low Hc
  simpa only [sub_self] using (Slab.H b L).zero_mem

/-- A delay-H discrepancy can only lie at the high endpoint: the low
endpoint has been paid on its entire actual coset. -/
theorem coincident_delay_gap_high_endpoint_coset {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b) (delay : delayAt Fu a = H)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) (Hc : H ≤ c) :
    ∃ L : ℕ, L ∣ b ∧ d ∣ L ∧ H < L ∧
      (∀ u < H, Function.Periodic (Fu u) (L : ZMod b)) ∧
      EarlierPeriodSubgroup (H := H) Fu = Slab.H b L ∧
      a ∈ Slab.H b L ∧
      (∀ v ∈ Slab.H b L, Fu H (a + v) = Fu H v) ∧
      ∃ r : ZMod b, r ∉ Slab.H b L ∧ r + a ∉ Slab.H b L ∧
        Fu H (r + a) ≠ Fu H r ∧ L ≤ r.val % L + H := by
  obtain ⟨L, Lb, dL, HL, LP, exactGroup, ha, inv, r, outside, outside', bad, endpoint⟩ :=
    coincident_delay_gap_endpoint_coset S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth a delay changed Hc
  have a0 : a ≠ 0 := by
    intro az
    have full : b ≤ delayAt Fu (0 : ZMod b) := (le_delayAt le_rfl).2 (by
      intro u ub z
      simp)
    rw [← az, delay] at full
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have high : L ≤ r.val % L + H := by
    rcases endpoint with low | high
    · have eq := low_endpoint_phase_comparison S H0 headF headRF headB headRB bQ dvd room
        shortF shortRB growth Lb dL a r a0 ha (by rw [delay]) changed outside low Hc
      exact (bad (by simpa only [add_comm] using eq)).elim
    · exact high
  exact ⟨L, Lb, dL, HL, LP, exactGroup, ha, inv, r, outside, outside', bad, high⟩

end SkewExistenceAyb.Offsets
