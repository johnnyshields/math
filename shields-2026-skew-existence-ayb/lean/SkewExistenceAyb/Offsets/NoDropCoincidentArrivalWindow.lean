/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the exact sum split below adapts the physical ordered assembly in
-- Offsets.NoDropCoincidentMeasured to the anchored (possibly wrapped) arrival.
import SkewExistenceAyb.Offsets.NoDropCoincidentMeasured
import SkewExistenceAyb.Slab.PositionedRow

/-! An anchored physical arrival window, including wrapped cyclic phases. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewGluing SkewRestorationClock.Words Finset

/-- The actual two adjacent placements reached from the fixed changed corner `a`.
The representative belongs to the displacement from `a`, not to the target phase. -/
noncomputable def anchoredCoincidentArrival {F B : Diagram} {N : ℕ}
    (h : Coequal F B N) (b c : ℕ) (a r : ZMod b) : HField :=
  entryAt h.left h.span_left c (b + a.val + (r - a).val) -
    entryAt h.left h.span_left c (2 * b + a.val + (r - a).val)

/-- At the changed corner the anchored arrival is exactly the original measured difference. -/
theorem anchored_arrival_at_anchor {F B : Diagram} {N b c : ℕ} [NeZero b]
    (h : Coequal F B N) (a : ZMod b) :
    anchoredCoincidentArrival h b c a a = physicalCoincidentArrival h b c a := by
  simp only [anchoredCoincidentArrival, physicalCoincidentArrival, sub_self, ZMod.val_zero,
    Nat.add_zero]

/-- At every translated phase, including wrap, the exact ordered placements are
precisely those in the anchored arrival. -/
theorem anchored_arrival_at_shift {F B : Diagram} {N b c : ℕ} [NeZero b]
    (h : Coequal F B N) (a t : ZMod b) :
    anchoredCoincidentArrival h b c a (a + t) =
      entryAt h.left h.span_left c (b + a.val + t.val) -
        entryAt h.left h.span_left c (2 * b + a.val + t.val) := by
  have eq : a + t - a = t := by abel
  simp only [anchoredCoincidentArrival, eq]

/-- Every nonzero L-multiple has a representative at most b-L; hence the
paper's positive shift lies below the measured grade cutoff when H<L. -/
theorem coincident_subgroup_shift_fit {H L b : ℕ} [NeZero b]
    (HL : H < L) (Lb : L ∣ b) {t : ZMod b}
    (member : t ∈ Slab.H b L) (t0 : t ≠ 0) : H + t.val < b := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have tpos : 0 < t.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr t0)
  have tlt := ZMod.val_lt t
  have div : L ∣ t.val := (Slab.mem_H_nat (b := b) Lb t.val).1 (by
    simpa only [ZMod.natCast_zmod_val] using member)
  have rem : L ∣ b - t.val := Nat.dvd_sub Lb div
  have lower := Nat.le_of_dvd (by omega : 0 < b - t.val) rem
  omega

/-- Every nonzero target class of the anchored arrival is realized by two
genuinely fitted off-grid starts, including wrapped shifts. -/
theorem anchored_physical_corner_nonzero_phase {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b) :
    ∀ r : ZMod b, r ≠ 0 → anchoredCoincidentArrival h b c a r ≠ 0 →
      Fu H r = 0 ∧
      ent h.turn.xM (b + a.val + (r - a).val)
        (N - (b + a.val + (r - a).val + c)) = 0 := by
  intro r r0 nz
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt (r - a)
  let i := b + a.val + (r - a).val
  let j := 2 * b + a.val + (r - a).val
  have cls : (i : ZMod b) = r := by
    dsimp [i]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
    abel
  have cls' : (j : ZMod b) = r := by
    dsimp [j]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
    abel
  have same : (i : ZMod b) = j := cls.trans cls'.symm
  have off : (i : ZMod b) ≠ 0 := cls ▸ r0
  have close : (i : ZMod b) + c ≠ c := by
    intro eq
    apply off
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have wi : InWindow N b c i := by dsimp [InWindow, i]; omega
  have wj : InWindow N b c j := by dsimp [InWindow, j]; omega
  have changing : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j := by
    intro eq
    apply nz
    change entryAt h.left h.span_left c i - entryAt h.left h.span_left c j = 0
    rw [eq, sub_self]
  have result := natural_private_changing_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth S.width wi wj same off close changing
  exact ⟨by rw [← cls]; exact result.2.2.2.1, result.2.2.2.2.1⟩

/-- The exact real ordered balance at any nonzero shift, including wrap.
The current fixed families cancel; lower, high and quadratic terms remain explicit. -/
theorem anchored_coincident_ordered_balance {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b) (a0 : a ≠ 0)
    (t0 : t ≠ 0) (out : a + t ≠ 0) (tfit : H + t.val < b) :
    anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) +
      (∑ u ∈ range H, coincidentArmDifference S a t.val u) +
      (∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u) +
      coincidentQuadraticDifference S a t.val = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have tv0 : 0 < t.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr t0)
  let y := b + a.val
  let y' := 2 * b + a.val
  have y0 : 0 < y := by dsimp [y]; omega
  have y'0 : 0 < y' := by dsimp [y']; omega
  have fit : y + c + t.val < N := by dsimp [y]; omega
  have fit' : y' + c + t.val < N := by dsimp [y']; omega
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
  have offYT : ¬b ∣ y + t.val := by
    intro e
    apply out
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy, ZMod.natCast_zmod_val] using z
  have offY'T : ¬b ∣ y' + t.val := by
    intro e
    apply out
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy', ZMod.natCast_zmod_val] using z
  have first := coincident_grade_H_actual_arm S H0 tv0 tfit y0 fit offY offYT
  have second := coincident_grade_H_actual_arm S H0 tv0 tfit y'0 fit' offY' offY'T
  have main := coincident_actual_ordered_difference S tv0 tfit y0 y'0 fit fit' same
  have fixed := coincident_fixed_same_residue S H0 tv0 tfit y0 y'0 fit fit' same
    offY offY' offYT offY'T
  dsimp only at first second main
  simp only [cy, cy', ZMod.natCast_zmod_val] at first second
  have arrival : anchoredCoincidentArrival h b c a a =
      entryAt h.left h.span_left c y - entryAt h.left h.span_left c y' := by
    rw [anchored_arrival_at_anchor]
    rfl
  have arrivalT : anchoredCoincidentArrival h b c a (a + t) =
      entryAt h.left h.span_left c (y + t.val) -
        entryAt h.left h.span_left c (y' + t.val) := by
    exact anchored_arrival_at_shift h a t
  let U := N + (H + c) + 1
  have split := sum_range_add_sum_Ico (coincidentArmDifference S a t.val) (m := H + 1) (n := U)
    (by dsimp [U]; omega)
  rw [sum_range_succ] at split
  change (∑ u ∈ range U, coincidentArmDifference S a t.val u) +
    coincidentQuadraticDifference S a t.val = 0 at main
  rw [← split] at main
  have thisH : coincidentArmDifference S a t.val H =
      (Fu H (a + t) - Fu H t) * anchoredCoincidentArrival h b c a a +
        (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) := by
    dsimp only [coincidentArmDifference]
    rw [first, second, arrival, arrivalT, fixed]
    ring
  rw [thisH] at main
  linear_combination main

/-- The finite coincident-grade consumer now uses the exact anchored physical
arrival at every nonzero L-multiple, including wrap. The three physical ordered
remainders are the only cancellation premises. -/
theorem anchored_coincident_grade_from_ordered {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (a : ZMod b) (ha : a ∈ Slab.H b L) (a0 : a ≠ 0)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (low : ∀ t ∈ Slab.H b L, t ≠ 0 → a + t ≠ 0 →
      ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0)
    (high : ∀ t ∈ Slab.H b L, t ≠ 0 → a + t ≠ 0 →
      ∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u = 0)
    (quadratic : ∀ t ∈ Slab.H b L, t ≠ 0 → a + t ≠ 0 →
      coincidentQuadraticDifference S a t.val = 0) :
    ∀ t ∈ Slab.H b L, Fu H (a + t) = Fu H t := by
  have zeroClass := coincident_profile_zero_class S
  have physical := anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a
  have corner : ∀ r, anchoredCoincidentArrival h b c a r ≠ 0 → Fu H r = 0 := by
    intro r nz
    by_cases r0 : r = 0
    · simpa only [r0] using zeroClass
    · exact (physical r r0 nz).1
  have changedZero := corner a changed
  apply coincident_grade (Slab.H b L) ha (Fu H) (anchoredCoincidentArrival h b c a)
    changed zeroClass changedZero corner
  intro t ht out
  by_cases tz : t = 0
  · simp [tz, changedZero, zeroClass]
  · have tfit := coincident_subgroup_shift_fit HL Lb ht tz
    have eq := anchored_coincident_ordered_balance S H0 bQ room a t a0 tz out tfit
    rw [low t ht tz out, high t ht tz out, quadratic t ht tz out] at eq
    simpa using eq

/-- One genuine nonzero L-shift compares the two profile values once the three
physical residuals vanish and its arriving corner or source profile is zero. -/
theorem anchored_coincident_nonzero_shift {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (a t : ZMod b) (a0 : a ≠ 0) (t0 : t ≠ 0) (ht : t ∈ Slab.H b L) (out : a + t ≠ 0)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0)
    (low : ∑ u ∈ range H, coincidentArmDifference S a t.val u = 0)
    (high : ∑ u ∈ Ico (H + 1) (N + (H + c) + 1),
      coincidentArmDifference S a t.val u = 0)
    (quadratic : coincidentQuadraticDifference S a t.val = 0)
    (landing : anchoredCoincidentArrival h b c a (a + t) = 0 ∨ Fu H t = 0) :
    Fu H (a + t) = Fu H t := by
  have changedZero := (anchored_physical_corner_nonzero_phase S H0 headF headRF headB headRB
    bQ dvd room shortF shortRB growth a a a0 changed).1
  have fit := coincident_subgroup_shift_fit HL Lb ht t0
  have eq := anchored_coincident_ordered_balance S H0 bQ room a t a0 t0 out fit
  rw [low, high, quadratic] at eq
  simp only [add_zero] at eq
  rcases landing with arrival | source
  · rw [arrival, mul_zero, add_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left changed)
  · rw [changedZero, source, add_zero, zero_mul, add_zero] at eq
    have z : Fu H (a + t) = 0 := by simpa using (mul_eq_zero.mp eq).resolve_left changed
    exact z.trans source.symm

end SkewExistenceAyb.Offsets
