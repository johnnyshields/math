/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentOffOrbit

/-! Actual reflected ordered rows on the low endpoint coset. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- A nonzero low endpoint coset has a short positive representative in the
same coset. Its translated target remains off the subgroup. -/
theorem coincident_low_endpoint_representative {H L b : ℕ} [NeZero b]
    (HL : H < L) (Lb : L ∣ b) (a r : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (outside : r ∉ Slab.H b L)
    (low : r.val % L ≤ H) :
    ∃ t : ZMod b, t - r ∈ Slab.H b L ∧ 0 < t.val ∧ t.val ≤ H ∧
      H + t.val < b ∧ a + t ≠ 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have L0 : 0 < L := by omega
  have rlt := ZMod.val_lt r
  have klt : r.val % L < L := Nat.mod_lt _ L0
  have kpos : 0 < r.val % L := by
    by_contra z
    have div : L ∣ r.val := Nat.dvd_of_mod_eq_zero (by omega)
    apply outside
    simpa only [ZMod.natCast_zmod_val] using (Slab.mem_H_nat (b := b) Lb r.val).2 div
  have aval : L ∣ a.val := (Slab.mem_H_nat (b := b) Lb a.val).1 (by simpa using ha)
  have apos : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr a0)
  have Lltb : L < b := by
    have := Nat.le_of_dvd apos aval
    have := ZMod.val_lt a
    omega
  have twoL : 2 * L ≤ b := reduced_pitch_two_periods L0 Lb Lltb
  let t : ZMod b := (r.val % L : ℕ)
  have tv : t.val = r.val % L := ZMod.val_natCast_of_lt (by omega)
  have same : r - t ∈ Slab.H b L := by
    have div : L ∣ r.val - r.val % L := Nat.dvd_sub_mod r.val
    have mem := (Slab.mem_H_nat (b := b) Lb (r.val - r.val % L)).2 div
    have cast : (((r.val - r.val % L : ℕ) : ZMod b)) = r - t := by
      rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val]
    rw [cast] at mem
    exact mem
  have tout : t ∉ Slab.H b L := by
    intro ht
    apply outside
    have sum := (Slab.H b L).add_mem same ht
    simpa using sum
  have target : a + t ≠ 0 := by
    intro e
    apply tout
    have mem := (Slab.H b L).sub_mem (show (0 : ZMod b) ∈ Slab.H b L from (Slab.H b L).zero_mem) ha
    have : t = 0 - a := by rw [← e]; abel
    simpa only [this] using mem
  refine ⟨t, ?_, ?_, ?_, ?_, target⟩
  · simpa only [neg_sub] using (Slab.H b L).neg_mem same
  · simpa [tv] using kpos
  · simpa [tv] using low
  · rw [tv]; omega

/-- The reflected endpoint row is the actual ordered equation, retaining all
lower, high, and quadratic terms. The three grade-H arms are genuine fitted
reads, including their reflected negative signs; no zero-class sample is used. -/
theorem coincident_low_endpoint_reflected_row {F B : Diagram} {N H Q b c d L : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (HL : H < L) (Lb : L ∣ b)
    (a r : ZMod b) (a0 : a ≠ 0) (ha : a ∈ Slab.H b L)
    (outside : r ∉ Slab.H b L) (low : r.val % L ≤ H) :
    ∃ t : ZMod b, t - r ∈ Slab.H b L ∧ 0 < t.val ∧ t.val ≤ H ∧
      H + t.val < b ∧ a + t ≠ 0 ∧
      (let y := b + a.val
       let y' := 2 * b + a.val
       y + c + t.val < N ∧ y' + c + t.val < N) ∧
      -anchoredCoincidentArrival h b c a a * (Fu H (-(a + t)) - Fu H (-t)) -
        (Fu H (-a) + Fu H (-t)) * anchoredCoincidentArrival h b c a (a + t) +
        (∑ u ∈ range H, coincidentArmDifference S a t.val u) +
        (∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u) +
        coincidentQuadraticDifference S a t.val = 0 := by
  obtain ⟨t, same, tpos, tle, fit, out⟩ :=
    coincident_low_endpoint_representative HL Lb a r a0 ha outside low
  have t0 : t ≠ 0 := by intro e; rw [e, ZMod.val_zero] at tpos; omega
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have Hb : H < b := by omega
  have refl (x : ZMod b) : Fu H (-x) = -Fu H x := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb x
  have row := anchored_coincident_ordered_balance S H0 bQ room a t a0 t0 out fit
  refine ⟨t, same, tpos, tle, fit, out, ?_, ?_⟩
  · dsimp only; omega
  · rw [refl, refl, refl] 
    linear_combination row

/-- At a fitted endpoint row all three grade-H multipliers, including both
reflected legs, are read from actual off-grid samples on each placement. -/
theorem coincident_endpoint_reflected_arms {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N) (a t : ZMod b)
    (a0 : a ≠ 0) (t0 : 0 < t.val) (fit : H + t.val < b) (out : a + t ≠ 0) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    D.arm H (y + t.val) = Fu H (a + t) ∧
    D.arm H (y' + t.val) = Fu H (a + t) ∧
    D.arm H (N - (c + t.val)) = Fu H (-t) ∧
    D.arm H (N - (y + c)) = Fu H (-a) ∧
    D.arm H (N - (y' + c)) = Fu H (-a) := by
  let y := b + a.val
  let y' := 2 * b + a.val
  have av := ZMod.val_lt a
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have cy : (y : ZMod b) = a := by simp [y]
  have cy' : (y' : ZMod b) = a := by simp [y']
  have off : ¬b ∣ y := fun e => a0 (cy.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have off' : ¬b ∣ y' := fun e => a0 (cy'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have out1 : ¬b ∣ y + t.val := by
    intro e
    apply out
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy, ZMod.natCast_zmod_val] using z
  have out2 : ¬b ∣ y' + t.val := by
    intro e
    apply out
    have z := (ZMod.natCast_eq_zero_iff _ _).2 e
    simpa only [Nat.cast_add, cy', ZMod.natCast_zmod_val] using z
  have first := coincident_grade_H_arm_reads S H0 t0 fit (y := y)
    (by dsimp [y]; omega) (by dsimp [y]; omega) off out1
  have second := coincident_grade_H_arm_reads S H0 t0 fit (y := y')
    (by dsimp [y']; omega) (by dsimp [y']; omega) off' out2
  have Hb : H < b := by omega
  have refl (x : ZMod b) : Fu H (-x) = -Fu H x := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb x
  dsimp only at first second ⊢
  simp only [cy, cy', ZMod.natCast_zmod_val] at first second
  rw [refl, refl]
  exact ⟨first.1, second.1, first.2.1, first.2.2, second.2.2⟩

/-- The endpoint reduction supplies the low-coset row whenever its actual
discrepancy lies on that side; the opposite endpoint remains a separate case. -/
theorem coincident_delay_gap_low_endpoint_row {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (a : ZMod b) (delay : delayAt Fu a = H)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) (Hc : H ≤ c) :
    ∃ L : ℕ, L ∣ b ∧ H < L ∧ a ∈ Slab.H b L ∧
      ∃ r : ZMod b, r ∉ Slab.H b L ∧ Fu H (r + a) ≠ Fu H r ∧
        ((r.val % L ≤ H ∧
          ∃ t : ZMod b, t - r ∈ Slab.H b L ∧ 0 < t.val ∧ t.val ≤ H ∧
            H + t.val < b ∧ a + t ≠ 0 ∧
            -anchoredCoincidentArrival h b c a a * (Fu H (-(a + t)) - Fu H (-t)) -
              (Fu H (-a) + Fu H (-t)) * anchoredCoincidentArrival h b c a (a + t) +
              (∑ u ∈ range H, coincidentArmDifference S a t.val u) +
              (∑ u ∈ Ico (H + 1) (N + (H + c) + 1), coincidentArmDifference S a t.val u) +
              coincidentQuadraticDifference S a t.val = 0) ∨
         L ≤ r.val % L + H) := by
  obtain ⟨L, Lb, _, HL, _, _, ha, _, r, outside, _, bad, endpoint⟩ :=
    coincident_delay_gap_endpoint_coset S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth a delay changed Hc
  have a0 : a ≠ 0 := by
    intro az
    have full : b ≤ delayAt Fu (0 : ZMod b) := (le_delayAt le_rfl).2 (by
      intro u ub z
      simp)
    rw [← az, delay] at full
    have := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  refine ⟨L, Lb, HL, ha, r, outside, bad, ?_⟩
  rcases endpoint with low | high
  · left
    obtain ⟨t, same, tpos, tle, fit, out, _, eq⟩ :=
      coincident_low_endpoint_reflected_row S H0 bQ room HL Lb a r a0 ha outside low
    exact ⟨low, t, same, tpos, tle, fit, out, eq⟩
  · exact Or.inr high

end SkewExistenceAyb.Offsets
