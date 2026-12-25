/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentPhysicalMinimum

/-! Finite-orbit summation on actual fitted middle cosets. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix

/-- At a selected physical minimum H, a middle-coset off-subgroup arrival is
zero. Its actual anchored bases are used, including residue wrap. -/
theorem selected_middle_off_subgroup_arrival_zero {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (Hc : c < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    anchoredCoincidentArrival h b c a (a + t) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  let r := (a + t).val
  let z := b + a.val + t.val
  let m := z - r
  have same : (a + t) - t ∈ Slab.H b L := by simpa using ha
  have target := coincident_middle_coset_fits H0 HL Lb t (a + t) middleLo middleHi same
  have rv := ZMod.val_lt (a + t)
  have rlo : c < r := by dsimp [r]; omega
  have rfit : r + c < b := by dsimp [r]; omega
  have zclass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  have rem : z % b = r := by
    have e := congrArg ZMod.val zclass
    simpa only [ZMod.val_natCast] using e
  have mb : b ∣ m := by dsimp [m]; rw [← rem]; exact Nat.dvd_sub_mod z
  have mr : m + r = z := by dsimp [m, r, z]; omega
  have fit : m + c + (b - c - 1) + c < N := by dsimp [m, z]; omega
  have fit' : m + b + c + (b - c - 1) + c < N := by dsimp [m, z]; omega
  have mb' : b ∣ m + b := dvd_add mb (dvd_refl b)
  have ph1 : ((m + c : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 mb, zero_add]
  have ph2 : ((m + b + c : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 mb', zero_add]
  have atM := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth ph1 fit
  have atM' := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth ph2 fit'
  have bound : ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
      ((H : ℤ) : WithTop ℤ) ≤ physicalSlabCost Fu p := by
    intro p hp
    rw [← selected.2.1]
    exact selected.2.2 p hp
  by_contra changed
  have real : ent (cM h.left h.span_left) (m + r) (N - (m + r + c)) ≠
      ent (cM h.left h.span_left) (m + b + r) (N - (m + b + r + c)) := by
    intro eq
    apply changed
    rw [anchored_arrival_at_shift]
    rw [entryAt_eq h.left h.span_left (by omega),
      entryAt_eq h.left h.span_left (by omega)]
    have eq1 : b + a.val + t.val = m + r := by dsimp [z] at mr; omega
    have eq2 : 2 * b + a.val + t.val = m + b + r := by dsimp [z] at mr; omega
    rw [eq1, eq2, eq, sub_self]
  have member := physical_minimum_root_corner S groupEq bound mb mb' fit fit' atM atM'
    rlo rfit real
  have sumMem : a + t ∈ Slab.H b L := by simpa only [r, ZMod.natCast_zmod_val] using member
  have tmem := (Slab.H b L).sub_mem sumMem ha
  exact tOutside (by simpa only [add_sub_cancel_left] using tmem)

/-- The retained first-weight part of the actual lower residual. -/
noncomputable def coincidentFirstResidual {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a t : ZMod b) : HField :=
  ∑ u ∈ (range H).filter (fun u => c + u < H),
    (coincidentShiftedProfile Fu H u (t + H - u) -
      coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u

/-- The actual first residual is constant along every joint earlier period.
The physical first weights are independent of the test phase. -/
theorem coincident_first_residual_period {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (a t p : ZMod b)
    (period : p ∈ EarlierPeriodSubgroup (H := H) Fu) :
    coincidentFirstResidual S a (t + p) = coincidentFirstResidual S a t := by
  unfold coincidentFirstResidual
  apply Finset.sum_congr rfl
  intro u hu
  have uH : u < H := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
  have per := (shifted_profile_period_iff (H := H) Fu p).2 (period u uH)
  have one : coincidentShiftedProfile Fu H u (t + p + H - u) =
      coincidentShiftedProfile Fu H u (t + H - u) := by
    have e := per (t + H - u)
    have arg : t + p + H - u = (t + H - u) + p := by ring
    rwa [arg]
  have two : coincidentShiftedProfile Fu H u (t + p) =
      coincidentShiftedProfile Fu H u t := per t
  rw [one, two]
  rfl

/-- A constant forcing term in a finite coset equation must vanish: translation
by a subgroup element permutes the actual coset. -/
theorem finite_coset_constant_forcing {b : ℕ} [NeZero b]
    (P : AddSubgroup (ZMod b)) (a t : ZMod b) (ha : a ∈ P)
    (f : ZMod b → HField) (K C : HField)
    (row : ∀ p ∈ P, K * (f (t + p + a) - f (t + p)) + C = 0) :
    C = 0 ∧ (K ≠ 0 → ∀ p ∈ P, f (t + p + a) = f (t + p)) := by
  classical
  let T : Finset (ZMod b) := univ.filter (· ∈ P)
  have memT : ∀ p, p ∈ T ↔ p ∈ P := fun p => by simp [T]
  have count : (T.card : HField) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 ⟨0, (memT 0).2 P.zero_mem⟩).ne'
  have shift : (∑ p ∈ T, (f (t + p + a) - f (t + p))) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    refine sum_equiv (Equiv.addRight a) (fun p => ?_) (fun p _ => ?_)
    · rw [memT, memT, Equiv.coe_addRight]
      exact ⟨fun h => P.add_mem h ha, fun h => by simpa using P.sub_mem h ha⟩
    · rw [Equiv.coe_addRight, add_assoc]
  have total : (∑ p ∈ T, (K * (f (t + p + a) - f (t + p)) + C)) = 0 := by
    refine sum_eq_zero fun p hp => row p ((memT p).1 hp)
  rw [sum_add_distrib, ← mul_sum, shift, mul_zero, zero_add,
    sum_const, nsmul_eq_mul] at total
  have c0 : C = 0 := (mul_eq_zero.mp total).resolve_left count
  refine ⟨c0, ?_⟩
  intro kn p hp
  have e := row p hp
  rw [c0, add_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left kn)

/-- At the selected physical minimum H, the actual first residual cancels by
finite-coset summation and grade H is invariant on the fitted middle coset. -/
theorem selected_middle_coset_class_sum {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (Hc : c < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (tOutside : t ∉ Slab.H b L)
    (middleLo : H < t.val % L) (middleHi : t.val % L + H < L)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p)
    (changed : anchoredCoincidentArrival h b c a a ≠ 0) :
    coincidentFirstResidual S a t = 0 ∧
      ∀ r : ZMod b, r - t ∈ Slab.H b L → Fu H (a + r) = Fu H r := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have Hb : H ≤ b := by have := S.step; omega
  have earlierA : a ∈ EarlierPeriodSubgroup (H := H) Fu := by rw [groupEq]; exact ha
  have delay : H ≤ delayAt Fu a := (delay_ge_iff_earlier_subgroup Hb a).2 earlierA
  have equation : ∀ p ∈ Slab.H b L,
      anchoredCoincidentArrival h b c a a * (Fu H (t + p + a) - Fu H (t + p)) +
        coincidentFirstResidual S a t = 0 := by
    intro p hp
    let r := t + p
    have same : r - t ∈ Slab.H b L := by
      have eq : r - t = p := by dsimp [r]; abel
      rw [eq]
      exact hp
    have rem := coincident_coset_remainder Lb same
    have lo : H < r.val % L := by rw [rem]; exact middleLo
    have hi : r.val % L + H < L := by rw [rem]; exact middleHi
    have out : r ∉ Slab.H b L := by
      intro rm
      have negp := (Slab.H b L).neg_mem hp
      have back := (Slab.H b L).add_mem rm negp
      apply tOutside
      simpa only [r, add_neg_cancel_right] using back
    have targetSame : (a + r) - t ∈ Slab.H b L := by
      have sum := (Slab.H b L).add_mem ha same
      convert sum using 1
      abel
    have fit := coincident_middle_coset_fits H0 HL Lb t r middleLo middleHi same
    have targetFit := coincident_middle_coset_fits H0 HL Lb t (a + r) middleLo middleHi targetSame
    have arrival := selected_middle_off_subgroup_arrival_zero h S H0 Hc head headRot bQ dvd
      room short growth groupEq HL Lb a r ha out lo hi picked selected
    have first := selected_middle_coset_first_residual S H0 head headRot bQ dvd room short growth
      groupEq HL Lb a r a0 ha out lo hi picked selected
    change offSubgroupLowerResidual S a r = coincidentFirstResidual S a r at first
    have row := off_subgroup_actual_shifted_row S H0 head headRot bQ dvd room short growth
      HL Lb a r a0 ha delay out fit.1 fit.2 (by omega)
    rw [arrival, mul_zero, add_zero, first] at row
    have earlierP : p ∈ EarlierPeriodSubgroup (H := H) Fu := by rw [groupEq]; exact hp
    have constant := coincident_first_residual_period S a t p earlierP
    change coincidentFirstResidual S a r = coincidentFirstResidual S a t at constant
    rw [constant] at row
    have arg : a + r = t + p + a := by dsimp [r]; abel
    rw [arg] at row
    exact row
  have result := finite_coset_constant_forcing (Slab.H b L) a t ha (Fu H)
    (anchoredCoincidentArrival h b c a a) (coincidentFirstResidual S a t) equation
  refine ⟨result.1, ?_⟩
  intro r same
  have e := result.2 changed (r - t) same
  have one : t + (r - t) = r := by abel
  rw [one] at e
  simpa only [add_comm] using e

end SkewExistenceAyb.Offsets
