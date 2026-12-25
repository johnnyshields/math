/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentPhysicalMinimum
import SkewExistenceAyb.Offsets.NoDropCoincidentEndpointCoset
import SkewExistenceAyb.Offsets.NoDropCoincidentLowEndpointPayment

/-! The short physical representative of a low endpoint coset. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Slab SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- At the shortest low-endpoint representative the actual target cannot
wrap: its nonzero subgroup translate has a full L-margin at both ends. -/
theorem low_endpoint_target_no_wrap {H L b : ℕ} [NeZero b]
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b)
    (a0 : a ≠ 0) (ha : a ∈ Slab.H b L) (tle : t.val ≤ H) :
    (a + t).val = a.val + t.val ∧ H < (a + t).val ∧ H + t.val < b := by
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  have fit : a.val + t.val < b := by omega
  have e : ((a.val + t.val : ℕ) : ZMod b) = a + t := by
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
  have value := congrArg ZMod.val e
  have phase : (a + t).val = a.val + t.val := by
    simpa only [ZMod.val_natCast_of_lt fit] using value.symm
  exact ⟨phase, by omega, by omega⟩

/-- A nonnegative lower reach is already paid on an endpoint test; no
positive-mate assumption on the fixed reflected leg is made. -/
theorem low_endpoint_nonnegative_lower_arm_zero {F B : Diagram}
    {N H Q b c d L u : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0) (uH : u < H)
    (nonnegative : H ≤ c + u) (tfit : H + t.val < b)
    (per : Function.Periodic (Fu u) a) : coincidentArmDifference S a t.val u = 0 := by
  have e := low_endpoint_lower_arm_expression S bQ room a t uH tfit per
  have first : offSubgroupFirstWeight S a t u = 0 := by
    rcases lt_or_eq_of_le nonnegative with positive | axis
    · exact off_subgroup_lower_first_weight_zero S head headRot bQ dvd room short growth
        HL Lb a t a0 ha uH positive
    · exact off_subgroup_zero_reach_first_weight_zero S head headRot bQ dvd room short growth
        HL Lb a t a0 ha uH axis
  rw [first, mul_zero, zero_add] at e
  by_cases close : a + t + u - H = 0
  · have zero := off_subgroup_negative_closing_multiplier_zero S a t uH per close
    rw [zero, zero_mul] at e
    exact e
  · have second : offSubgroupSecondWeight S a t u = 0 := by
      rcases lt_or_eq_of_le nonnegative with positive | axis
      · exact off_subgroup_lower_second_weight_zero S head headRot bQ dvd room short growth
          a t out uH positive close
      · exact off_subgroup_zero_reach_second_weight_zero S head headRot bQ dvd room short growth
          a t out axis close
    rw [second, mul_zero] at e
    exact e

/-- The shortest low-endpoint test has no second signed straddle: every
negative second-arm term is paid by the actual physical minimum. -/
theorem low_endpoint_negative_second_terms_zero {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : t ∉ Slab.H b L) (tle : t.val ≤ H)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    ∀ u, c + u < H →
      coincidentShiftedProfile Fu H u t * offSubgroupSecondWeight S a t u = 0 := by
  have target := low_endpoint_target_no_wrap HL Lb a t a0 ha tle
  have earlier : a ∈ EarlierPeriodSubgroup (H := H) Fu := by rw [groupEq]; exact ha
  intro u negative
  have per : Function.Periodic (Fu u) a := earlier u (by omega)
  exact selected_physical_minimum_second_term_zero h S head headRot bQ dvd room short growth
    groupEq picked selected a t ha outside per negative (by omega)

/-- On the shortest low endpoint test the complete lower sum reduces to
the negative first-weight residual, without assuming any class sum. -/
theorem low_endpoint_lower_sum_first_residual {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : t ∉ Slab.H b L) (tle : t.val ≤ H)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    (∑ u ∈ range H, coincidentArmDifference S a t.val u) =
      ∑ u ∈ (range H).filter (fun u => c + u < H),
        (coincidentShiftedProfile Fu H u (t + H - u) -
          coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u := by
  have target := low_endpoint_target_no_wrap HL Lb a t a0 ha tle
  have out : a + t ≠ 0 := by
    intro eq
    rw [eq, ZMod.val_zero] at target
    omega
  have earlier : a ∈ EarlierPeriodSubgroup (H := H) Fu := by rw [groupEq]; exact ha
  calc
    (∑ u ∈ range H, coincidentArmDifference S a t.val u) =
        ∑ u ∈ (range H).filter (fun u => c + u < H), coincidentArmDifference S a t.val u := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u hu notmem
      have uH := Finset.mem_range.mp hu
      have nonnegative : H ≤ c + u := by
        by_contra bad
        exact notmem (Finset.mem_filter.mpr ⟨hu, by omega⟩)
      exact low_endpoint_nonnegative_lower_arm_zero S head headRot bQ dvd room short growth
        HL Lb a t a0 ha out uH nonnegative target.2.2 (earlier u uH)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have uH := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have negative := (Finset.mem_filter.mp hu).2
      have e := low_endpoint_lower_arm_expression S bQ room a t uH target.2.2 (earlier u uH)
      have zero := low_endpoint_negative_second_terms_zero h S head headRot bQ dvd room short
        growth groupEq HL Lb a t a0 ha outside tle picked selected u negative
      rw [zero, add_zero] at e
      exact e

/-- The actual short low-endpoint row: all high and quadratic terms are paid,
and the only remaining lower term is the explicit first-weight residual. -/
theorem low_endpoint_selected_short_row {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (_Hc : c < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : t ∉ Slab.H b L) (tle : t.val ≤ H)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * anchoredCoincidentArrival h b c a (a + t) +
      (∑ u ∈ (range H).filter (fun u => c + u < H),
        (coincidentShiftedProfile Fu H u (t + H - u) -
          coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u) = 0 := by
  have target := low_endpoint_target_no_wrap HL Lb a t a0 ha tle
  have t0 : t ≠ 0 := fun eq => outside (eq ▸ (Slab.H b L).zero_mem)
  have out : a + t ≠ 0 := by
    intro eq
    rw [eq, ZMod.val_zero] at target
    omega
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  have twoH : 2 * H < b := by omega
  have high := off_subgroup_high_sum_zero S head headRot bQ dvd room short growth
    HL Lb a t a0 ha out (by omega) target.2.2
  have quad := low_endpoint_quadratic_zero S bQ room twoH a t a0 out
  have lower := low_endpoint_lower_sum_first_residual S head headRot bQ dvd room short growth
    groupEq HL Lb a t a0 ha outside tle picked selected
  have row := anchored_coincident_ordered_balance S H0 bQ room a t a0 t0 out target.2.2
  rw [lower, high, quad] at row
  simpa only [add_zero] using row

/-- On the shortest endpoint test the actual arriving corner is also inside
the strict slab and cannot change at the selected physical minimum. -/
theorem low_endpoint_short_arrival_zero {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (Hc : c < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : t ∉ Slab.H b L) (tle : t.val ≤ H)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    anchoredCoincidentArrival h b c a (a + t) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have margins := coincident_nonzero_subgroup_bounds Lb ha a0
  have target := low_endpoint_target_no_wrap HL Lb a t a0 ha tle
  have Lmem : (L : ZMod b) ∈ Slab.H b L :=
    (Slab.mem_H_nat (b := b) Lb L).2 (dvd_refl L)
  have earlier : (L : ZMod b) ∈ EarlierPeriodSubgroup (H := H) Fu := by
    rw [groupEq]
    exact Lmem
  have dL := (earlier_generator_divisible_and_large S H0 Lb (fun u hu => earlier u hu)).1
  have L0 : 0 < L := by omega
  have dLe := Nat.le_of_dvd L0 dL
  have qlo : c < (a + t).val := by omega
  have qfit : (a + t).val + c < b := by omega
  have fit : b + c + (b - c - 1) + c < N := by omega
  have fit' : (b + b) + c + (b - c - 1) + c < N := by omega
  have phase1 : ((b + c : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
  have phase2 : (((b + b) + c : ℕ) : ZMod b) = c := by
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
  have at1 := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth phase1 fit
  have at2 := natural_root_slab_at_of_phase h S head headRot bQ dvd room short growth phase2 fit'
  have bound : ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
      ((H : ℤ) : WithTop ℤ) ≤ physicalSlabCost Fu p := by
    intro p hp
    rw [← selected.2.1]
    exact selected.2.2 p hp
  by_contra changed
  have real : ent (cM h.left h.span_left) (b + (a + t).val)
        (N - (b + (a + t).val + c)) ≠
      ent (cM h.left h.span_left) (b + b + (a + t).val)
        (N - (b + b + (a + t).val + c)) := by
    intro eq
    apply changed
    rw [anchored_arrival_at_shift]
    have av := ZMod.val_lt a
    have tv := ZMod.val_lt t
    rw [entryAt_eq h.left h.span_left (by omega),
      entryAt_eq h.left h.span_left (by omega)]
    rw [target.1] at eq
    have eq1 : b + a.val + t.val = b + (a.val + t.val) := by omega
    have eq2 : 2 * b + a.val + t.val = b + b + (a.val + t.val) := by omega
    rw [eq1, eq2, eq, sub_self]
  have member := physical_minimum_root_corner S groupEq bound (dvd_refl b)
    (dvd_add (dvd_refl b) (dvd_refl b)) fit fit' at1 at2 qlo qfit real
  have tmem := (Slab.H b L).sub_mem member ha
  exact outside (by simpa only [ZMod.natCast_zmod_val, add_sub_cancel_left] using tmem)

/-- On that test the actual row has no arrival term, leaving one explicit
first-weight residual against the grade-H increment. -/
theorem low_endpoint_selected_short_row_no_arrival {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (Hc : c < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : t ∉ Slab.H b L) (tle : t.val ≤ H)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
      (∑ u ∈ (range H).filter (fun u => c + u < H),
        (coincidentShiftedProfile Fu H u (t + H - u) -
          coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u) = 0 := by
  have row := low_endpoint_selected_short_row S H0 Hc head headRot bQ dvd room short growth
    groupEq HL Lb a t a0 ha outside tle picked selected
  have zero := low_endpoint_short_arrival_zero S H0 Hc head headRot bQ dvd room short growth
    groupEq HL Lb a t a0 ha outside tle picked selected
  rw [zero, mul_zero, add_zero] at row
  exact row

/-- Every nonzero low endpoint coset supplies an actual short test whose
second signed legs all fit one private slab and whose complete row has only
the first-weight residual. -/
theorem selected_low_endpoint_representative_row {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) (Hc : c < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (groupEq : EarlierPeriodSubgroup (H := H) Fu = Slab.H b L)
    (HL : H < L) (Lb : L ∣ b) (a r : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : r ∉ Slab.H b L)
    (low : r.val % L ≤ H)
    (picked : PhysicalSlabSample N b c)
    (selected : PhysicalSlabAdmissible h picked ∧
      physicalSlabCost Fu picked = ((H : ℤ) : WithTop ℤ) ∧
      ∀ p : PhysicalSlabSample N b c, PhysicalSlabAdmissible h p →
        physicalSlabCost Fu picked ≤ physicalSlabCost Fu p) :
    ∃ t : ZMod b, t - r ∈ Slab.H b L ∧ t ∉ Slab.H b L ∧
      0 < t.val ∧ t.val ≤ H ∧ H + t.val < b ∧
      (a + t).val = a.val + t.val ∧ H < (a + t).val ∧
      (∀ u, c + u < H → c + (H - (c + u)) < (a + t).val) ∧
      anchoredCoincidentArrival h b c a (a + t) = 0 ∧
      anchoredCoincidentArrival h b c a a * (Fu H (a + t) - Fu H t) +
        (∑ u ∈ (range H).filter (fun u => c + u < H),
          (coincidentShiftedProfile Fu H u (t + H - u) -
            coincidentShiftedProfile Fu H u t) * offSubgroupFirstWeight S a t u) = 0 := by
  obtain ⟨t, same, tpos, tle, tfit, target⟩ :=
    coincident_low_endpoint_representative HL Lb a r a0 ha outside low
  have tout : t ∉ Slab.H b L := by
    intro tm
    have back := (Slab.H b L).sub_mem tm same
    apply outside
    simpa only [sub_sub_cancel] using back
  have actual := low_endpoint_target_no_wrap HL Lb a t a0 ha tle
  have row := low_endpoint_selected_short_row_no_arrival S H0 Hc head headRot bQ dvd room
    short growth groupEq HL Lb a t a0 ha tout tle picked selected
  have arrival := low_endpoint_short_arrival_zero S H0 Hc head headRot bQ dvd room short growth
    groupEq HL Lb a t a0 ha tout tle picked selected
  refine ⟨t, same, tout, tpos, tle, tfit, actual.1, actual.2.1, ?_, arrival, row⟩
  intro u negative
  omega

/-- When the translated target lies before the head-crossing threshold, the
two actual grade-b second entries equal the same real pre-head entry. The
reference interval ends strictly before Q; it is not declared zero. -/
theorem short_target_grade_b_second_entries {F B : Diagram}
    {N H Q b c d : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (a t : ZMod b) (out : a + t ≠ 0) (targetShort : (a + t).val + c < H) :
    let R := c + b - H
    let ref := Q - b + (a + t).val
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    c < R ∧ R < b ∧ ref + R < Q ∧
      D.ent (y + t.val : ℕ) ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + b) =
        entryAt h.left h.span_left R ref ∧
      D.ent (y' + t.val : ℕ) ((y' + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + b) =
        entryAt h.left h.span_left R ref := by
  let R := c + b - H
  let ref := Q - b + (a + t).val
  let y := b + a.val
  let y' := 2 * b + a.val
  let z := y + t.val
  let z' := y' + t.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have rv := ZMod.val_lt (a + t)
  have cb : c < b := by omega
  have Rc : c < R := by dsimp [R]; omega
  have Rb : R < b := by dsimp [R]; omega
  have refEnd : ref + R < Q := by dsimp [ref, R]; omega
  have zN : z + c < N := by dsimp [z, y]; omega
  have z'N : z' + c < N := by dsimp [z', y']; omega
  have refN : ref + c < N := by dsimp [ref]; omega
  have cy : (y : ZMod b) = a := by simp [y]
  have cy' : (y' : ZMod b) = a := by simp [y']
  have zClass : (z : ZMod b) = a + t := by
    dsimp [z]
    simp only [Nat.cast_add, cy, ZMod.natCast_zmod_val]
  have z'Class : (z' : ZMod b) = a + t := by
    dsimp [z']
    simp only [Nat.cast_add, cy', ZMod.natCast_zmod_val]
  have refClass : (ref : ZMod b) = a + t := by
    have Qzero : ((Q - b : ℕ) : ZMod b) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_sub dvd dvd_rfl)
    dsimp [ref]
    simp only [Nat.cast_add, Qzero, zero_add, ZMod.natCast_zmod_val]
  have priv : (z : ZMod b) ≠ 0 ∨ (z : ZMod b) + R ≠ c := Or.inl (by rw [zClass]; exact out)
  have priv' : (z' : ZMod b) ≠ 0 ∨ (z' : ZMod b) + R ≠ c := Or.inl (by rw [z'Class]; exact out)
  have large := large_of_shortItems h.left h.span_left short
  have reloc := pairReloc_of_heads h.left h.span_left head headRot bQ dvd cb room
  have cmp := (natural_compared_growth h S head headRot bQ dvd room large growth dvd_rfl R Rc).1
  have equal := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) cmp zN refN
    (zClass.trans refClass.symm) priv
  have equal' := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) cmp z'N refN
    (z'Class.trans refClass.symm) priv'
  have endEq : ((y + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + b =
      ((z + R : ℕ) : ℤ) := by dsimp [z, R]; omega
  have endEq' : ((y' + c : ℕ) : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + b =
      ((z' + R : ℕ) : ℤ) := by dsimp [z', R]; omega
  simp only [Nat.cast_add] at endEq endEq'
  refine ⟨Rc, Rb, refEnd, ?_, ?_⟩
  · change (h.turn.board (H + c) S.reach).ent (z : ℕ)
      ((y + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + b) = _
    simp only [Nat.cast_add]
    rw [endEq]
    exact (coincident_board_entryAt S).trans equal
  · change (h.turn.board (H + c) S.reach).ent (z' : ℕ)
      ((y' + c : ℤ) + (c + t.val : ℕ) - (H + c : ℕ) + b) = _
    simp only [Nat.cast_add]
    rw [endEq']
    exact (coincident_board_entryAt S).trans equal'

/-- The grade-b short-target obstruction is the actual difference of the
two high reflected arms times one real pre-head entry. Fixed and first-weight
terms vanish physically; neither remaining factor is assumed zero. -/
theorem short_target_grade_b_exact_coefficient {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (out : a + t ≠ 0)
    (targetShort : (a + t).val + c < H) (tfit : H + t.val < b) :
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    coincidentArmDifference S a t.val b =
      (D.arm b (N - (y' + c)) - D.arm b (N - (y + c))) *
        entryAt h.left h.span_left (c + b - H) (Q - b + (a + t).val) := by
  let D := h.turn.board (H + c) S.reach
  let y := b + a.val
  let y' := 2 * b + a.val
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have cy : (y : ZMod b) = a := by simp [y]
  have cy' : (y' : ZMod b) = a := by simp [y']
  have W1 := coincident_high_first_weight_zero S head headRot bQ dvd room short growth
    HL Lb a a0 ha (y := y) (u := b) (by dsimp [y]; omega) cy le_rfl
  have W1' := coincident_high_first_weight_zero S head headRot bQ dvd room short growth
    HL Lb a a0 ha (y := y') (u := b) (by dsimp [y']; omega) cy' le_rfl
  have fixed := coincident_high_fixed_padding S t tfit (u := b) le_rfl
  have entries := short_target_grade_b_second_entries S head headRot bQ dvd room short growth
    a t out targetShort
  dsimp only at fixed entries
  obtain ⟨_, _, _, W2, W2'⟩ := entries
  unfold coincidentArmDifference Board.armsZ
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  dsimp [y] at W1
  dsimp [y'] at W1'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at W1 W1' fixed W2 W2' ⊢
  rw [W1, W1', fixed.1, fixed.2, W2, W2']
  ring

/-- The predecessor of a short low-endpoint representative is a real wrapped
test. Under its exact fit and short-target gates the first unpriced high
coefficient is the grade-b pre-head product above. -/
theorem low_endpoint_predecessor_grade_b_coefficient {F B : Diagram}
    {N H Q b c d L : ℕ} [NeZero b] [NeZero d]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (a t : ZMod b) (a0 : a ≠ 0)
    (ha : a ∈ Slab.H b L) (outside : t ∉ Slab.H b L)
    (tle : t.val ≤ H) (shortTarget : t.val + c < H)
    (predecessorFit : H + t.val < a.val) :
    let r := t - a
    let D := h.turn.board (H + c) S.reach
    let y := b + a.val
    let y' := 2 * b + a.val
    r - t ∈ Slab.H b L ∧ r ∉ Slab.H b L ∧
      r.val = b + t.val - a.val ∧ H + r.val < b ∧ a + r = t ∧
      Q - b + t.val + (c + b - H) < Q ∧
      coincidentArmDifference S a r.val b =
        (D.arm b (N - (y' + c)) - D.arm b (N - (y + c))) *
          entryAt h.left h.span_left (c + b - H) (Q - b + t.val) := by
  let r := t - a
  have av := ZMod.val_lt a
  have tv := ZMod.val_lt t
  have alt : t.val < a.val := by omega
  have vfit : b + t.val - a.val < b := by omega
  have cast : (((b + t.val - a.val : ℕ) : ZMod b)) = r := by
    dsimp [r]
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have rval : r.val = b + t.val - a.val := by
    have val := congrArg ZMod.val cast
    simpa only [ZMod.val_natCast_of_lt vfit] using val.symm
  have rfit : H + r.val < b := by rw [rval]; omega
  have ar : a + r = t := by dsimp [r]; abel
  have same : r - t ∈ Slab.H b L := by
    have eq : r - t = -a := by dsimp [r]; abel
    rw [eq]
    exact (Slab.H b L).neg_mem ha
  have rout : r ∉ Slab.H b L := by
    intro mem
    have sum := (Slab.H b L).add_mem ha mem
    exact outside (by simpa only [ar] using sum)
  have t0 : t ≠ 0 := fun eq => outside (eq ▸ (Slab.H b L).zero_mem)
  have target : a + r ≠ 0 := by rw [ar]; exact t0
  have shortR : (a + r).val + c < H := by rw [ar]; exact shortTarget
  have entries := short_target_grade_b_second_entries S head headRot bQ dvd room short growth
    a r target shortR
  have coeff := short_target_grade_b_exact_coefficient S head headRot bQ dvd room short growth
    HL Lb a r a0 ha target shortR rfit
  dsimp only at entries coeff ⊢
  rw [ar] at entries coeff
  exact ⟨same, rout, rval, rfit, ar, entries.2.2.1, coeff⟩

end SkewExistenceAyb.Offsets
