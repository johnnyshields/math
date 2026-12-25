/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsGauge
import SkewExistenceAyb.Reach.Alignment

-- TODO-COPIED: skew-existence-ayb/lean/SkewExistenceAyb/Closeout/GaugedAlignment.lean (class-shift proof)

/-!
# Cyclic-class summation for a two-caps leaf

At a first offending offset, sum the paper's cap-gauge test over a complete
class. The grade-w term cancels by a permutation of that class; no pointwise
cancellation of that term is assumed. Actual-position tests are supplied below.
-/

namespace SkewExistenceAyb.Placements.TwoCapsLeafMean

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {b d : ℕ} [NeZero b] (db : d ∣ b)

/-- A complete d-class is invariant under a shift divisible by d. -/
theorem sum_class_shift (ρ : ZMod d) (k : ZMod b)
    (hk : ZMod.castHom db (ZMod d) k = 0) (F : ZMod b → HField) :
    ∑ z with ZMod.castHom db (ZMod d) z = ρ, F (z+k) =
      ∑ z with ZMod.castHom db (ZMod d) z = ρ, F z := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun z => ?_
  simp only [Equiv.coe_addRight, map_add, hk, add_zero]

/-- The paper's grade-w difference has zero class mean; its two terms need not
agree at any individual position. -/
theorem grade_w_mean (ρ : ZMod d) (A w : ZMod b)
    (hA : ZMod.castHom db (ZMod d) A = 0) (F : ZMod b → HField) :
    ∑ z with ZMod.castHom db (ZMod d) z = ρ,
      (F (z+w+A) - F (z+w)) = 0 := by
  classical
  rw [Finset.sum_sub_distrib]
  have H := sum_class_shift db ρ A hA (fun z => F (z+w))
  have eq : ∀ z : ZMod b, F (z+A+w) = F (z+w+A) := by
    intro z
    congr 1
    abel
  simp only [eq] at H
  rw [H, sub_self]

omit [NeZero b] in
/-- At the first nonzero gauge offset the full displayed cap-gauge equation
reduces to the grade-w difference and the leading difference. -/
theorem first_offset_equation (f : ℕ → ZMod b → HField) (q : ℕ → HField)
    (A z : ZMod b) {w : ℕ} (hw : 0 < w)
    (lower : ∀ i, 0 < i → i < w → q i = 0)
    (test : ∑ i ∈ Finset.range (w+1), q i *
      (f (w-i) (z+w+A) - f (w-i) (z+(w-i : ℕ))) = 0) :
    q 0 * (f w (z+w+A) - f w (z+w)) +
      q w * (f 0 (z+w+A) - f 0 z) = 0 := by
  rw [Finset.sum_range_succ] at test
  have H : ∑ i ∈ Finset.range w, q i *
      (f (w-i) (z+w+A) - f (w-i) (z+(w-i : ℕ))) =
      q 0 * (f w (z+w+A) - f w (z+w)) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [lower i (by omega) (Finset.mem_range.mp hi), zero_mul]
    · intro h
      exact (h (Finset.mem_range.mpr hw)).elim
  rw [H] at test
  simpa using test

/-- Summing a complete regular class eliminates the grade-w contribution.
The tests are the physically read cap-gauge equations after earlier positive
gauge coefficients have vanished; no conclusion about the current coefficient
is assumed. -/
theorem regular_class_mean [NeZero d] (ρ : ZMod d) (A w : ZMod b)
    (hA : ZMod.castHom db (ZMod d) A = 0) (F : ZMod b → HField)
    (B : ZMod d → HField) (q0 qw : HField)
    (tests : ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ →
      q0 * (F (z+w+A) - F (z+w)) +
      qw * (B (ZMod.castHom db (ZMod d) (z+w)) - B ρ) = 0) :
    qw * (B (ρ + ZMod.castHom db (ZMod d) w) - B ρ) = 0 := by
  classical
  let J : Finset (ZMod b) := Finset.univ.filter (fun z => ZMod.castHom db (ZMod d) z = ρ)
  have nonempty : J.Nonempty := by
    refine ⟨(ρ.val : ZMod b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  have H : ∑ z ∈ J, (q0 * (F (z+w+A) - F (z+w)) +
      qw * (B (ZMod.castHom db (ZMod d) (z+w)) - B ρ)) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply tests z
    exact (Finset.mem_filter.mp hz).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  have first : (∑ z ∈ J, (F (z+w+A) - F (z+w))) = 0 :=
    grade_w_mean db ρ A w hA F
  rw [first, mul_zero, zero_add] at H
  have each : ∀ z ∈ J, qw * (B (ZMod.castHom db (ZMod d) (z+w)) - B ρ)
      = qw * (B (ρ + ZMod.castHom db (ZMod d) w) - B ρ) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    rw [map_add, hz']
  rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (Nat.cast_ne_zero.mpr nonempty.card_pos.ne')

/-- A moved leading level makes the current first offending coefficient vanish. -/
theorem regular_class_forces_zero [NeZero d] (ρ : ZMod d) (A w : ZMod b)
    (hA : ZMod.castHom db (ZMod d) A = 0) (F : ZMod b → HField)
    (B : ZMod d → HField) (q0 qw : HField)
    (tests : ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ →
      q0 * (F (z+w+A) - F (z+w)) +
      qw * (B (ZMod.castHom db (ZMod d) (z+w)) - B ρ) = 0)
    (moved : B (ρ + ZMod.castHom db (ZMod d) w) ≠ B ρ) :
    qw = 0 :=
  (mul_eq_zero.mp (regular_class_mean db ρ A w hA F B q0 qw tests)).resolve_right
    (sub_ne_zero.mpr moved)

/-- Translate one actual parent test into the cyclic expression, using the
opening border correction at the zero representative. All profile equalities
are required only at the actual positive-row positions occurring in the test. -/
theorem actual_gauge_test {N A L η : ℕ} {F G D D' : Diagram}
    {h : Coequal F G N} (M : Matched (D := D) (D' := D') h A L)
    (reach : h.ReachLE η) (f : ℕ → ZMod b → HField) (z : ZMod b)
    {w : ℕ} (hw : 0 < w) (fit : z.val + w + η < L)
    (left : ∀ i ≤ w, h.rx (A+z.val+w) (A+z.val+η+i) =
      f (w-i) ((A+z.val+w : ℕ) : ZMod b))
    (right : ∀ i ≤ w, 0 < z.val+w-i → h.rx (z.val+w-i) (z.val+η) =
      f (w-i) ((z.val+w-i : ℕ) : ZMod b))
    (parent : h.rx A (A+η) = f 0 (A : ZMod b))
    (phase : f 0 (A : ZMod b) = f 0 0) :
    ∑ i ∈ Finset.range (w+1), coeff i (M.left.nu h.left) *
      (f (w-i) (z+w+(A : ZMod b)) - f (w-i) (z+(w-i : ℕ))) = 0 := by
  let g : ℕ → ℕ → HField := fun v x => f v x
  have actual : ∑ i ∈ Finset.range (w+1), coeff i (M.left.nu h.left) *
      (g (w-i) (A+z.val+w) - g (w-i) (z.val+w-i)) = 0 := by
    by_cases hz : z.val = 0
    · have H := TwoCapsGauge.opening_with_B0 M reach g hw (by omega)
        (fun i hi => by simpa only [hz, Nat.add_zero] using left i hi)
        (fun i hi => by
          simpa only [hz, Nat.zero_add] using right i (by omega) (by omega))
        parent (by simpa [g] using phase)
      rw [Finset.sum_range_succ]
      simpa only [hz, Nat.add_zero, Nat.zero_add, Nat.sub_self] using H
    · apply TwoCapsGauge.interior M reach g (by omega) fit
      · exact left
      · intro i hi
        exact right i hi (by omega)
  convert actual using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hiw : i ≤ w := by have := Finset.mem_range.mp hi; omega
  have hc : ((z.val+w-i : ℕ) : ZMod b) = z + ((w-i : ℕ) : ZMod b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hiw,
      ZMod.natCast_zmod_val]
    ring
  have hl : ((A+z.val+w : ℕ) : ZMod b) = z+w+(A : ZMod b) := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  change _ * (f (w-i) (z+w+(A : ZMod b)) - f (w-i) (z+(w-i : ℕ))) =
    _ * (f (w-i) ((A+z.val+w : ℕ) : ZMod b) -
      f (w-i) ((z.val+w-i : ℕ) : ZMod b))
  rw [hl, hc]

/-- Complete regular-class calibration directly from the displayed cap-gauge
sums, with every test including its real opening correction when `z = 0`. -/
theorem regular_class_from_gauge [NeZero d] (ρ : ZMod d) (A : ZMod b)
    {w : ℕ} (hw : 0 < w) (f : ℕ → ZMod b → HField) (B : ZMod d → HField)
    (q : ℕ → HField) (hA : ZMod.castHom db (ZMod d) A = 0)
    (lead : ∀ z, f 0 z = B (ZMod.castHom db (ZMod d) z))
    (lower : ∀ i, 0 < i → i < w → q i = 0)
    (tests : ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ →
      ∑ i ∈ Finset.range (w+1), q i *
        (f (w-i) (z+w+A) - f (w-i) (z+(w-i : ℕ))) = 0)
    (moved : B (ρ + ZMod.castHom db (ZMod d) (w : ZMod b)) ≠ B ρ) :
    q w = 0 := by
  apply regular_class_forces_zero db ρ A w hA (f w) B (q 0) (q w)
  · intro z hz
    have H := first_offset_equation f q A z hw lower (tests z hz)
    rw [lead, lead, map_add, map_add, hA, add_zero, hz] at H
    simpa only [map_add, hz] using H
  · exact moved

/-- In a width `b+c` leaf, every representative of an active leading class
fits at offsets `w ≤ c`: any lost representative would lie in the negative
blank `[-η,-1]`. -/
theorem active_class_fits [NeZero d] {a c η w : ℕ}
    (hcenter : η+a = c) (hw : w ≤ c)
    (B : ZMod d → HField)
    (blank : ∀ k : ℕ, 0 < k → k ≤ η → B (-((k : ℕ) : ZMod d)) = 0)
    (ρ : ZMod d) (active : B ρ ≠ 0)
    (z : ZMod b) (hz : ZMod.castHom db (ZMod d) z = ρ) :
    z.val + w + η < b+c := by
  have zb : z.val < b := ZMod.val_lt z
  by_contra no
  have kpos : 0 < b-z.val := by omega
  have ksmall : b-z.val ≤ η := by omega
  have bzero : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff b d).mpr db
  have phase : (z.val : ZMod d) = ρ := by
    have P := congrArg (ZMod.castHom db (ZMod d)) (ZMod.natCast_zmod_val z)
    rw [map_natCast] at P
    exact P.trans hz
  have key : -((b-z.val : ℕ) : ZMod d) = ρ := by
    rw [Nat.cast_sub (by omega), bzero, zero_sub, neg_neg, phase]
  exact active (key ▸ blank (b-z.val) kpos ksmall)

/-- Width `b+c` leaf: a complete, physically readable regular class with a moved
leading level rules out the first nonzero coefficient. The fit and reading
hypotheses keep every tested entry in the actual parent, with no exceptional
grade inserted at an omitted site. -/
theorem physical_leaf_regular [NeZero d] {N A c η : ℕ}
    {F G D D' : Diagram} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A (b+c)) (reach : h.ReachLE η)
    (f : ℕ → ZMod b → HField) (B : ZMod d → HField) (ρ : ZMod d)
    {w : ℕ} (hw : 0 < w) (hA : ZMod.castHom db (ZMod d) (A : ZMod b) = 0)
    (lead : ∀ z, f 0 z = B (ZMod.castHom db (ZMod d) z))
    (lower : ∀ i, 0 < i → i < w → coeff i (M.left.nu h.left) = 0)
    (fit : ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ →
      z.val + w + η < b+c)
    (left : ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ → ∀ i ≤ w,
      h.rx (A+z.val+w) (A+z.val+η+i) =
        f (w-i) ((A+z.val+w : ℕ) : ZMod b))
    (right : ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ → ∀ i ≤ w,
      0 < z.val+w-i → h.rx (z.val+w-i) (z.val+η) =
        f (w-i) ((z.val+w-i : ℕ) : ZMod b))
    (parent : h.rx A (A+η) = f 0 (A : ZMod b))
    (moved : B (ρ + ZMod.castHom db (ZMod d) (w : ZMod b)) ≠ B ρ) :
    coeff w (M.left.nu h.left) = 0 := by
  have phase : f 0 (A : ZMod b) = f 0 0 := by
    rw [lead, lead, hA, map_zero]
  apply regular_class_from_gauge db ρ (A : ZMod b) hw f B
    (fun i => coeff i (M.left.nu h.left)) hA lead lower
  · intro z hz
    exact actual_gauge_test M reach f z hw (fit z hz) (left z hz) (right z hz) parent phase
  · exact moved

/-- The opposite-level counting argument supplies an active moved class away
from any one omitted phase. It includes the case of an active zero phase. -/
theorem moved_away_from_one_exception [NeZero d] (B : ZMod d → HField)
    (center shift omitted : ZMod d)
    (odd : ∀ x, B (center-x) = -B x)
    (nonperiod : ¬ ∀ x, B (x+shift) = B x) :
    ∃ x, x ≠ omitted ∧ B x ≠ 0 ∧ B (x+shift) ≠ B x := by
  by_contra no
  push Not at no
  apply nonperiod
  exact periodic_of_one_exception B center shift omitted odd no

omit [NeZero b] in
/-- At the exceptional grade `w=b-a`, the omitted output grid corresponds
exactly to the start class `a`, not an invented value at that output. -/
theorem exceptional_start [NeZero d] (hdb : d ∣ b) {a : ℕ} (hab : a ≤ b) (z : ZMod d) :
    z + ((b-a : ℕ) : ZMod d) = 0 ↔ z = (a : ZMod d) := by
  have b0 : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff b d).mpr hdb
  rw [Nat.cast_sub hab, b0, zero_sub, ← sub_eq_add_neg]
  exact sub_eq_zero

/-- Exceptional grade on the leaf: choose a moved active class away from `a`
by the opposite-level argument, then use its actual regular tests. The omitted
class is never assigned a profile value. -/
theorem physical_leaf_exceptional [NeZero d] {N A c η a : ℕ}
    {F G D D' : Diagram} {h : Coequal F G N}
    (M : Matched (D := D) (D' := D') h A (b+c)) (reach : h.ReachLE η)
    (f : ℕ → ZMod b → HField) (B : ZMod d → HField)
    (center : ZMod d) (hab : a < b) (hcenter : η+a = c) (hwc : b-a ≤ c)
    (blank : ∀ k : ℕ, 0 < k → k ≤ η → B (-((k : ℕ) : ZMod d)) = 0)
    (hA : ZMod.castHom db (ZMod d) (A : ZMod b) = 0)
    (lead : ∀ z, f 0 z = B (ZMod.castHom db (ZMod d) z))
    (odd : ∀ x, B (center-x) = -B x)
    (nonperiod : ¬ ∀ x, B (x + ((b-a : ℕ) : ZMod d)) = B x)
    (lower : ∀ i, 0 < i → i < b-a → coeff i (M.left.nu h.left) = 0)
    (left : ∀ ρ : ZMod d, ρ ≠ (a : ZMod d) → B ρ ≠ 0 →
      ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ → ∀ i ≤ b-a,
      h.rx (A+z.val+(b-a)) (A+z.val+η+i) =
        f (b-a-i) ((A+z.val+(b-a) : ℕ) : ZMod b))
    (right : ∀ ρ : ZMod d, ρ ≠ (a : ZMod d) → B ρ ≠ 0 →
      ∀ z : ZMod b, ZMod.castHom db (ZMod d) z = ρ → ∀ i ≤ b-a,
      0 < z.val+(b-a)-i → h.rx (z.val+(b-a)-i) (z.val+η) =
        f (b-a-i) ((z.val+(b-a)-i : ℕ) : ZMod b))
    (parent : h.rx A (A+η) = f 0 (A : ZMod b)) :
    coeff (b-a) (M.left.nu h.left) = 0 := by
  obtain ⟨ρ, hρ, active, moved⟩ :=
    moved_away_from_one_exception B center ((b-a : ℕ) : ZMod d) a odd nonperiod
  apply physical_leaf_regular db M reach f B ρ (by omega) hA lead lower
    (active_class_fits db hcenter hwc B blank ρ active)
    (left ρ hρ active) (right ρ hρ active) parent
  simpa only [map_natCast] using moved

end SkewExistenceAyb.Placements.TwoCapsLeafMean
