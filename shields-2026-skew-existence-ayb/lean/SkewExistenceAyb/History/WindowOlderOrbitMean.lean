/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowShortOlder
import SkewExistenceAyb.History.WindowLeadingMean

/-!
# A physical orbit in the older terminal equation

The orbit is formed only after its representatives and both landings have
been fitted.  The separate remainder-two private-balance input is not
assumed to have been proved.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- Sum along a whole finite orbit (possibly with repeated vertices).  If
the nonleading force is invariant on the orbit, it is separately zero and
the nonzero leading multiplier forces its shift. -/
theorem finite_orbit_leading_payment {K : Type*} [Field K] [CharZero K]
    {q : ℕ} [NeZero q] (U W : ZMod q → K) (A : K) (d : ZMod q)
    (A0 : A ≠ 0) (per : Function.Periodic W d)
    (row : ∀ z, A * (U z - U (z + d)) + W z = 0) :
    (∀ z, W z = 0) ∧ Function.Periodic U d := by
  have q0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have force : ∀ z, W z = 0 := by
    intro z
    have walk : ∀ k : ℕ, A * (U (z + k * d) - U z) = (k : K) * W z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have w := (per.nat_mul k) z
        have e := row (z + k * d)
        have wz : W (z + k * d) = W z := by simpa using w
        rw [wz] at e
        rw [show z + ((k + 1 : ℕ) : ZMod q) * d = (z + (k : ZMod q) * d) + d by
          push_cast
          ring]
        push_cast
        linear_combination ih - e
    have e := walk q
    simp only [ZMod.natCast_self, zero_mul, add_zero, sub_self, mul_zero] at e
    exact ((mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr q0.ne'))
  constructor
  · exact force
  · intro z
    have e := row z
    rw [force z, add_zero] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left A0)).symm

/-- The older-row orientation has the landing `z-d`; the same full orbit
payment gives the positive `d`-period. -/
theorem finite_orbit_leading_payment_sub {K : Type*} [Field K] [CharZero K]
    {q : ℕ} [NeZero q] (U W : ZMod q → K) (A : K) (d : ZMod q)
    (A0 : A ≠ 0) (per : Function.Periodic W d)
    (row : ∀ z, A * (U z - U (z - d)) + W z = 0) :
    (∀ z, W z = 0) ∧ Function.Periodic U d := by
  have negper : Function.Periodic W (-d) := by
    intro z
    have e := per (z - d)
    simpa [sub_eq_add_neg] using e.symm
  have negrow : ∀ z, A * (U z - U (z + -d)) + W z = 0 := by
    intro z
    simpa [sub_eq_add_neg] using row z
  obtain ⟨paid, shift⟩ := finite_orbit_leading_payment U W A (-d) A0 negper negrow
  refine ⟨paid, ?_⟩
  intro z
  have e := shift (z + d)
  simpa using e.symm

/-- At the borderline `y=q`, the residue `R mod q` has no physical
representative in the short starts.  It may not be inserted into the orbit
equation without a separate fitted test. -/
theorem older_punctured_vertex_not_fitted {q R i : ℕ} [NeZero q]
    (qR : q ≤ R) (start : R - q + 1 ≤ i) (finish : i ≤ R - 1) :
    (i : ZMod q) ≠ (R : ZMod q) := by
  intro eq
  have iR : i ≤ R := by omega
  have z : ((R - i : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub iR, eq, sub_self]
  have div : q ∣ R - i := (ZMod.natCast_eq_zero_iff _ _).1 z
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) div

/-- Every already-linked table is invariant under an active leading shift.
This follows from the separately paid leading term in `linked_lists`. -/
theorem older_linked_leading_period
    {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → HField} {V : ℕ → ℤ → HField}
    (h : LinkedLists a q P R W H B l A V) {y w : ℕ}
    (active : A 0 y ≠ 0) (wW : w ≤ W) :
    Function.Periodic (tableExt V H P w) ((a : ℤ) - y) := by
  intro z
  have e := (linked_lists h w wW).2 0 (by omega) y (z + ((a : ℤ) - y))
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at e
  have shift : z + ((a : ℤ) - y) + y - a = z := by ring
  rw [shift] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left active)

/-- The same invariance on the common `q`-cycle of a physically fitted
earlier table. -/
theorem older_completion_leading_period
    {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → HField}
    {Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P R W H B l A (table Y n v s τ))
    [NeZero q] {y w : ℕ} (ya : y ≤ a)
    (active : A 0 y ≠ 0) (wW : w ≤ W) :
    Function.Periodic (gridTableCompletion Y n v s τ H P q w) ((a - y : ℕ) : ZMod q) := by
  have period := older_linked_leading_period h active wW
  intro z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  have cast : (i : ZMod q) + ((a - y : ℕ) : ZMod q) = ((i + ((a : ℤ) - y)) : ℤ) := by
    rw [Nat.cast_sub ya]
    push_cast
    ring
  rw [cast, gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd,
    gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd]
  exact period i

/-- Both readings of any strictly post-leading score, including `R`, are
on its true fitted interval for a physical short-row start. -/
theorem older_true_completion_reads
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {Y : ℕ → ℕ → HField} {n v s τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] {ell y i : ℕ} (aell : a < ell) (ellR : ell ≤ R) (yl : y ≤ ell)
    (start : R - y + 1 ≤ i) (finish : i ≤ R - 1) :
    table Y n v s τ (R - ell) (i : ℤ) =
        gridTableCompletion Y n v s τ 1 P q (R - ell) (i : ZMod q) ∧
      table Y n v s τ (R - ell) ((i : ℤ) + y - ell) =
        gridTableCompletion Y n v s τ 1 P q (R - ell) ((i : ZMod q) + y - ell) := by
  have yR : y ≤ R := by omega
  have wW : R - ell ≤ W := by have := h.total; omega
  have rd : ((R - y : ℕ) : ℤ) = R - y := Nat.cast_sub yR
  have le : ((R - ell : ℕ) : ℤ) = R - ell := Nat.cast_sub ellR
  have r1 : ((R - 1 : ℕ) : ℤ) = R - 1 := by omega
  have st' : ((R - y + 1 : ℕ) : ℤ) ≤ i := by exact_mod_cast start
  have fi' : (i : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast finish
  have reads := grid_earlier_linked_reads (R := R) h yl wW (i : ℤ)
    (by push_cast at st'; omega) (by omega)
    (by push_cast at st'; omega) (by omega)
  have first := grid_table_read Y n v s τ (R - ell) (i : ℤ)
  have second := grid_table_shift_read Y n v s τ R ell y yl (i : ℤ)
  constructor
  · simpa only [Int.cast_natCast] using first.symm.trans reads.1
  · simpa only [Int.cast_natCast] using second.symm.trans reads.2

/-- The nonleading force in the physical older equation, with each later
score on its own linked table, the terminal score, and the measured charge. -/
noncomputable def olderOrbitRest (X Y : ℕ → ℕ → HField) (n v s τ a R y P q : ℕ)
    (charge : HField) (z : ZMod q) : HField :=
  (∑ ell ∈ Ico (a + 1) R,
    if y < ell then X (y * s) ((ell - y) * s) *
      (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
        gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell)) else 0) +
  X (y * s) ((R - y) * s) *
    (gridTableCompletion Y n v s τ 1 P q 0 z -
      gridTableCompletion Y n v s τ 1 P q 0 (z + y - R)) + charge

/-- The whole nonleading force, including the terminal multiplier and the
constant measured charge, is invariant under the active leading shift. -/
theorem olderOrbitRest_period
    {a q P R W : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {X Y : ℕ → ℕ → HField} {n v s τ y : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q] (_aR : a < R) (ya : y < a) (active : A 0 y ≠ 0) (charge : HField) :
    Function.Periodic (olderOrbitRest X Y n v s τ a R y P q charge)
      ((a - y : ℕ) : ZMod q) := by
  intro z
  unfold olderOrbitRest
  have per0 := older_completion_leading_period h ya.le active (w := 0) (by omega)
  have perEll : ∀ ell ∈ Ico (a + 1) R,
      Function.Periodic (gridTableCompletion Y n v s τ 1 P q (R - ell))
        ((a - y : ℕ) : ZMod q) := by
    intro ell hell
    have bounds := mem_Ico.mp hell
    have wW : R - ell ≤ W := by have := h.total; omega
    exact older_completion_leading_period h ya.le active wW
  have sum_eq :
      (∑ ell ∈ Ico (a + 1) R,
        if y < ell then X (y * s) ((ell - y) * s) *
          (gridTableCompletion Y n v s τ 1 P q (R - ell) (z + ((a - y : ℕ) : ZMod q)) -
            gridTableCompletion Y n v s τ 1 P q (R - ell)
              (z + ((a - y : ℕ) : ZMod q) + y - ell)) else 0) =
      (∑ ell ∈ Ico (a + 1) R,
        if y < ell then X (y * s) ((ell - y) * s) *
          (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
            gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell)) else 0) := by
    refine sum_congr rfl fun ell hell => ?_
    split_ifs
    · have p := perEll ell hell
      rw [p, show z + ((a - y : ℕ) : ZMod q) + y - ell =
        (z + y - ell) + ((a - y : ℕ) : ZMod q) by ring, p]
    · rfl
  rw [sum_eq, per0, show z + ((a - y : ℕ) : ZMod q) + y - R =
    (z + y - R) + ((a - y : ℕ) : ZMod q) by ring, per0]

/-- The complete mean of the nonleading force is exactly `q` times the
constant grid-leg charge. -/
theorem olderOrbitRest_exact_mean
    {a q P R s n v τ y : ℕ} {X Y : ℕ → ℕ → HField} [NeZero q]
    (charge : HField) :
    (∑ z : ZMod q, olderOrbitRest X Y n v s τ a R y P q charge z) = (q : HField) * charge := by
  classical
  have diffs : ∀ (F : ZMod q → HField) (d : ZMod q),
      ∑ z, (F z - F (z + y - d)) = 0 := by
    intro F d
    have h := grid_difference_sum (L := q) F (d - y)
    have same : ∀ z : ZMod q, z - (d - y) = z + y - d := by intro z; ring
    simpa only [same] using h
  have higher :
      (∑ z : ZMod q, ∑ ell ∈ Ico (a + 1) R,
        if y < ell then X (y * s) ((ell - y) * s) *
          (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
            gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell)) else 0) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun ell hell => ?_
    by_cases c : y < ell
    · simp only [ite_eq_left c, ← mul_sum]
      rw [diffs _ (ell : ZMod q), mul_zero]
    · simp [c]
  have terminal :
      (∑ z : ZMod q, X (y * s) ((R - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q 0 z -
          gridTableCompletion Y n v s τ 1 P q 0 (z + y - R))) = 0 := by
    rw [← mul_sum, diffs _ (R : ZMod q), mul_zero]
  simp only [olderOrbitRest, sum_add_distrib, higher, terminal, zero_add]
  simp [nsmul_eq_mul]

/-- Once the whole nonleading force is paid, its complete mean kills the
constant grid-leg charge; it does not alone separate the later summands. -/
theorem olderOrbitRest_charge_zero
    {a q P R s n v τ y : ℕ} {X Y : ℕ → ℕ → HField} [NeZero q]
    (charge : HField) (paid : ∀ z : ZMod q, olderOrbitRest X Y n v s τ a R y P q charge z = 0) :
    charge = 0 := by
  have allzero : ∑ z : ZMod q, olderOrbitRest X Y n v s τ a R y P q charge z = 0 :=
    sum_eq_zero fun z hz => paid z
  rw [olderOrbitRest_exact_mean] at allzero
  exact (mul_eq_zero.mp allzero).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne q))

/-- If the joint/private contribution has not been paid, the complete mean
retains its exact total instead of discarding it. -/
theorem olderOrbitRest_mean_with_extra
    {a q P R s n v τ y : ℕ} {X Y : ℕ → ℕ → HField} [NeZero q]
    (charge : HField) (extra : ZMod q → HField)
    (row : ∀ z, olderOrbitRest X Y n v s τ a R y P q charge z + extra z = 0) :
    (q : HField) * charge + ∑ z, extra z = 0 := by
  have allzero : ∑ z : ZMod q, (olderOrbitRest X Y n v s τ a R y P q charge z + extra z) = 0 :=
    sum_eq_zero fun z hz => row z
  rw [sum_add_distrib, olderOrbitRest_exact_mean] at allzero
  exact allzero

/-- Even before paying the leading term, a complete `q`-mean of the full
older equation retains exactly the sum of the unpaired joint/private force. -/
theorem older_full_mean_with_unpaid
    {a q P R s n v τ y : ℕ} {X Y : ℕ → ℕ → HField} [NeZero q]
    (U extra : ZMod q → HField) (A charge : HField) (d : ZMod q)
    (row : ∀ z, A * (U z - U (z - d)) +
      olderOrbitRest X Y n v s τ a R y P q charge z + extra z = 0) :
    (q : HField) * charge + ∑ z, extra z = 0 := by
  have leading : (∑ z : ZMod q, A * (U z - U (z - d))) = 0 := by
    rw [← mul_sum, grid_difference_sum, mul_zero]
  have allzero :
      ∑ z : ZMod q, (A * (U z - U (z - d)) +
        olderOrbitRest X Y n v s τ a R y P q charge z + extra z) = 0 :=
    sum_eq_zero fun z hz => row z
  rw [sum_add_distrib, sum_add_distrib, leading, olderOrbitRest_exact_mean, zero_add] at allzero
  exact allzero

/-- The complete-mean hypothesis needed to kill the grid charge is exactly
zero sum of the retained joint/private force. -/
theorem older_full_mean_zero_extra
    {a q P R s n v τ y : ℕ} {X Y : ℕ → ℕ → HField} [NeZero q]
    (U extra : ZMod q → HField) (A charge : HField) (d : ZMod q)
    (row : ∀ z, A * (U z - U (z - d)) +
      olderOrbitRest X Y n v s τ a R y P q charge z + extra z = 0)
    (mean : ∑ z, extra z = 0) : charge = 0 := by
  have eq := older_full_mean_with_unpaid U extra A charge d row
  rw [mean, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne q))

/-- A physical representative at every vertex of the short row yields the
older equation on the complete `q`-cycle.  The actual joint term and both
private legs are removed only as one paid combined contribution. -/
theorem older_physical_orbit_rows
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField}
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v y τ σ : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (aR : a < R) (qy : q < y) (ya : y < a)
    (γs : γ < s) (am : a * s = m) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q))
    (combined_paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      jointTerm X Y n R s γ v y ((i * s + τ : ℕ) : ℤ) +
      (cycleCharge (postCoeff X R s) f γ v (i * s + τ)
          (((R + (R - y) - i) * s + σ : ℕ) : ZMod s) +
        cycleCharge (postCoeff X R s) f γ v ((R + (R - y) - i) * s + σ)
          ((y * s : ℕ) : ZMod s)) = 0) :
    ∃ U : ZMod q → HField,
      (∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
        table Y n v s τ (R - a) (i : ℤ) = U i ∧
        table Y n v s τ (R - a) ((i : ℤ) + y - a) = U ((i : ZMod q) + y - a)) ∧
      ∀ z, X (y * s) ((a - y) * s) *
        (U z - U (z - ((a - y : ℕ) : ZMod q))) +
      olderOrbitRest X Y n v s τ a R y P q
        (cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s)) z = 0 := by
  obtain ⟨U, Uread⟩ := grid_short_first_score_reads (Y := Y) (y := y) aR ya.le step
  have physical : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      table Y n v s τ (R - a) (i : ℤ) = U i ∧
      table Y n v s τ (R - a) ((i : ℤ) + y - a) = U ((i : ZMod q) + y - a) := by
    intro i st fi
    have r := Uread i st fi
    have h0 := grid_table_read Y n v s τ (R - a) (i : ℤ)
    have h1 := grid_table_shift_read Y n v s τ R a y ya.le (i : ℤ)
    constructor
    · exact h0.symm.trans r.1
    · exact h1.symm.trans r.2
  refine ⟨U, physical, ?_⟩
  intro z
  let i := gridStart q (R - y + 1) z
  have yR : y < R := by omega
  have bounds := gridStart_short_bounds (q := q) (R := R) (y := y) yR.le qy z
  have st : R - y + 1 ≤ i := bounds.1
  have fi : i ≤ R - 1 := bounds.2.1
  have iz : (i : ZMod q) = z := bounds.2.2
  have lead := Uread i st fi
  have lead0 := grid_table_read Y n v s τ (R - a) (i : ℤ)
  have lead1 := grid_table_shift_read Y n v s τ R a y ya.le (i : ℤ)
  have lead0' : table Y n v s τ (R - a) (i : ℤ) = U z := by
    rw [← iz]
    exact lead0.symm.trans lead.1
  have lead1' : table Y n v s τ (R - a) ((i : ℤ) + y - a) =
      U (z - ((a - y : ℕ) : ZMod q)) := by
    have cast : (i : ZMod q) + y - a = z - ((a - y : ℕ) : ZMod q) := by
      rw [iz, Nat.cast_sub ya.le]
      ring
    rw [← cast]
    exact lead1.symm.trans lead.2
  have rest_reads :
      (∑ ell ∈ Ico (a + 1) R,
        if y < ell then X (y * s) ((ell - y) * s) *
          (table Y n v s τ (R - ell) i - table Y n v s τ (R - ell) ((i : ℤ) + y - ell))
        else 0) =
      (∑ ell ∈ Ico (a + 1) R,
        if y < ell then X (y * s) ((ell - y) * s) *
          (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
            gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell))
        else 0) := by
    refine sum_congr rfl fun ell hell => ?_
    split_ifs with yell
    · have e := older_true_completion_reads linked (ell := ell) (y := y) (i := i)
        (by have := mem_Ico.mp hell; omega) (by have := mem_Ico.mp hell; omega) yell.le st fi
      rw [iz] at e
      rw [e.1, e.2]
    · rfl
  have terminal := older_true_completion_reads linked (ell := R) (y := y) (i := i)
    aR le_rfl yR.le st fi
  rw [iz] at terminal
  simp only [Nat.sub_self] at terminal
  have full := short_older_joint H γs am aR.le yR NR nN τ0 τs σ0 σs split st fi grid f read zero
  dsimp only at full
  have pair := combined_paid i st fi
  have row : olderTerm X Y n v s τ a R y i +
      X (y * s) ((R - y) * s) *
        (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R)) +
      cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 := by
    linear_combination full - pair
  unfold olderTerm at row
  rw [sum_eq_sum_Ico_succ_bot aR, ite_eq_left ya, lead0', lead1', rest_reads,
    terminal.1, terminal.2] at row
  unfold olderOrbitRest
  linear_combination row

/-- One actual active leading site `q<y<a` is paid termwise after orbit
summation.  No missing vertex is inserted: `q<y` supplies a true
representative of every vertex of the orbit. -/
theorem older_physical_leading_payment
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField}
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R W s γ e v y τ σ : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    [NeZero q] [NeZero s]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (aR : a < R) (qy : q < y) (ya : y < a)
    (active : X (y * s) ((a - y) * s) ≠ 0) (lead_eq : A 0 y = X (y * s) ((a - y) * s))
    (γs : γ < s) (am : a * s = m) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (step : ∀ i : ℤ, 1 + (R - a : ℕ) + q ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - a) i = table Y n v s τ (R - a) (i - q))
    (combined_paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      jointTerm X Y n R s γ v y ((i * s + τ : ℕ) : ℤ) +
      (cycleCharge (postCoeff X R s) f γ v (i * s + τ)
          (((R + (R - y) - i) * s + σ : ℕ) : ZMod s) +
        cycleCharge (postCoeff X R s) f γ v ((R + (R - y) - i) * s + σ)
          ((y * s : ℕ) : ZMod s)) = 0) :
    ∃ U : ZMod q → HField,
      (∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
        table Y n v s τ (R - a) (i : ℤ) = U i ∧
        table Y n v s τ (R - a) ((i : ℤ) + y - a) = U ((i : ZMod q) + y - a)) ∧
      (∀ z, olderOrbitRest X Y n v s τ a R y P q
        (cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s)) z = 0) ∧
      cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 ∧
      Function.Periodic U ((a - y : ℕ) : ZMod q) := by
  obtain ⟨U, physical, row⟩ := older_physical_orbit_rows H linked aR qy ya γs am NR nN τ0 τs σ0 σs
    split grid f read zero step combined_paid
  have lead : A 0 y ≠ 0 := by rwa [lead_eq]
  have per := olderOrbitRest_period (X := X) linked aR ya lead
    (cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s))
  obtain ⟨paid, period⟩ := finite_orbit_leading_payment_sub U _ _ _ active per row
  exact ⟨U, physical, paid, olderOrbitRest_charge_zero _ paid, period⟩

/-- Array-level version: the preterminal linked lists are produced from the
actual arrays, and the active leading score is identified with its actual
multiplier.  Only the physical anchor step and the combined joint/private
payment remain as hypotheses. -/
theorem older_leading_payment_from_arrays
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e v y τ σ : ℕ} [NeZero s]
    (sp : s ∣ p) (aR : m / s < R) (qy : Q / s < y) (ya : y < m / s)
    (active : X (y * s) ((m / s - y) * s) ≠ 0)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + v = R * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e v f) (zero : ZeroCompleted n R f)
    (step : ∀ i : ℤ, 1 + (R - m / s : ℕ) + Q / s ≤ i → i ≤ ((R - 1 : ℕ) : ℤ) →
      table Y n v s τ (R - m / s) i = table Y n v s τ (R - m / s) (i - (Q / s : ℕ)))
    (combined_paid : ∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
      jointTerm X Y n R s γ v y ((i * s + τ : ℕ) : ℤ) +
      (cycleCharge (postCoeff X R s) f γ v (i * s + τ)
          (((R + (R - y) - i) * s + σ : ℕ) : ZMod s) +
        cycleCharge (postCoeff X R s) f γ v ((R + (R - y) - i) * s + σ)
          ((y * s : ℕ) : ZMod s)) = 0) :
    ∃ U : ZMod (Q / s) → HField,
      (∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
        table Y n v s τ (R - m / s) (i : ℤ) = U i ∧
        table Y n v s τ (R - m / s) ((i : ℤ) + y - (m / s : ℕ)) =
          U ((i : ZMod (Q / s)) + y - (m / s : ℕ))) ∧
      (∀ z, olderOrbitRest X Y n v s τ (m / s) R y (p / s) (Q / s)
        (cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s)) z = 0) ∧
      cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 ∧
      Function.Periodic U ((m / s - y : ℕ) : ZMod (Q / s)) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have am : m / s * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
  obtain ⟨P0, q0, Pq, Pa, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  let : NeZero (Q / s) := ⟨q0.ne'⟩
  have reg : RegularSplit s n ((N : ℤ) - n) v R τ σ R γ :=
    { s_pos := by exact_mod_cast s0
      v0 := by omega
      vs := by exact_mod_cast vs
      e0 := by omega
      es := by omega
      γ0 := by omega
      γs := by exact_mod_cast γs
      total := by
        have nr := congrArg (fun z : ℕ => (z : ℤ)) NR
        push_cast at nr
        omega
      split := by exact_mod_cast split
      τ0 := by exact_mod_cast τ0
      τs := by exact_mod_cast τs
      σ0 := by exact_mod_cast σ0
      σs := by exact_mod_cast σs }
  have R0 : 0 < R := Nat.pos_of_ne_zero (fun e => by subst R; exact (Nat.not_lt_zero _) aR)
  have rs : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have grid' : ∀ u u', u + u' ≤ (R - 1) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u' :=
    fun u u' le => grid u u' (by omega)
  have linked := current_lists_of_arrays data LD pQ lowm mN pre s0 sp aR reg grid'
  have lead : (if 0 ≤ R - 1 - m / s then score X (m / s) s 0 y else 0) =
      X (y * s) ((m / s - y) * s) := by
    simp [score, ya]
  exact older_physical_leading_payment (arrayFacts data pre) linked aR qy ya active lead
    γs am NR nN τ0 τs σ0 σs split grid f read zero step combined_paid

end SkewExistenceAyb.History
