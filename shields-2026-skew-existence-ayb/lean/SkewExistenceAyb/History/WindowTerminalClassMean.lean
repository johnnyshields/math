/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowOlderOrbitMean

/-!
# Separate means on actual earlier-gcd classes

A class is a genuine fiber of `ZMod q → ZMod L`; the complete cycle is
used only when `q<y` gives physical representatives.  The unpaid anchor and
joint/private hypotheses remain those of the older-orbit theorem.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- A genuine earlier-gcd class of the fitted `q`-cycle. -/
noncomputable def olderClass (q L : ℕ) [NeZero q] (Lq : L ∣ q) (r : ZMod L) : Finset (ZMod q) := by
  classical
  exact univ.filter fun z => ZMod.castHom Lq (ZMod L) z = r

/-- Translation by a shift in the kernel permutes each actual class; hence
any finite difference with that shift has zero class mean. -/
theorem older_class_difference_sum {q L : ℕ} [NeZero q] (Lq : L ∣ q)
    (F : ZMod q → HField) (d : ZMod q) (d0 : ZMod.castHom Lq (ZMod L) d = 0)
    (r : ZMod L) :
    ∑ z ∈ olderClass q L Lq r, (F z - F (z - d)) = 0 := by
  classical
  have class_shift : ∀ z : ZMod q,
      ZMod.castHom Lq (ZMod L) (z - d) = ZMod.castHom Lq (ZMod L) z := by
    intro z
    rw [map_sub, d0, sub_zero]
  unfold olderClass
  rw [sum_filter]
  have equal : (∑ z : ZMod q, if ZMod.castHom Lq (ZMod L) z = r then F (z - d) else 0) =
      ∑ z : ZMod q, if ZMod.castHom Lq (ZMod L) z = r then F z else 0 := by
    have e := Equiv.sum_comp (Equiv.subRight d)
      (fun z : ZMod q => if ZMod.castHom Lq (ZMod L) z = r then F z else 0)
    simpa only [Equiv.subRight_apply, class_shift] using e
  calc
    (∑ z : ZMod q, if ZMod.castHom Lq (ZMod L) z = r then F z - F (z - d) else 0) =
        ∑ z : ZMod q, ((if ZMod.castHom Lq (ZMod L) z = r then F z else 0) -
          (if ZMod.castHom Lq (ZMod L) z = r then F (z - d) else 0)) := by
      refine sum_congr rfl fun z hz => ?_
      split_ifs <;> simp
    _ = 0 := by rw [sum_sub_distrib, equal, sub_self]

/-- An `L`-periodic function on the `q`-cycle is constant on each fiber of
the actual quotient, when `L ∣ q`. -/
theorem older_class_constant_of_period {q L : ℕ} [NeZero q] (Lq : L ∣ q)
    (F : ZMod q → HField) (per : Function.Periodic F (L : ZMod q))
    {z z' : ZMod q} (same : ZMod.castHom Lq (ZMod L) z = ZMod.castHom Lq (ZMod L) z') :
    F z = F z' := by
  have vals : (z.val : ZMod L) = (z'.val : ZMod L) := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using same
  have zero : (((z'.val : ℤ) - z.val : ℤ) : ZMod L) = 0 := by
    push_cast
    rw [vals, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 zero
  have valEq : (z.val : ℤ) + k * (L : ℤ) = z'.val := by
    rw [mul_comm] at hk
    omega
  have transport : z + (k : ZMod q) * (L : ZMod q) = z' := by
    have e := congrArg (fun t : ℤ => (t : ZMod q)) valEq
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using e
  have e := (per.int_mul k) z
  rw [transport] at e
  exact e.symm

/-- The current table is `L`-periodic on the `q`-cycle, using the actual
earlier-site shifts already paid by the preterminal linked producer. -/
theorem older_current_completion_gcd_period
    {a q P R W L s : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField}
    {X Y : ℕ → ℕ → HField} {n v τ : ℕ}
    (h : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    [NeZero q]
    (sites : ∀ z ∈ earlierSites X R s, ∃ j ≤ W, A j (a + j - z) ≠ 0)
    (Ldef : L = earlierGcd X R s P) :
    Function.Periodic (gridTableCompletion Y n v s τ 1 P q 0) (L : ZMod q) := by
  have per := linked_V0_period_gcd h (earlierSites X R s) sites
  change Function.Periodic (tableExt (table Y n v s τ) 1 P 0) (earlierGcd X R s P : ℤ) at per
  rw [← Ldef] at per
  intro z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  have cast : (i : ZMod q) + (L : ZMod q) = ((i + L : ℤ) : ZMod q) := by simp
  rw [cast, gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd,
    gridTableCompletion_read _ _ _ _ _ _ _ _ _ h.P_dvd]
  exact per i

/-- If the anchor period `q` and one paid leading shift generate `P`, the
same physically fitted leading-age cycle has period `P`. -/
theorem older_interior_pair_generates_period {q d P : ℕ} [NeZero q]
    (U : ZMod q → HField) (per : Function.Periodic U (d : ZMod q))
    (generate : Nat.gcd d q = P) :
    Function.Periodic U (P : ZMod q) := by
  let F : ℤ → HField := fun z => U z
  have qper : Function.Periodic F (q : ℤ) := by
    intro z
    dsimp [F]
    simp
  have dper : Function.Periodic F (d : ℤ) := by
    intro z
    dsimp [F]
    simpa only [Int.cast_add, Int.cast_natCast] using per (z : ZMod q)
  have gper := periodic_gcd qper ({d} : Finset ℕ) (by
    intro j hj
    have : j = d := by simpa using hj
    subst j
    exact dper)
  simp only [Finset.gcd_singleton, id_eq] at gper
  have norm : _root_.normalize d = d := by simp
  rw [norm, generate] at gper
  intro z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  simpa only [F, Int.cast_add, Int.cast_natCast] using gper i

/-- For an actual nonzero earlier score, both endpoints lie on the earlier
gcd, so its shift preserves every earlier-gcd class. -/
theorem older_earlier_shift_on_gcd
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s P y ell : ℕ} (ellR : ell < R) (yell : y < ell)
    (active : X (y * s) ((ell - y) * s) ≠ 0) :
    earlierGcd X R s P ∣ ell - y := by
  have mate : X ((ell - y) * s) ((ell - (ell - y)) * s) ≠ 0 := by
    rw [show ell - (ell - y) = y by omega, H.X_skew]
    exact neg_ne_zero.2 active
  exact earlierGcd_dvd X ell ellR (ell - y) (by omega) mate

/-- One actual earlier score separately has zero sum on each complete
`L`-class.  The nonzero case uses both skew-paired grid endpoints. -/
theorem older_single_earlier_class_mean_zero
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (H : ArrayFacts N m n (ent h.xM) X Y)
    {q P R s v τ y L ell : ℕ} [NeZero q] (Lq : L ∣ q)
    (Leq : L = earlierGcd X R s P) (ellR : ell < R) (yell : y < ell) (r : ZMod L) :
    (∑ z ∈ olderClass q L Lq r, X (y * s) ((ell - y) * s) *
      (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
        gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell))) = 0 := by
  classical
  by_cases active : X (y * s) ((ell - y) * s) = 0
  · simp [active]
  have ddiv : L ∣ ell - y := by
    rw [Leq]
    exact older_earlier_shift_on_gcd H ellR yell active
  have d0 : ZMod.castHom Lq (ZMod L) (((ell - y : ℕ) : ZMod q)) = 0 := by
    simp only [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 ddiv
  have diff := older_class_difference_sum Lq
    (gridTableCompletion Y n v s τ 1 P q (R - ell)) (((ell - y : ℕ) : ZMod q)) d0 r
  have shift : ∀ z : ZMod q, z - ((ell - y : ℕ) : ZMod q) = z + y - ell := by
    intro z
    rw [Nat.cast_sub yell.le]
    ring
  simp_rw [shift] at diff
  rw [← mul_sum, diff, mul_zero]

/-- The individual class mean, written entirely in actual short-row
readings.  Every `gridStart` and both of its shifted landings are fitted
before they are identified with their cyclic representatives. -/
theorem older_physical_earlier_class_mean_zero
    {F B : Diagram} {N m n : ℕ} {h₀ : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (H : ArrayFacts N m n (ent h₀.xM) X Y)
    {a q P R W s v τ y L ell : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField} [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (Lq : L ∣ q) (Leq : L = earlierGcd X R s P)
    (qy : q < y) (yR : y ≤ R) (aell : a < ell) (ellR : ell < R) (yell : y < ell)
    (r : ZMod L) :
    (∑ z ∈ olderClass q L Lq r,
      let i := gridStart q (R - y + 1) z
      X (y * s) ((ell - y) * s) *
        (table Y n v s τ (R - ell) (i : ℤ) -
          table Y n v s τ (R - ell) ((i : ℤ) + y - ell))) = 0 := by
  classical
  have actual :
      (∑ z ∈ olderClass q L Lq r,
        let i := gridStart q (R - y + 1) z
        X (y * s) ((ell - y) * s) *
          (table Y n v s τ (R - ell) (i : ℤ) -
            table Y n v s τ (R - ell) ((i : ℤ) + y - ell))) =
      (∑ z ∈ olderClass q L Lq r, X (y * s) ((ell - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
          gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell))) := by
    refine sum_congr rfl fun z hz => ?_
    let i := gridStart q (R - y + 1) z
    have bounds := gridStart_short_bounds (q := q) (R := R) (y := y) yR qy z
    have reads := older_true_completion_reads linked (ell := ell) (y := y) (i := i)
      aell ellR.le yell.le bounds.1 bounds.2.1
    have iz : (i : ZMod q) = z := bounds.2.2
    rw [iz] at reads
    change X (y * s) ((ell - y) * s) *
      (table Y n v s τ (R - ell) (i : ℤ) -
        table Y n v s τ (R - ell) ((i : ℤ) + y - ell)) = _
    rw [reads.1, reads.2]
  rw [actual]
  exact older_single_earlier_class_mean_zero H Lq Leq ellR yell r

/-- Each actual earlier-score difference has zero mean on every complete
`L`-class.  A zero multiplier is handled before asking for its grid shift. -/
theorem older_earlier_class_mean_zero
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R s v τ y L : ℕ} [NeZero q] (Lq : L ∣ q)
    (Leq : L = earlierGcd X R s P) (r : ZMod L) :
    (∑ z ∈ olderClass q L Lq r, ∑ ell ∈ Ico (a + 1) R,
      if y < ell then X (y * s) ((ell - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q (R - ell) z -
          gridTableCompletion Y n v s τ 1 P q (R - ell) (z + y - ell)) else 0) = 0 := by
  classical
  rw [sum_comm]
  refine sum_eq_zero fun ell hell => ?_
  by_cases yell : y < ell
  · simp only [ite_eq_left yell]
    exact older_single_earlier_class_mean_zero H Lq Leq (mem_Ico.mp hell).2 yell r
  · simp [yell]

/-- The separate complete mean on every actual `L`-class kills the
terminal increment.  The earlier-force cancellation uses only genuine
earlier score endpoints; constancy of the current table is a proved
`L`-period, not a period inferred from the terminal equation. -/
theorem older_terminal_class_payment
    {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (H : ArrayFacts N m n (ent h.xM) X Y)
    {a q P R s v τ y L : ℕ} [NeZero q] (Lq : L ∣ q)
    (Ldef : L = earlierGcd X R s P)
    (per : Function.Periodic (gridTableCompletion Y n v s τ 1 P q 0) (L : ZMod q))
    (charge : HField)
    (paid : ∀ z : ZMod q, olderOrbitRest X Y n v s τ a R y P q charge z = 0)
    (charge_zero : charge = 0) :
    ∀ z : ZMod q, X (y * s) ((R - y) * s) *
      (gridTableCompletion Y n v s τ 1 P q 0 z -
        gridTableCompletion Y n v s τ 1 P q 0 (z + y - R)) = 0 := by
  classical
  intro z
  let π := ZMod.castHom Lq (ZMod L)
  let S := olderClass q L Lq (π z)
  have zin : z ∈ S := by
    change z ∈ univ.filter (fun w : ZMod q => π w = π z)
    simp
  have card0 : (S.card : HField) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨z, zin⟩).ne'
  have cls : ∀ w ∈ S, π w = π z := by
    intro w hw
    simpa only [S, olderClass, mem_filter, mem_univ, true_and] using hw
  have constant : ∀ w ∈ S,
      X (y * s) ((R - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q 0 w -
          gridTableCompletion Y n v s τ 1 P q 0 (w + y - R)) =
      X (y * s) ((R - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q 0 z -
          gridTableCompletion Y n v s τ 1 P q 0 (z + y - R)) := by
    intro w hw
    have same := cls w hw
    have sameShift : π (w + y - R) = π (z + y - R) := by
      simp only [map_sub, map_add]
      rw [same]
    have first := older_class_constant_of_period Lq _ per same
    have second := older_class_constant_of_period Lq _ per sameShift
    rw [first, second]
  have earlier := older_earlier_class_mean_zero (a := a) (v := v) (τ := τ) (y := y) H Lq Ldef (π z)
  have allzero : ∑ w ∈ S, olderOrbitRest X Y n v s τ a R y P q charge w = 0 :=
    sum_eq_zero fun w hw => paid w
  have terminalZero :
      (∑ w ∈ S, X (y * s) ((R - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q 0 w -
          gridTableCompletion Y n v s τ 1 P q 0 (w + y - R))) = 0 := by
    simp only [olderOrbitRest, charge_zero, add_zero, sum_add_distrib, S, earlier, zero_add] at allzero
    exact allzero
  have termConst :
      (∑ w ∈ S, X (y * s) ((R - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q 0 w -
          gridTableCompletion Y n v s τ 1 P q 0 (w + y - R))) =
      (S.card : HField) * (X (y * s) ((R - y) * s) *
        (gridTableCompletion Y n v s τ 1 P q 0 z -
          gridTableCompletion Y n v s τ 1 P q 0 (z + y - R))) := by
    rw [sum_congr rfl constant, sum_const]
    simp [nsmul_eq_mul]
  rw [termConst] at terminalZero
  exact (mul_eq_zero.mp terminalZero).resolve_left card0

/-- The current-table `L`-period needed by the class mean comes from the
already-linked earlier sites, rather than the terminal test being analyzed. -/
theorem older_terminal_class_payment_from_linked
    {F B : Diagram} {N m n : ℕ} {h₀ : Coequal F B N}
    {X Y : ℕ → ℕ → HField} (H : ArrayFacts N m n (ent h₀.xM) X Y)
    {a q P R W L s v τ y : ℕ} {l₀ : ℤ} {A : ℕ → ℕ → HField} [NeZero q]
    (linked : LinkedLists a q P (R - 1) W 1 ((R - 1 : ℕ) : ℤ) l₀ A (table Y n v s τ))
    (Lq : L ∣ q) (Ldef : L = earlierGcd X R s P)
    (sites : ∀ z ∈ earlierSites X R s, ∃ j ≤ W, A j (a + j - z) ≠ 0)
    (charge : HField)
    (paid : ∀ z : ZMod q, olderOrbitRest X Y n v s τ a R y P q charge z = 0)
    (charge_zero : charge = 0) :
    ∀ z : ZMod q, X (y * s) ((R - y) * s) *
      (gridTableCompletion Y n v s τ 1 P q 0 z -
        gridTableCompletion Y n v s τ 1 P q 0 (z + y - R)) = 0 := by
  exact older_terminal_class_payment H Lq Ldef
    (older_current_completion_gcd_period linked sites Ldef) charge paid charge_zero

/-- The complete array-level class-mean step for one actual active leading
interior pair.  The anchor `q`-step and combined joint/private payment remain
explicit inputs; neither follows from the remainder-two weighted gap. -/
theorem older_terminal_class_from_arrays
    {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
    {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}
    (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {R s γ e v y τ σ : ℕ} [NeZero s]
    (sp : s ∣ p) (aR : m / s < R) (qy : Q / s < y) (ya : y < m / s)
    (active : X (y * s) ((m / s - y) * s) ≠ 0)
    (generate : Nat.gcd (m / s - y) (Q / s) = p / s)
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
      Function.Periodic U ((p / s : ℕ) : ZMod (Q / s)) ∧
      cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s) = 0 ∧
      (∀ i, R - y + 1 ≤ i → i ≤ R - 1 →
        X (y * s) ((R - y) * s) *
          (table Y n v s τ 0 i - table Y n v s τ 0 ((i : ℤ) + y - R)) = 0) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨P0, q0, Pq, Pa, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  let : NeZero (Q / s) := ⟨q0.ne'⟩
  set a := m / s with ha
  set P := p / s with hP
  set q := Q / s with hq
  set L := earlierGcd X R s P with hL
  have LP : L ∣ P := Nat.gcd_dvd_right _ _
  have Lq : L ∣ q := LP.trans Pq
  have am : a * s = m := Nat.div_mul_cancel (sp.trans LD.p_dvd)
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
  let A : ℕ → ℕ → HField := fun j z => if j ≤ R - 1 - a then score X a s j z else 0
  have sites : ∀ w ∈ earlierSites X R s, ∃ j ≤ R - 1 - a, A j (a + j - w) ≠ 0 := by
    intro w hw
    obtain ⟨_, ell, ellR, well, ne⟩ := mem_filter.1 hw
    have w0 : 0 < w := Nat.pos_of_ne_zero fun k => ne (by rw [k, zero_mul, (arrayFacts data pre).X_row])
    have wlt : w < ell := by
      refine lt_of_le_of_ne well fun k => ne ?_
      rw [k, Nat.sub_self, zero_mul, (arrayFacts data pre).X_skew, (arrayFacts data pre).X_row, neg_zero]
    have aell : a ≤ ell := by
      by_contra small
      refine ne ((arrayFacts data pre).X_below _ _ ?_)
      rw [← add_mul, Nat.add_sub_cancel' well, ← am]
      exact Nat.mul_lt_mul_of_pos_right (by omega) s0
    refine ⟨ell - a, by omega, ?_⟩
    have ae : a + (ell - a) = ell := by omega
    have jW : ell - a ≤ R - 1 - a := by omega
    simp only [A, ite_eq_left jW, score, ae]
    rw [ite_eq_left (show ell - w < ell by omega), Nat.sub_sub_self well, (arrayFacts data pre).X_skew]
    exact neg_ne_zero.2 ne
  obtain ⟨U, physical, paid, charge0, per⟩ :=
    older_leading_payment_from_arrays data LD pQ lowm mN pre sp aR qy ya active γs es vs NR nN
      τ0 τs σ0 σs split grid f read zero step combined_paid
  have perP := older_interior_pair_generates_period U per generate
  have term := older_terminal_class_payment_from_linked (arrayFacts data pre) linked Lq hL
    sites (cycleCharge (postCoeff X R s) f γ v (y * s) (τ : ZMod s)) paid charge0
  refine ⟨U, physical, perP, charge0, ?_⟩
  intro i st fi
  have reads := older_true_completion_reads linked (ell := R) (y := y) (i := i)
    aR le_rfl (by omega) st fi
  simp only [Nat.sub_self] at reads
  rw [reads.1, reads.2]
  exact term (i : ZMod q)

end SkewExistenceAyb.History
