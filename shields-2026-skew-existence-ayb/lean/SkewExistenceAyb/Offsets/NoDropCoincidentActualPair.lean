/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentEndpointClosure

/-! The ordered equation at the actual chosen adjacent slab pair. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- The physical c-corner difference of the specified pair and its shift. -/
noncomputable def actualPairArrival {F B : Diagram} {N : ℕ}
    (h : Coequal F B N) (c i j t : ℕ) : HField :=
  entryAt h.left h.span_left c (i + t) - entryAt h.left h.span_left c (j + t)

/-- The exact arm residual on the specified two placements. -/
noncomputable def actualPairArmDifference {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (i j t u : ℕ) : HField :=
  let D := h.turn.board (H + c) S.reach
  D.armsZ ((i : ℤ) + H) ((c : ℤ) - H) (c + t) (i + t) (i + c) u -
    D.armsZ ((j : ℤ) + H) ((c : ℤ) - H) (c + t) (j + t) (j + c) u

/-- The unremoved quadratic residual on the same two physical placements. -/
noncomputable def actualPairQuadraticDifference {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (i j t : ℕ) : HField :=
  let D := h.turn.board (H + c) S.reach
  quadPart D.X (i + t) (N - (i + c)) (N - (c + t)) -
    quadPart D.X (j + t) (N - (j + c)) (N - (c + t))

/-- The actual pair satisfies the real ordered row whenever both translated
intervals fit. The three residual families remain unaltered. -/
theorem actual_pair_ordered_balance {F B : Diagram} {N H b c d i j t : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (i0 : 0 < i) (j0 : 0 < j) (fit : i + c + t < N) (fit' : j + c + t < N)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (out : (i : ZMod b) + t ≠ 0) (t0 : 0 < t) (tfit : H + t < b) :
    actualPairArrival h c i j 0 * (Fu H ((i : ZMod b) + t) - Fu H t) +
      (Fu H i + Fu H t) * actualPairArrival h c i j t +
      (∑ u ∈ range H, actualPairArmDifference S i j t u) +
      (∑ u ∈ Ico (H + 1) (N + (H + c) + 1), actualPairArmDifference S i j t u) +
      actualPairQuadraticDifference S i j t = 0 := by
  have offI : ¬b ∣ i := fun e => off ((ZMod.natCast_eq_zero_iff _ _).2 e)
  have offJ : ¬b ∣ j := fun e => off (same.trans ((ZMod.natCast_eq_zero_iff _ _).2 e))
  have offIT : ¬b ∣ i + t := by
    intro e
    apply out
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff _ _).2 e
  have offJT : ¬b ∣ j + t := by
    intro e
    apply out
    simpa only [Nat.cast_add, ← same] using (ZMod.natCast_eq_zero_iff _ _).2 e
  have first := coincident_grade_H_actual_arm S H0 t0 tfit i0 fit offI offIT
  have second := coincident_grade_H_actual_arm S H0 t0 tfit j0 fit' offJ offJT
  have main := coincident_actual_ordered_difference S t0 tfit i0 j0 fit fit' same
  have fixed := coincident_fixed_same_residue S H0 t0 tfit i0 j0 fit fit' same
    offI offJ offIT offJT
  dsimp only at first second main
  simp only [same] at first
  let U := N + (H + c) + 1
  have split := sum_range_add_sum_Ico (actualPairArmDifference S i j t) (m := H + 1) (n := U)
    (by dsimp [U]; omega)
  rw [sum_range_succ] at split
  change (∑ u ∈ range U, actualPairArmDifference S i j t u) +
    actualPairQuadraticDifference S i j t = 0 at main
  rw [← split] at main
  have thisH : actualPairArmDifference S i j t H =
      (Fu H ((i : ZMod b) + t) - Fu H t) * actualPairArrival h c i j 0 +
        (Fu H i + Fu H t) * actualPairArrival h c i j t := by
    dsimp only [actualPairArmDifference, actualPairArrival]
    simp only [Nat.add_zero]
    rw [first, second, fixed, same]
    ring
  rw [thisH] at main
  linear_combination main

/-- The quadratic residual vanishes on the same chosen physical pair. The
two moving arm pairs are measured at the true positions; the common fixed
arm needs no fitted positive mate. -/
theorem actual_pair_quadratic_zero {F B : Diagram} {N H b c d i j t : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (twoH : 2 * H < b)
    (bi : b ≤ i) (bj : b ≤ j)
    (fit : i + c + t + H < N) (fit' : j + c + t + H < N)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (out : (i : ZMod b) + t ≠ 0) :
    actualPairQuadraticDifference S i j t = 0 := by
  let D := h.turn.board (H + c) S.reach
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have Nphase : (N : ZMod b) = c := by
    have e := (ZMod.natCast_eq_zero_iff _ _).2 S.span.2
    rwa [Nat.cast_sub S.span.1, sub_eq_zero] at e
  have A : ((i + t : ℕ) : ZMod b) = (i : ZMod b) + t := by simp
  have A' : ((j + t : ℕ) : ZMod b) = (i : ZMod b) + t := by simp [same]
  have B : ((N - (i + c) : ℕ) : ZMod b) = -(i : ZMod b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase]
    ring
  have B' : ((N - (j + c) : ℕ) : ZMod b) = -(i : ZMod b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nphase, ← same]
    ring
  have offA : ¬b ∣ i + t := fun dv =>
    out (A.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offA' : ¬b ∣ j + t := fun dv =>
    out (A'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offB : ¬b ∣ N - (i + c) := fun dv => (neg_ne_zero.mpr off)
    (B.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have offB' : ¬b ∣ N - (j + c) := fun dv => (neg_ne_zero.mpr off)
    (B'.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have arms : ∀ u ≤ 2 * H,
      D.arm u (i + t) = D.arm u (j + t) ∧
      D.arm u (N - (i + c)) = D.arm u (N - (j + c)) := by
    intro u uH
    have ub : u < b := by omega
    have pA := coincident_fitted_physical_arm S ub (i := i + t) (by omega)
      (by omega) (by omega) (by omega) (fun _ => offA)
    have pA' := coincident_fitted_physical_arm S ub (i := j + t) (by omega)
      (by omega) (by omega) (by omega) (fun _ => offA')
    have pB := coincident_fitted_physical_arm S ub (i := N - (i + c)) (by omega)
      (by omega) (by omega) (by omega) (fun _ => offB)
    have pB' := coincident_fitted_physical_arm S ub (i := N - (j + c)) (by omega)
      (by omega) (by omega) (by omega) (fun _ => offB')
    rw [A] at pA
    rw [A'] at pA'
    rw [B] at pB
    rw [B'] at pB'
    exact ⟨pA.trans pA'.symm, pB.trans pB'.symm⟩
  change quadPart D.X (i + t) (N - (i + c)) (N - (c + t)) -
    quadPart D.X (j + t) (N - (j + c)) (N - (c + t)) = 0
  exact coincident_quadratic_equal_moving_arms S (by omega) (by omega)
    (fun u hu => (arms u hu).1) (fun u hu => (arms u hu).2)

/-- The first positive shift beyond the terminal private-window margin is
exactly `N-(j+c+b)+1`; at that shift both ordered intervals may still fit. -/
theorem actual_pair_terminal_window_cutoff {N b c i j t : ℕ}
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j) :
    (InWindow N b c (i + t) ∧ InWindow N b c (j + t) ↔
      t ≤ N - (j + c + b)) ∧
    ¬InWindow N b c (j + (N - (j + c + b) + 1)) := by
  dsimp [InWindow] at *
  omega

/-- At every shift whose two actual private windows fit, a changed arriving
corner forces the genuine grade-H profile zero on that arriving phase. -/
theorem actual_pair_arrival_forces_zero {F B : Diagram} {N H Q b c d i j t : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    (wi : InWindow N b c (i + t)) (wj : InWindow N b c (j + t))
    (same : (i : ZMod b) = j) (out : (i : ZMod b) + t ≠ 0)
    (changed : actualPairArrival h c i j t ≠ 0) : Fu H ((i : ZMod b) + t) = 0 := by
  have same' : ((i + t : ℕ) : ZMod b) = ((j + t : ℕ) : ZMod b) := by
    simp only [Nat.cast_add, same]
  have off : ((i + t : ℕ) : ZMod b) ≠ 0 := by simpa only [Nat.cast_add] using out
  have close : ((i + t : ℕ) : ZMod b) + c ≠ c := by
    intro e
    apply off
    exact add_right_cancel (by simpa only [zero_add] using e)
  have diff : entryAt h.left h.span_left c (i + t) ≠
      entryAt h.left h.span_left c (j + t) := by
    intro eq
    apply changed
    unfold actualPairArrival
    rw [eq, sub_self]
  have z := natural_private_changing_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth S.width wi wj same' off close diff
  simpa only [Nat.cast_add] using z.2.2.2.1

/-- At an actual last private pair the very first positive shift loses the
terminal private-window margin, although both physical ordered placements
and the grade-`H+1` list are still fitted. -/
theorem actual_pair_last_private_shift {F B : Diagram} {N H b c d i j : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (ij : i ≤ j) (last : j + c + b = N) :
    i + c + 1 < N ∧ j + c + 1 < N ∧ H + 1 < b ∧
      ¬InWindow N b c (j + 1) := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have width := S.width
  have cutoff := actual_pair_terminal_window_cutoff (t := 1) wi wj ij
  have nsub : N - (j + c + b) = 0 := by omega
  rw [nsub] at cutoff
  simpa only [zero_add] using
    (show i + c + 1 < N ∧ j + c + 1 < N ∧ H + 1 < b ∧
      ¬InWindow N b c (j + (0 + 1)) from ⟨by omega, by omega, by omega, cutoff.2⟩)

/-- The original selected change supplies its own coefficient and its genuine
grade-H zero, without relocating the difference to the canonical slabs. -/
theorem actual_pair_changed_corner_zero {F B : Diagram} {N H Q b c d i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j) :
    actualPairArrival h c i j 0 ≠ 0 ∧ Fu H i = 0 := by
  have diff : actualPairArrival h c i j 0 ≠ 0 := by
    simpa only [actualPairArrival, Nat.add_zero, sub_ne_zero] using changed
  refine ⟨diff, ?_⟩
  have z := actual_pair_arrival_forces_zero (t := 0) S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth (by simpa using wi) (by simpa using wj) same (by simpa using off) diff
  simpa using z

/-- The previous endpoint closure applies to a selected pair exactly when
the selected starts are the two canonical starts; no relocation is inferred. -/
theorem actual_pair_canonical_delay_ne_height {F B : Diagram} {N H Q b c d i : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (origin : i = b + ((i : ZMod b).val))
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c (i + b))
    (Hc : H ≤ c) : delayAt Fu (i : ZMod b) ≠ H := by
  have changeA : anchoredCoincidentArrival h b c (i : ZMod b) (i : ZMod b) ≠ 0 := by
    rw [anchored_arrival_at_anchor]
    unfold physicalCoincidentArrival
    have second : i + b = 2 * b + (i : ZMod b).val := by omega
    rw [← origin, ← second]
    exact sub_ne_zero.mpr changed
  exact coincident_delay_ne_height_of_width S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth (i : ZMod b) changeA Hc

end SkewExistenceAyb.Offsets
