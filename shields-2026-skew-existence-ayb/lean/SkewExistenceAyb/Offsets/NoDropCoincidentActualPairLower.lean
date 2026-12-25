/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentActualPairHigh

/-! Lower ordered arms on actual fitted private pairs. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- Below the corner reach, actual private entries compare at positive reach;
at zero reach the retained private diagonal supplies the comparison. -/
theorem actual_pair_lower_private_entries {F B : Diagram} {N H Q b c d R z z' : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (Rc : R < c) (wz : InWindow N b R z) (wz' : InWindow N b R z')
    (same : (z : ZMod b) = z') (off : (z : ZMod b) ≠ 0)
    (close : (z : ZMod b) + R ≠ c) :
    entryAt h.left h.span_left R z = entryAt h.left h.span_left R z' := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  by_cases zero : R = 0
  · subst R
    apply natural_diagonal_private_phases h S headF headRF bQ dvd room short growth
      (by have := wz.2; omega) (by have := wz'.2; omega) same off
    simpa only [Nat.cast_zero, add_zero] using close
  · by_contra ne
    have conflict := natural_private_slab_corner h S headF headRF bQ dvd room short growth
      (by omega : 0 < R) wz wz' same off close ne
    omega

/-- The two lower moving-weight differences of the real ordered pair. -/
noncomputable def actualPairLowerWeights {F B : Diagram} {N H b c d : ℕ}
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (i j t u : ℕ) : HField × HField :=
  let D := h.turn.board (H + c) S.reach
  (D.ent ((i : ℤ) + H - u) (i + c : ℕ) -
      D.ent ((j : ℤ) + H - u) (j + c : ℕ),
    D.ent (i + t : ℕ) ((i + c : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u) -
      D.ent (j + t : ℕ) ((j + c : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u))

/-- Actual first moving weights agree at every nonnegative lower reach. The
original two windows supply the fit even at the last root. -/
theorem actual_pair_lower_first_weight_zero {F B : Diagram} {N H Q b c d L i j t u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b) (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (uH : u < H) (Hc : H ≤ c) :
    (actualPairLowerWeights S i j t u).1 = 0 := by
  let z := i + H - u
  let z' := j + H - u
  let R := c + u - H
  have step := S.step
  have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
  have Rc : R < c := by dsimp [R]; omega
  have endEq : z + R = i + c := by dsimp [z, R]; omega
  have endEq' : z' + R = j + c := by dsimp [z', R]; omega
  have zClass : (z : ZMod b) = (i : ZMod b) + (H - u : ℕ) := by
    dsimp [z]
    rw [show i + H - u = i + (H - u) by omega, Nat.cast_add]
  have z'Class : (z' : ZMod b) = (j : ZMod b) + (H - u : ℕ) := by
    dsimp [z']
    rw [show j + H - u = j + (H - u) by omega, Nat.cast_add]
  have sameZ : (z : ZMod b) = z' := by rw [zClass, z'Class, same]
  have offZ : (z : ZMod b) ≠ 0 := by
    intro eq
    have hmem : ((H - u : ℕ) : ZMod b) ∈ Slab.H b L := by
      have e : ((H - u : ℕ) : ZMod b) = -(i : ZMod b) := by
        rw [zClass] at eq
        linear_combination eq
      rw [e]
      exact (Slab.H b L).neg_mem ha
    have div : L ∣ H - u := (Slab.mem_H_nat (b := b) Lb (H - u)).1 hmem
    have lower := Nat.le_of_dvd (by omega : 0 < H - u) div
    omega
  have close : (z : ZMod b) + R ≠ c := by
    intro eq
    apply off
    rw [← Nat.cast_add, endEq, Nat.cast_add] at eq
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have wz : InWindow N b R z := by dsimp [InWindow, z, R] at *; omega
  have wz' : InWindow N b R z' := by dsimp [InWindow, z', R] at *; omega
  have eq := actual_pair_lower_private_entries S headF headRF bQ dvd room short growth
    Rc wz wz' sameZ offZ close
  have zInt : ((i : ℤ) + H - u) = (z : ℤ) := by dsimp [z]; omega
  have z'Int : ((j : ℤ) + H - u) = (z' : ℤ) := by dsimp [z']; omega
  unfold actualPairLowerWeights
  dsimp only
  rw [zInt, z'Int, ← endEq, ← endEq', coincident_board_entryAt S,
    coincident_board_entryAt S, eq, sub_self]

/-- The second moving weights agree when their actual shifted windows fit
and their common closing is private. The coincident closing is not read. -/
theorem actual_pair_lower_second_weight_zero {F B : Diagram} {N H Q b c d i j t u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (wi : InWindow N b c (i + t)) (wj : InWindow N b c (j + t))
    (same : (i : ZMod b) = j) (out : (i : ZMod b) + t ≠ 0)
    (uH : u < H) (Hc : H ≤ c) (close : (i : ZMod b) + t + u - H ≠ 0) :
    (actualPairLowerWeights S i j t u).2 = 0 := by
  let z := i + t
  let z' := j + t
  let R := c + u - H
  have Rc : R < c := by dsimp [R]; omega
  have sameZ : (z : ZMod b) = z' := by dsimp [z, z']; simp only [Nat.cast_add, same]
  have offZ : (z : ZMod b) ≠ 0 := by dsimp [z]; simpa only [Nat.cast_add] using out
  have closeZ : (z : ZMod b) + R ≠ c := by
    intro eq
    apply close
    dsimp [z, R] at eq
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add] at eq
    linear_combination eq
  have wz : InWindow N b R z := by dsimp [InWindow, z] at *; omega
  have wz' : InWindow N b R z' := by dsimp [InWindow, z'] at *; omega
  have eq := actual_pair_lower_private_entries S headF headRF bQ dvd room short growth
    Rc wz wz' sameZ offZ closeZ
  have endEq : ((i + c : ℕ) : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u =
      ((z + R : ℕ) : ℤ) := by dsimp [z, R]; omega
  have endEq' : ((j + c : ℕ) : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u =
      ((z' + R : ℕ) : ℤ) := by dsimp [z', R]; omega
  unfold actualPairLowerWeights
  dsimp only
  simp only [Nat.cast_add] at endEq endEq' ⊢
  rw [endEq, endEq']
  change (h.turn.board (H + c) S.reach).ent (z : ℕ) (z + R : ℕ) -
    (h.turn.board (H + c) S.reach).ent (z' : ℕ) (z' + R : ℕ) = 0
  rw [coincident_board_entryAt S, coincident_board_entryAt S, eq, sub_self]

/-- The lower arm on the real pair is the two physical moving-weight
differences times their measured shifted profiles, including K-axis padding. -/
theorem actual_pair_lower_arm_expression {F B : Diagram} {N H Q b c d i j t u : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (bQ : b ≤ Q)
    (room : 2 * Q + 3 * b + c ≤ N)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (uH : u < H) (tfit : H + t < b)
    (per : Function.Periodic (Fu u) (i : ZMod b)) :
    actualPairArmDifference S i j t u =
      (coincidentShiftedProfile Fu H u ((t : ZMod b) + H - u) -
        coincidentShiftedProfile Fu H u t) * (actualPairLowerWeights S i j t u).1 +
      coincidentShiftedProfile Fu H u t * (actualPairLowerWeights S i j t u).2 := by
  let D := h.turn.board (H + c) S.reach
  let τ : ZMod b := t
  have tv : τ.val = t := ZMod.val_natCast_of_lt (by omega)
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have ub : u < b := by omega
  have A := coincident_fitted_physical_arm S ub (i := i + t) (by have := wi.1; omega)
    (by omega) (by have := wi.2; omega) (by have := wi.2; omega) (fun eq => by omega)
  have A' := coincident_fitted_physical_arm S ub (i := j + t) (by have := wj.1; omega)
    (by omega) (by have := wj.2; omega) (by have := wj.2; omega) (fun eq => by omega)
  have rowClass : ((i + t : ℕ) : ZMod b) = (i : ZMod b) + t := by simp
  have rowClass' : ((j + t : ℕ) : ZMod b) = (i : ZMod b) + t := by simp [same]
  rw [rowClass] at A
  rw [rowClass'] at A'
  have reflected : ∀ q, H < q → q + c + b ≤ N →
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
  have B := reflected i (by have := wi.1; omega) wi.2
  have B' := reflected j (by have := wj.1; omega) wj.2
  rw [← same] at B'
  have K := low_endpoint_fixed_lower_read S bQ room τ uH (by rw [tv]; exact tfit)
  rw [tv] at K
  have aZero := (shifted_lower_zero_at_period S uH (i : ZMod b) per).2
  have move : Fu u ((i : ZMod b) + t) = Fu u t := by simpa only [add_comm] using per t
  have source : coincidentShiftedProfile Fu H u ((t : ZMod b) + H - u) = Fu u t := by
    unfold coincidentShiftedProfile
    congr 1
    ring
  unfold actualPairArmDifference Board.armsZ actualPairLowerWeights
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  rw [A, A', B, B', K, aZero, neg_zero, move, source]
  simp only [Nat.cast_add]
  ring

/-- All lower grades are paid on the actual pair when the shifted second-arm
roots genuinely remain in private windows. At the omitted closing the measured
multiplier is zero, so the missing entry is never read. -/
theorem actual_pair_lower_sum_zero {F B : Diagram} {N H Q b c d L i j t : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (wiT : InWindow N b c (i + t)) (wjT : InWindow N b c (j + t))
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (out : (i : ZMod b) + t ≠ 0)
    (Hc : H ≤ c) (tfit : H + t < b) (delay : H ≤ delayAt Fu (i : ZMod b)) :
    ∑ u ∈ range H, actualPairArmDifference S i j t u = 0 := by
  have Hle : H ≤ b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have periods : ∀ u < H, Function.Periodic (Fu u) (i : ZMod b) := (le_delayAt Hle).1 delay
  apply Finset.sum_eq_zero
  intro u hu
  have uH := Finset.mem_range.mp hu
  have per := periods u uH
  have eq := actual_pair_lower_arm_expression S bQ room wi wj same uH tfit per
  have first := actual_pair_lower_first_weight_zero S headF headRF bQ dvd room short growth
    HL Lb wi wj same off ha uH Hc (t := t)
  rw [first, mul_zero, zero_add] at eq
  by_cases close : (i : ZMod b) + t + u - H = 0
  · have zero := coincident_lower_zero_class S uH
    have negPeriod := per.neg 0
    have negZero : Fu u (-(i : ZMod b)) = 0 := by simpa only [zero_add, zero] using negPeriod
    have arg : (t : ZMod b) + u - H = -(i : ZMod b) := by linear_combination close
    have mult : coincidentShiftedProfile Fu H u (t : ZMod b) = 0 := by
      unfold coincidentShiftedProfile
      rw [arg, negZero]
    rw [mult, zero_mul] at eq
    exact eq
  · have second := actual_pair_lower_second_weight_zero S headF headRF bQ dvd room short growth
      wiT wjT same out uH Hc close
    rw [second, mul_zero] at eq
    exact eq

/-- The full actual ordered row is paid for a genuinely fitted shifted pair.
No comparison of corner differences at different physical pairs is used. -/
theorem actual_pair_paid_row {F B : Diagram} {N H Q b c d L i j t : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (wiT : InWindow N b c (i + t)) (wjT : InWindow N b c (j + t))
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (out : (i : ZMod b) + t ≠ 0)
    (Hc : H ≤ c) (t0 : 0 < t) (tfit : H + t < b)
    (delay : H ≤ delayAt Fu (i : ZMod b)) :
    actualPairArrival h c i j 0 * (Fu H ((i : ZMod b) + t) - Fu H t) +
      (Fu H i + Fu H t) * actualPairArrival h c i j t = 0 := by
  have low := actual_pair_lower_sum_zero S headF headRF bQ dvd room short growth
    HL Lb wi wj wiT wjT same off ha out Hc tfit delay
  have row := actual_pair_ordered_only_lower S H0 headF headRF bQ dvd room short growth
    HL Lb wi wj same off ha out Hc t0 tfit
  rw [low, add_zero] at row
  exact row

/-- The exact first shift whose moving root cannot use the shifted-window
comparison. This is an endpoint restriction, not a zero or relocation claim. -/
theorem actual_pair_arrival_fit_interval {N b c i j t : ℕ}
    (wi : InWindow N b c i) (wj : InWindow N b c j) (ij : i ≤ j) :
    (InWindow N b c (i + t) ∧ InWindow N b c (j + t)) ↔
      t ≤ N - (j + c + b) :=
  (actual_pair_terminal_window_cutoff wi wj ij).1

/-- The arriving physical difference at phase x, anchored to the actual
chosen pair; cyclic wrap changes the actual shifted roots, not the pair. -/
noncomputable def actualPairAnchoredArrival {F B : Diagram} {N : ℕ}
    (h : Coequal F B N) (b c i j : ℕ) (a x : ZMod b) : HField :=
  actualPairArrival h c i j (x - a).val

/-- With the indicated real terminal margins, every representative shift
still has both actual private windows. -/
theorem actual_pair_all_shifted_windows {N b c i j : ℕ} [NeZero b]
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (mi : i + c + b + (b - 1) ≤ N) (mj : j + c + b + (b - 1) ≤ N) (x : ZMod b) :
    InWindow N b c (i + x.val) ∧ InWindow N b c (j + x.val) := by
  have xlt := ZMod.val_lt x
  dsimp [InWindow] at *
  omega

/-- The all-representatives margin is exact: the last representative `b-1`
tests necessity, without assigning any value to its physical corner. -/
theorem actual_pair_all_shifted_windows_iff {N b c i j : ℕ} [NeZero b]
    (wi : InWindow N b c i) (wj : InWindow N b c j) :
    (∀ x : ZMod b, InWindow N b c (i + x.val) ∧ InWindow N b c (j + x.val)) ↔
      i + c + b + (b - 1) ≤ N ∧ j + c + b + (b - 1) ≤ N := by
  constructor
  · intro all
    have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
    let x : ZMod b := ((b - 1 : ℕ) : ZMod b)
    have val : x.val = b - 1 := ZMod.val_natCast_of_lt (by omega)
    have fits := all x
    rw [val] at fits
    have hi := fits.1.2
    have hj := fits.2.2
    omega
  · rintro ⟨mi, mj⟩ x
    exact actual_pair_all_shifted_windows wi wj mi mj x

/-- A complete coset of the actual pair is paid whenever every one of its
representatives has the real grade fit and neither arriving window is lost.
The zero and opposite phases are handled by reflection, not by fictitious
grid samples. -/
theorem actual_pair_fitted_coset_comparison {F B : Diagram} {N H Q b c d L i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b) (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (mi : i + c + b + (b - 1) ≤ N) (mj : j + c + b + (b - 1) ≤ N)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j)
    (Hc : H ≤ c) (delay : H ≤ delayAt Fu (i : ZMod b))
    (r : ZMod b) (cosetFit : ∀ t : ZMod b, t - r ∈ Slab.H b L → H + t.val < b) :
    ∀ t : ZMod b, t - r ∈ Slab.H b L → Fu H ((i : ZMod b) + t) = Fu H t := by
  let a : ZMod b := i
  let Δ : ZMod b → HField := actualPairAnchoredArrival h b c i j a
  let C : Set (ZMod b) := {t | t - r ∈ Slab.H b L}
  have stable : ∀ t ∈ C, a + t ∈ C := by
    intro t ht
    change t - r ∈ Slab.H b L at ht
    change a + t - r ∈ Slab.H b L
    have sum := (Slab.H b L).add_mem ha ht
    convert sum using 1
    abel
  have aZero := (actual_pair_changed_corner_zero S H0 headF headRF headB headRB bQ dvd room
    shortF shortRB growth wi wj same off changed).2
  have zero := coincident_profile_zero_class S
  have Hb : H < b := by
    have step := S.step
    have db := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) S.dvd
    omega
  have refl (x : ZMod b) : Fu H (-x) = -Fu H x := by
    simpa only [sub_self, zero_sub] using S.reflect H Hb x
  have changing : Fu H a = 0 := aZero
  have w0 : actualPairArrival h c i j 0 ≠ 0 := by
    simpa only [actualPairArrival, Nat.add_zero, sub_ne_zero] using changed
  have anchor : Δ a = actualPairArrival h c i j 0 := by
    simp only [Δ, actualPairAnchoredArrival, sub_self, ZMod.val_zero]
  have corner : ∀ x ∈ C, Δ x ≠ 0 → Fu H x = 0 := by
    intro x hx nz
    by_cases x0 : x = 0
    · simpa only [x0] using zero
    let k : ZMod b := x - a
    have windows := actual_pair_all_shifted_windows wi wj mi mj k
    have out : (i : ZMod b) + k.val ≠ 0 := by
      have e : (i : ZMod b) + (k.val : ZMod b) = x := by
        dsimp [k, a]
        simp only [ZMod.natCast_zmod_val]
        abel
      rw [e]
      exact x0
    have ne : actualPairArrival h c i j k.val ≠ 0 := nz
    have z := actual_pair_arrival_forces_zero S H0 headF headRF headB headRB bQ dvd room
      shortF shortRB growth windows.1 windows.2 same out ne
    have eq : (i : ZMod b) + (k.val : ZMod b) = x := by
      dsimp [k, a]
      simp only [ZMod.natCast_zmod_val]
      abel
    rwa [eq] at z
  have eqn : ∀ t ∈ C, actualPairArrival h c i j 0 * (Fu H (a + t) - Fu H t) +
      (Fu H a + Fu H t) * Δ (a + t) = 0 := by
    intro t ht
    by_cases t0 : t = 0
    · simp only [t0, add_zero, zero, changing, sub_zero, zero_mul, mul_zero, add_zero]
    by_cases out : a + t = 0
    · have tEq : t = -a := by linear_combination out
      rw [out, zero, tEq, refl, changing]
      ring
    have pos : 0 < t.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr t0)
    have fit := cosetFit t ht
    have windows := actual_pair_all_shifted_windows wi wj mi mj t
    have out' : (i : ZMod b) + (t.val : ZMod b) ≠ 0 := by
      simpa only [ZMod.natCast_zmod_val] using out
    have row := actual_pair_paid_row S H0 headF headRF bQ dvd room shortF growth
      HL Lb wi wj windows.1 windows.2 same off ha out' Hc pos fit delay
    have shift : a + t - a = t := by abel
    change actualPairArrival h c i j 0 * (Fu H (a + (t.val : ZMod b)) - Fu H t.val) +
      (Fu H a + Fu H t.val) * actualPairArrival h c i j t.val = 0 at row
    simpa only [ZMod.natCast_zmod_val, Δ, actualPairAnchoredArrival, shift] using row
  have result := coincident_finite_invariant_set C stable (Fu H) Δ w0 changing corner eqn
  intro t ht
  exact result t ht

/-- If no arriving private window is lost, a delay-H discrepancy at the
actual changed pair is impossible in the branch `0<H≤c`. -/
theorem actual_pair_fitted_delay_ne_height {F B : Diagram} {N H Q b c d i j : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (mi : i + c + b + (b - 1) ≤ N) (mj : j + c + b + (b - 1) ≤ N)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (changed : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j)
    (Hc : H ≤ c) : delayAt Fu (i : ZMod b) ≠ H := by
  intro delay
  let a : ZMod b := i
  change delayAt Fu a = H at delay
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have Hb : H < b := by omega
  obtain ⟨L, Lb, dL, HL, LP, exactGroup, member⟩ :=
    exists_exact_earlier_period_generator S H0
  have ha : a ∈ Slab.H b L := (member a).1 (by rw [delay])
  have L0 : 0 < L := Nat.pos_of_dvd_of_pos Lb b0
  have d_le := Nat.le_of_dvd L0 dL
  have wide : 2 * H < L := by omega
  have period : Function.Periodic (Fu H) a := by
    intro r
    by_cases high : L ≤ r.val % L + H
    · have outside : r ∉ Slab.H b L := by
        intro hr
        have div : L ∣ r.val := (Slab.mem_H_nat (b := b) Lb r.val).1 (by
          simpa only [ZMod.natCast_zmod_val] using hr)
        have rem := Nat.mod_eq_zero_of_dvd div
        omega
      obtain ⟨out', low⟩ := reflected_high_endpoint_remainder Lb a r ha outside high
      let s : ZMod b := -a - r
      have fits : ∀ t : ZMod b, t - s ∈ Slab.H b L → H + t.val < b := by
        intro t ht
        exact low_endpoint_coset_fits Lb wide s t low ht
      have comparison := actual_pair_fitted_coset_comparison S H0 headF headRF headB headRB
        bQ dvd room shortF shortRB growth HL Lb wi wj mi mj same off ha changed Hc
        (by rw [delay]) s fits s (by simpa only [sub_self] using (Slab.H b L).zero_mem)
      have refl (x : ZMod b) : Fu H (-x) = -Fu H x := by
        simpa only [sub_self, zero_sub] using S.reflect H Hb x
      have e1 : a + s = -r := by dsimp [s]; abel
      have e2 : s = -(a + r) := by dsimp [s]; abel
      rw [e1, e2, refl, refl] at comparison
      have eq : Fu H (a + r) = Fu H r := neg_injective comparison.symm
      simpa only [add_comm] using eq
    · have fitCoset : ∀ t : ZMod b, t - r ∈ Slab.H b L → H + t.val < b := by
        intro t ht
        by_cases low : r.val % L ≤ H
        · exact low_endpoint_coset_fits Lb wide r t low ht
        · have lo : H < r.val % L := by omega
          have hi : r.val % L + H < L := by omega
          exact (coincident_middle_coset_fits H0 HL Lb r t lo hi ht).2
      have eq := actual_pair_fitted_coset_comparison S H0 headF headRF headB headRB
        bQ dvd room shortF shortRB growth HL Lb wi wj mi mj same off ha changed Hc
        (by rw [delay]) r fitCoset r
          (by simpa only [sub_self] using (Slab.H b L).zero_mem)
      simpa only [add_comm] using eq
  have earlier : ∀ u < H, Function.Periodic (Fu u) a := (le_delayAt Hb.le).1 (by rw [delay])
  have all : ∀ u < H + 1, Function.Periodic (Fu u) a := by
    intro u hu
    rcases lt_or_eq_of_le (by omega : u ≤ H) with lt | eq
    · exact earlier u lt
    · simpa only [eq] using period
  have larger : H + 1 ≤ delayAt Fu a := (le_delayAt (by omega)).2 all
  omega

end SkewExistenceAyb.Offsets
