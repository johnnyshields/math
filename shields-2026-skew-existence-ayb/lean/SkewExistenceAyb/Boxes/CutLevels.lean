/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The level argument of `lem:two-cuts` at remainder zero

The deduction from `eq:cut-difference` in the proof of `lem:two-cuts`, in the case `c = 0`: the
differences `D` of the individual entries vanish.  The identities themselves are hypotheses here
(`CutData`); **they are not derived**, and `lem:two-cuts` is not proved.
-/

namespace SkewExistenceAyb.Boxes

open Function

variable {K : Type*} [Field K] [CharZero K]

/-- The data of `eq:cut-difference` at `c = 0`: `B` is a cycle of least period `b`, odd about `0`;
`D` lives on the private positions of `[1, R)`, is symmetric under the turn `x ↦ R - x`, and
satisfies both identities.  `T` is the reach and `R = N - b - T` with `b ∣ N`. -/
structure CutData (b T R : ℕ) (B : ZMod b → K) (D : ℕ → K) : Prop where
  least : ∀ p, Periodic B p → p = 0
  odd : ∀ i, B (-i) = -B i
  long : 2 * b < R
  turnR : (R : ZMod b) = -T
  support : ∀ x : ℕ, D x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ 0
  turn : ∀ x : ℕ, D x ≠ 0 → D (R - x) ≠ 0
  diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * D x = 0
  step : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ 0 → 0 < h → h < b → x + h < R →
    (x : ZMod b) + h ≠ 0 →
    (B ((x : ZMod b) + h) - B h) * D x + (B ((x : ZMod b) + T) + B h) * D (x + h) = 0

/-- **No difference survives** (`lem:two-cuts`, the case `c = 0`). -/
theorem cut_differences_vanish {b T R : ℕ} [NeZero b] {B : ZMod b → K} {D : ℕ → K}
    (H : CutData b T R B D) : ∀ x, D x = 0 := by
  have long := H.long
  have b0 := NeZero.pos b
  have two : ∀ v : K, v = -v → v = 0 := fun v e => by
    have : (2 : K) * v = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have B0 : B 0 = 0 := two _ (by simpa using H.odd 0)
  have level : ∀ x, D x ≠ 0 → B ((x : ZMod b) + T) = -B x := fun x hx => by
    have := (mul_eq_zero.1 (H.diagonal x)).resolve_right hx
    linear_combination this
  -- a translation which preserves a set containing it, but not zero, is impossible
  have closed : ∀ (S : ZMod b → Prop) (t : ZMod b), (∀ j, S j → S (j + t)) → S t → S 0 := by
    intro S t h st
    have it : ∀ m : ℕ, S (t + m • t) := by
      intro m
      induction m with
      | zero => simpa using st
      | succ m ih =>
        rw [succ_nsmul, ← add_assoc]
        exact h _ ih
    have e : t + (addOrderOf t - 1) • t = 0 := by
      rw [← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos t), addOrderOf_nsmul_eq_zero]
    exact e ▸ it _
  -- turn so that `2 x ≤ R`
  have turned : ∀ x, D x ≠ 0 → ∃ y, D y ≠ 0 ∧ 2 * y ≤ R ∧ B y = B x := by
    intro x hx
    obtain ⟨x0, xR, -, -⟩ := H.support x hx
    by_cases c : 2 * x ≤ R
    · exact ⟨x, hx, c, rfl⟩
    refine ⟨R - x, H.turn x hx, by omega, ?_⟩
    have e : ((R - x : ℕ) : ZMod b) = -((x : ZMod b) + T) := by
      rw [Nat.cast_sub xR.le, H.turnR]; ring
    rw [e, H.odd, level x hx, neg_neg]
  -- an active position of nonzero level is impossible
  have nonzero : ∀ x, D x ≠ 0 → B x = 0 := by
    intro x hx
    by_contra ne
    obtain ⟨y, hy, yR, By'⟩ := turned x hx
    have vy : B y ≠ 0 := by rwa [By']
    obtain ⟨y0, -, y1, y2⟩ := H.support y hy
    have inv : ∀ j : ZMod b, B j = B y → B (j + y) = B y := by
      intro j hj
      have j0 : j ≠ 0 := fun e => vy (by rw [← hj, e, B0])
      have jv : 0 < j.val := Nat.pos_of_ne_zero fun e => j0 ((ZMod.val_eq_zero j).1 e)
      have jb := ZMod.val_lt j
      have land : (y : ZMod b) + j ≠ 0 := fun e => by
        have : j = -(y : ZMod b) := eq_neg_of_add_eq_zero_right e
        rw [this, H.odd] at hj
        exact vy (two _ hj.symm)
      have eq := H.step y j.val y0 y1 y2 jv jb (by omega) (by rwa [ZMod.natCast_zmod_val])
      rw [ZMod.natCast_zmod_val, level y hy, hj, neg_add_cancel, zero_mul, add_zero] at eq
      rw [add_comm]
      exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_right hy)
    have := closed (fun j => B j = B y) y inv rfl
    exact vy (by rw [← this, B0])
  intro x
  by_contra hx
  have Bx := nonzero x hx
  have BxT : B ((x : ZMod b) + T) = 0 := by rw [level x hx, Bx, neg_zero]
  obtain ⟨y, hy, yR, By'⟩ := turned x hx
  have By0 : B y = 0 := By'.trans Bx
  have ByT : B ((y : ZMod b) + T) = 0 := by rw [level y hy, By0, neg_zero]
  obtain ⟨y0, -, y1, y2⟩ := H.support y hy
  have steps : ∀ j : ZMod b, j ≠ 0 → (y : ZMod b) + j ≠ 0 →
      (B (y + j) - B j) * D y + B j * D (y + j.val) = 0 := by
    intro j j0 land
    have jv : 0 < j.val := Nat.pos_of_ne_zero fun e => j0 ((ZMod.val_eq_zero j).1 e)
    have jb := ZMod.val_lt j
    have eq := H.step y j.val y0 y1 y2 jv jb (by omega) (by rwa [ZMod.natCast_zmod_val])
    rwa [ZMod.natCast_zmod_val, ByT, zero_add] at eq
  -- the zero set is invariant
  have zfwd : ∀ j : ZMod b, B j = 0 → B (j + y) = 0 := by
    intro j hj
    by_cases j0 : j = 0
    · rw [j0, zero_add, By0]
    by_cases land : (y : ZMod b) + j = 0
    · rw [add_comm, land, B0]
    have eq := steps j j0 land
    rw [hj, sub_zero, zero_mul, add_zero] at eq
    rw [add_comm]
    exact (mul_eq_zero.1 eq).resolve_right hy
  have zbwd : ∀ j : ZMod b, B (j + y) = 0 → B j = 0 := by
    intro j hj
    have it : ∀ m : ℕ, B (j + y + m • (y : ZMod b)) = 0 := by
      intro m
      induction m with
      | zero => simpa using hj
      | succ m ih =>
        rw [succ_nsmul, ← add_assoc]
        exact zfwd _ ih
    have e : j + y + (addOrderOf (y : ZMod b) - 1) • (y : ZMod b) = j := by
      rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos _),
        addOrderOf_nsmul_eq_zero, add_zero]
    exact e ▸ it _
  -- hence every level is invariant, against the least period
  refine y1 (H.least y fun j => ?_)
  by_cases hj : B j = 0
  · rw [zfwd j hj, hj]
  have j0 : j ≠ 0 := fun e => hj (by rw [e, B0])
  have nz : B (j + y) ≠ 0 := fun e => hj (zbwd j e)
  have land : (y : ZMod b) + j ≠ 0 := fun e => nz (by rw [add_comm, e, B0])
  have eq := steps j j0 land
  have dead : D (y + j.val) = 0 := by
    by_contra d
    have := nonzero _ d
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm] at this
    exact nz this
  rw [dead, mul_zero, add_zero, add_comm] at eq
  exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_right hy)

/-- The data of `CutData` with a nonzero cycle are consistent. -/
theorem cutData_satisfiable :
    ∃ (B : ZMod 3 → ℚ), B ≠ 0 ∧ CutData 3 0 9 B (fun _ => 0) := by
  set z : ZMod 3 → ℤ := fun i => if i = 1 then 1 else if i = 2 then -1 else 0 with hz
  refine ⟨fun i => z i, fun c => ?_, ?_⟩
  · have := congrFun c 1
    have e : z 1 = 1 := by decide
    rw [e] at this
    exact one_ne_zero this
  refine
    { least := fun p hp => ?_
      odd := fun i => ?_
      long := by omega
      turnR := by decide
      support := fun _ h => absurd rfl h
      turn := fun _ h => absurd rfl h
      diagonal := fun _ => mul_zero _
      step := fun _ _ _ _ _ _ _ _ _ => by simp }
  · have k : ∀ p : ZMod 3, (∀ y, z (y + p) = z y) → p = 0 := by decide
    exact k p fun y => Int.cast_injective (α := ℚ) (hp y)
  · have k : ∀ i : ZMod 3, z (-i) = -z i := by decide
    simp only [k, Int.cast_neg]

end SkewExistenceAyb.Boxes
