/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Columns.PrivateLevels

/-!
# The level argument of `lem:two-cuts` at positive remainder with blank zero level

`shields-2026-skew-existence-ayb.tex`, proof of `lem:two-cuts`, the case `c > 0`, `B_0 = 0`: from
`eq:cut-difference` the differences `D` of the individual entries vanish.  The identities are
hypotheses here (`RemainderCutData`); **they are not derived from two words**, and
`lem:two-cuts` is not proved.

**Differs from the paper's route.**  The increments of `B` by an active start are shown to vanish
away from `0` and its negative, and the increment at `c - x` alone gives the contradiction.
-/

namespace SkewExistenceAyb.Wide

open Function

variable {K : Type*} [Field K] [CharZero K]

/-- The data of `eq:cut-difference` at `c > 0` with `B_0 = 0`: `B` is a cycle of least period `b`
with `B (c - i) = -B i`; `D` lives on the private positions of `(0, R)`, is symmetric under the
turn `x ↦ R - x`, and satisfies both identities.  `T` is the reach and `R = N - b - T` with
`N ≡ c` modulo `b`. -/
structure RemainderCutData (b c T R : ℕ) (B : ZMod b → K) (D : ℕ → K) : Prop where
  least : ∀ p, Periodic B p → p = 0
  refl : ∀ i, B (c - i) = -B i
  blank : B 0 = 0
  phase : (c : ZMod b) ≠ 0
  long : 3 * b ≤ R
  turnR : (R : ZMod b) = c - T
  support : ∀ x : ℕ, D x ≠ 0 → 0 < x ∧ x < R ∧ (x : ZMod b) ≠ 0 ∧ (x : ZMod b) + T ≠ c
  turn : ∀ x : ℕ, D x ≠ 0 → D (R - x) ≠ 0
  diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * D x = 0
  step : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h → h ≤ b →
    (h = b → 0 < T) → x + h < R → (x : ZMod b) + h ≠ 0 →
    (B ((x : ZMod b) + h) - B h) * D x + (B ((x : ZMod b) + T) + B h) * D (x + h) = 0

namespace RemainderCutData

variable {b c T R : ℕ} [NeZero b] {B : ZMod b → K} {D : ℕ → K}

omit [CharZero K] [NeZero b] in
/-- The second leading value at an active start. -/
theorem opposite (H : RemainderCutData b c T R B D) {x : ℕ} (hx : D x ≠ 0) :
    B ((x : ZMod b) + T) = -B x := by
  have := (mul_eq_zero.1 (H.diagonal x)).resolve_right hx
  linear_combination this

/-- The identity at a start with a step on the cycle. -/
theorem atStep (H : RemainderCutData b c T R B D) {x : ℕ} (hx : D x ≠ 0) (fit : x + b ≤ R)
    {q : ZMod b} (q0 : q ≠ 0) (qx : (x : ZMod b) + q ≠ 0) :
    (B (x + q) - B q) * D x + (B q - B x) * D (x + q.val) = 0 := by
  obtain ⟨x0, -, x1, x2⟩ := H.support x hx
  have qb := ZMod.val_lt q
  have qv : ((q.val : ℕ) : ZMod b) = q := ZMod.natCast_zmod_val q
  have qpos : 0 < q.val := Nat.pos_of_ne_zero fun e => q0 ((ZMod.val_eq_zero q).1 e)
  have key := H.step x q.val x0 x1 x2 qpos qb.le (fun e => absurd e qb.ne) (by omega)
    (by rwa [qv])
  rw [qv, H.opposite hx] at key
  linear_combination key

/-- **The level of an active start, with the residue `0` adjoined, is preserved by adding the
start.** -/
theorem level_add (H : RemainderCutData b c T R B D) {x : ℕ} (hx : D x ≠ 0) (fit : x + b ≤ R)
    {q : ZMod b} (hq : q = 0 ∨ B q = B x) : q + x = 0 ∨ B (q + x) = B x := by
  rcases eq_or_ne q 0 with rfl | q0
  · exact Or.inr (by rw [zero_add])
  have hq := hq.resolve_left q0
  by_cases e : q + (x : ZMod b) = 0
  · exact Or.inl e
  refine Or.inr ?_
  have key := H.atStep hx fit q0 (by rwa [add_comm])
  rw [hq, sub_self, zero_mul, add_zero, add_comm (x : ZMod b)] at key
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hx)

theorem level_nsmul (H : RemainderCutData b c T R B D) {x : ℕ} (hx : D x ≠ 0) (fit : x + b ≤ R)
    (n : ℕ) {q : ZMod b} (hq : q = 0 ∨ B q = B x) :
    q + n • (x : ZMod b) = 0 ∨ B (q + n • (x : ZMod b)) = B x := by
  induction n with
  | zero => rwa [zero_smul, add_zero]
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    exact H.level_add hx fit ih

theorem level_sub (H : RemainderCutData b c T R B D) {x : ℕ} (hx : D x ≠ 0) (fit : x + b ≤ R)
    {q : ZMod b} (hq : q + x = 0 ∨ B (q + x) = B x) : q = 0 ∨ B q = B x := by
  have e : q + (x : ZMod b) + (addOrderOf (x : ZMod b) - 1) • (x : ZMod b) = q := by
    rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel (addOrderOf_pos _),
      addOrderOf_nsmul_eq_zero, add_zero]
  have := H.level_nsmul hx fit (addOrderOf (x : ZMod b) - 1) hq
  rwa [e] at this

/-- Two active starts, the first below `b` and the second below `2 b`, have the same level. -/
theorem level_eq (H : RemainderCutData b c T R B D) {x y : ℕ} (hx : D x ≠ 0) (hy : D y ≠ 0)
    (xb : x < b) (yb : y < 2 * b) : B x = B y := by
  by_contra hne
  have long := H.long
  have fx : x + b ≤ R := by omega
  have fy : y + b ≤ R := by omega
  have px := (H.support x hx).2.2.1
  have py := (H.support y hy).2.2.1
  have sub : ∀ {w : ℕ}, D w ≠ 0 → w + b ≤ R → ∀ z : ZMod b,
      z ∈ AddSubgroup.zmultiples (w : ZMod b) → z = 0 ∨ B z = B w := by
    intro w hw fw z hz
    obtain ⟨n, rfl⟩ := AddSubmonoid.mem_multiples_iff z (w : ZMod b) |>.1
      ((isOfFinAddOrder_of_finite (w : ZMod b)).mem_multiples_iff_mem_zmultiples.2 hz)
    simpa using H.level_nsmul hw fw n (q := 0) (Or.inl rfl)
  have hco : (addOrderOf (x : ZMod b)).Coprime (addOrderOf (y : ZMod b)) := by
    refine Columns.coprime_addOrderOf_of_disjoint _ _ fun z mx my => ?_
    by_contra z0
    exact hne (((sub hx fx z mx).resolve_left z0).symm.trans ((sub hy fy z my).resolve_left z0))
  have hxy : B ((x : ZMod b) + y) ≠ B y := by
    intro e
    have := H.level_sub hy fy (q := (x : ZMod b)) (Or.inr e)
    exact hne (this.resolve_left px)
  have hyx : B ((x : ZMod b) + y) ≠ B x := by
    intro e
    have := H.level_sub hx fx (q := (y : ZMod b)) (Or.inr (by rwa [add_comm]))
    exact hne (this.resolve_left py).symm
  have z0 : (x : ZMod b) + y ≠ 0 := by
    intro e
    have m : (y : ZMod b) ∈ AddSubgroup.zmultiples (x : ZMod b) := by
      rw [eq_neg_of_add_eq_zero_right e]
      exact neg_mem (AddSubgroup.mem_zmultiples _)
    exact hne ((sub hx fx _ m).resolve_left py).symm
  -- the positive residue of `y`, taken as a step from `x`, gives an active start at the sum
  have key := H.atStep hx fx py z0
  have Dz : D (x + (y : ZMod b).val) ≠ 0 := fun e => by
    rw [e, mul_zero, add_zero] at key
    exact hx ((mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hxy))
  have rb := ZMod.val_lt (y : ZMod b)
  have cz : ((x + (y : ZMod b).val : ℕ) : ZMod b) = x + y := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  have fz : x + (y : ZMod b).val + b ≤ R := by omega
  have mem : (x : ZMod b) ∈ AddSubgroup.zmultiples ((x : ZMod b) + y) := by
    obtain ⟨j, hj⟩ := exists_nsmul_eq_self_of_coprime (x := (x : ZMod b))
      (n := addOrderOf (y : ZMod b)) hco.symm
    have e : addOrderOf (y : ZMod b) • (x : ZMod b)
        = addOrderOf (y : ZMod b) • ((x : ZMod b) + y) := by
      rw [nsmul_add, addOrderOf_nsmul_eq_zero, add_zero]
    have m : j • addOrderOf (y : ZMod b) • ((x : ZMod b) + y)
        ∈ AddSubgroup.zmultiples ((x : ZMod b) + y) :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _
    rwa [← e, hj] at m
  have := sub Dz fz (x : ZMod b) (by rwa [cz])
  rw [cz] at this
  exact hyx (this.resolve_left px).symm

/-- **No difference has a nonzero level.** -/
theorem level_blank (H : RemainderCutData b c T R B D) {x : ℕ} (hx : D x ≠ 0) : B x = 0 := by
  have long := H.long
  have b0 := NeZero.pos b
  have two : ∀ v : K, v = -v → v = 0 := fun v e => by
    have : (2 : K) * v = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  by_contra ne
  have T0 : 0 < T := Nat.pos_of_ne_zero fun e => ne (by
    have := H.opposite hx
    rw [e, Nat.cast_zero, add_zero] at this
    exact two _ this)
  -- a representative below `b`
  have down : ∀ x : ℕ, D x ≠ 0 → B x ≠ 0 → ∃ y, y < b ∧ D y ≠ 0 ∧ B y ≠ 0 := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx ne
      obtain ⟨x0, xR, x1, x2⟩ := H.support x hx
      rcases lt_trichotomy x b with lt | eq | gt
      · exact ⟨x, lt, hx, ne⟩
      · exact absurd (by rw [eq, ZMod.natCast_self]) x1
      have cast : ((x - b : ℕ) : ZMod b) = x := by
        rw [Nat.cast_sub gt.le, ZMod.natCast_self, sub_zero]
      have key := H.step (x - b) b (by omega) (by rwa [cast]) (by rwa [cast]) b0 le_rfl
        (fun _ => T0) (by omega) (by rwa [cast, ZMod.natCast_self, add_zero])
      rw [cast, ZMod.natCast_self, add_zero, H.blank, sub_zero, add_zero, H.opposite hx,
        show x - b + b = x by omega] at key
      have same : D (x - b) = D x := by
        have : B x * (D (x - b) - D x) = 0 := by linear_combination key
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ne)
      exact ih (x - b) (by omega) (same ▸ hx) (by rwa [cast])
  obtain ⟨y, yb, hy, ney⟩ := down x hx ne
  have fy : y + b ≤ R := by omega
  have py := (H.support y hy).2.2.1
  -- the increments of `B` by `y` vanish away from `0` and `-y`
  have inc : ∀ q : ZMod b, q ≠ 0 → q + y ≠ 0 → B (q + y) = B q := by
    intro q q0 qy
    by_cases e : B q = B y
    · exact e ▸ (H.level_add hy fy (Or.inr e)).resolve_left qy
    by_contra d
    have key := H.atStep hy fy q0 (by rwa [add_comm])
    rw [add_comm (y : ZMod b)] at key
    have Dz : D (y + q.val) ≠ 0 := fun z => by
      rw [z, mul_zero, add_zero] at key
      exact hy ((mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 d))
    have qb := ZMod.val_lt q
    have same := H.level_eq hy Dz yb (by omega)
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm] at same
    exact e ((H.level_sub hy fy (Or.inr same.symm)).resolve_left q0)
  have Bc : B c = 0 := by
    have := H.refl 0
    rwa [sub_zero, H.blank, neg_zero] at this
  have cy : (c : ZMod b) - y ≠ 0 := fun e => ney (by rw [← sub_eq_zero.1 e, Bc])
  have := inc ((c : ZMod b) - y) cy (by rw [sub_add_cancel]; exact H.phase)
  rw [sub_add_cancel, Bc, H.refl] at this
  exact ney (neg_eq_zero.1 this.symm)

/-- **No difference survives** (`lem:two-cuts`, the case `c > 0`, `B_0 = 0`). -/
theorem vanish (H : RemainderCutData b c T R B D) (x : ℕ) : D x = 0 := by
  have long := H.long
  by_contra hx
  -- turn to a start with room for one period
  obtain ⟨y, hy, fy⟩ : ∃ y, D y ≠ 0 ∧ y + b ≤ R := by
    obtain ⟨-, xR, -, -⟩ := H.support x hx
    by_cases c' : x + b ≤ R
    · exact ⟨x, hx, c'⟩
    · exact ⟨R - x, H.turn x hx, by omega⟩
  have py := (H.support y hy).2.2.1
  have level := H.level_blank hy
  -- the zero set is preserved by `y`
  have zero : ∀ q : ZMod b, B q = 0 → B (q + y) = 0 := by
    intro q hq
    have := H.level_add hy fy (q := q) (Or.inr (hq.trans level.symm))
    rcases this with e | e
    · rw [e, H.blank]
    · rw [e, level]
  have back : ∀ q : ZMod b, B (q + y) = 0 → B q = 0 := by
    intro q hq
    rcases H.level_sub hy fy (q := q) (Or.inr (hq.trans level.symm)) with e | e
    · rw [e, H.blank]
    · rw [e, level]
  have per : Periodic B (y : ZMod b) := by
    intro q
    by_cases hq : B q = 0
    · rw [zero q hq, hq]
    have q0 : q ≠ 0 := fun e => hq (by rw [e, H.blank])
    have qy : q + (y : ZMod b) ≠ 0 := fun e => hq (back q (by rw [e, H.blank]))
    by_contra d
    have key := H.atStep hy fy q0 (by rwa [add_comm])
    rw [add_comm (y : ZMod b)] at key
    have Dz : D (y + q.val) ≠ 0 := fun z => by
      rw [z, mul_zero, add_zero] at key
      exact hy ((mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 d))
    have lz := H.level_blank Dz
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm] at lz
    exact hq (back q lz)
  exact py (H.least _ per)

end RemainderCutData

/-- The hypotheses are consistent: the list `(0, 0, 1, -1)` on `ℤ/4` with `c = 1`, and no
difference. -/
example : RemainderCutData 4 1 1 12 (fun i : ZMod 4 => ![(0 : ℚ), 0, 1, -1] i) (fun _ => 0) where
  least p hp := by
    have h0 := hp 0
    have h2 := hp 2
    have h3 := hp 3
    clear hp
    revert h0 h2 h3
    revert p
    decide
  refl i := by
    revert i
    decide
  blank := by decide
  phase := by decide
  long := by decide
  turnR := by decide
  support x h := absurd rfl h
  turn x h := absurd rfl h
  diagonal x := mul_zero _
  step x h _ _ _ _ _ _ _ _ := by simp

end SkewExistenceAyb.Wide
