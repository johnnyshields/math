/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Departures.NextPeriod

/-!
# Blanks, periods and averages on a cycle

Facts on cyclic lists used in the choice of reading of `sec:changes`: a list of period `n`
vanishing on an integer interval of length `n` vanishes; an odd nonzero list whose blank is
centered has period at least two more than the blank; and the averaging of the cyclic equation
over the lifts modulo a period.
-/

namespace SkewExistenceAyb.Changes

open Finset

variable {K : Type*} [Field K]

/-- The list `f` vanishes on the integer interval `[a, b]`. -/
def Blank {m : ℕ} (f : ZMod m → K) (a b : ℤ) : Prop :=
  ∀ x : ℤ, a ≤ x → x ≤ b → f x = 0

omit [Field K] in
/-- A list is determined at `x` by any interval of length equal to a period. -/
theorem exists_rep {m n : ℕ} [NeZero m] {f : ZMod m → K} (n0 : 0 < n)
    (per : Function.Periodic f (n : ZMod m)) (a : ℤ) (x : ZMod m) :
    ∃ y : ℤ, a ≤ y ∧ y ≤ a + n - 1 ∧ f y = f x := by
  have n0' : (0 : ℤ) < n := by exact_mod_cast n0
  have h0 := Int.emod_nonneg ((x.val : ℤ) - a) n0'.ne'
  have h1 := Int.emod_lt_of_pos ((x.val : ℤ) - a) n0'
  refine ⟨a + ((x.val : ℤ) - a) % n, by omega, by omega, ?_⟩
  have e : x = ((a + ((x.val : ℤ) - a) % n : ℤ) : ZMod m)
      + ((((x.val : ℤ) - a) / n : ℤ) : ZMod m) * (n : ZMod m) := by
    have z : (x.val : ℤ) = a + ((x.val : ℤ) - a) % n + ((x.val : ℤ) - a) / n * n := by
      have := Int.emod_add_ediv_mul ((x.val : ℤ) - a) n
      omega
    have := congrArg (fun t : ℤ => (t : ZMod m)) z
    simpa using this
  conv_rhs => rw [e]
  exact (per.int_mul _ _).symm

/-- A list of period `n` vanishing on `n` consecutive sites vanishes. -/
theorem eq_zero_of_blank {m n : ℕ} [NeZero m] {f : ZMod m → K} (n0 : 0 < n)
    (per : Function.Periodic f (n : ZMod m)) {a b : ℤ} (len : a + n - 1 ≤ b)
    (blank : Blank f a b) : f = 0 := by
  funext x
  obtain ⟨y, y0, y1, e⟩ := exists_rep n0 per a x
  rw [← e]
  exact blank y y0 (by omega)

/-- Divisibility in `ZMod m` by a divisor of `m` is divisibility of representatives. -/
theorem dvd_intCast_iff {m l : ℕ} (hl : l ∣ m) (z : ℤ) :
    (l : ZMod m) ∣ (z : ZMod m) ↔ (l : ℤ) ∣ z := by
  constructor
  · intro h
    have := map_dvd (ZMod.castHom hl (ZMod l)) h
    rw [map_natCast, map_intCast, ZMod.natCast_self, zero_dvd_iff] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z l).1 this
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ZMod m), by push_cast; ring⟩

/-- If a list has the step `n ∣ m` off the multiples of `n` and vanishes on `n` consecutive
sites, then it vanishes off the multiples of `n`. -/
theorem eq_zero_off_of_blank {m n : ℕ} [NeZero m] {f : ZMod m → K} (n0 : 0 < n)
    (per : ∀ x, ¬(n : ZMod m) ∣ x → f (x + n) = f x) {a b : ℤ} (len : a + n - 1 ≤ b)
    (blank : Blank f a b) : ∀ x, ¬(n : ZMod m) ∣ x → f x = 0 := by
  classical
  set g : ZMod m → K := fun x => if (n : ZMod m) ∣ x then 0 else f x with hg
  have pg : Function.Periodic g (n : ZMod m) := by
    intro x
    have iff : (n : ZMod m) ∣ x + n ↔ (n : ZMod m) ∣ x := dvd_add_left dvd_rfl
    simp only [hg, iff]
    split
    · rfl
    · next h => exact per x h
  have gz := eq_zero_of_blank n0 pg len (fun x x0 x1 => by
    simp only [hg]
    split
    · rfl
    · exact blank x x0 x1)
  intro x hx
  have := congrFun gz x
  simpa [hg, hx] using this

variable [CharZero K]

/-- A list odd about `c` vanishes at the site `x` with `c - x = x`. -/
theorem odd_self {m : ℕ} {f : ZMod m → K} {c : ZMod m} (odd : ∀ x, f (c - x) = -f x)
    {x : ZMod m} (hx : c - x = x) : f x = 0 := by
  have h := odd x
  rw [hx] at h
  have : (2 : K) * f x = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- **The two opposite levels.**  A nonzero list of period `n`, odd about `c`, with a blank
`[a, b]` centered at `c / 2`, has `n` at least two more than the length of the blank. -/
theorem period_ge_of_blank {m n : ℕ} [NeZero m] {f : ZMod m → K} (n0 : 0 < n)
    (per : Function.Periodic f (n : ZMod m)) {a b c : ℤ} (center : a + b = c) (_ab : a ≤ b + 1)
    (odd : ∀ x, f ((c : ZMod m) - x) = -f x) (blank : Blank f a b) (ne : f ≠ 0) :
    b - a + 3 ≤ n := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ne
  obtain ⟨y, y0, y1, e⟩ := exists_rep n0 per a x
  have fy : f y ≠ 0 := e ▸ hx
  have yb : b < y := by
    by_contra h
    exact fy (blank y y0 (by omega))
  have fz : f ((c - y + n : ℤ) : ZMod m) = -f y := by
    rw [show ((c - y + n : ℤ) : ZMod m) = ((c : ZMod m) - (y : ZMod m)) + (n : ZMod m) by
      push_cast; ring, per, odd]
  have zb : b < c - y + n := by
    by_contra h
    have := blank (c - y + n) (by omega) (by omega)
    rw [fz, neg_eq_zero] at this
    exact fy this
  have zy : c - y + n ≠ y := by
    intro h
    rw [h] at fz
    have : (2 : K) * f y = 0 := by linear_combination fz
    exact fy ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  omega

omit [CharZero K] in
/-- The average over the lifts of an odd list is odd about the same center. -/
theorem liftSum_odd {d h : ℕ} [NeZero d] (hd : h ∣ d) (B : ZMod d → K) {t : ZMod d}
    (odd : ∀ x, B (t - x) = -B x) (y : ZMod d) : liftSum h B (t - y) = -liftSum h B y := by
  have top : ((d / h : ℕ) : ZMod d) * h = 0 := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]
  have refl : ∀ a : ℕ, B (t - y + a * h) = -B (y - a * h) := fun a => by
    rw [← odd]
    congr 1
    ring
  have e : ∀ a ∈ range (d / h), B (y - a * h) = B (y + h + ((d / h - 1 - a : ℕ) : ZMod d) * h) := by
    intro a ha
    have la := mem_range.1 ha
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), sub_mul, sub_mul, top, Nat.cast_one,
      one_mul]
    ring
  have s : ∑ a ∈ range (d / h), B (y - a * h) = liftSum h B y := by
    rw [sum_congr rfl e, sum_range_reflect (fun a : ℕ => B (y + h + a * h)) (d / h)]
    exact liftSum_periodic hd B y
  rw [← s]
  unfold liftSum
  rw [sum_congr rfl fun a _ => refl a, sum_neg_distrib]

/-- **The averaged equation on the smaller cycle.**  If `F` has period `h` and the coefficient
equation with `B` holds on the triples of total `s`, then `F` and the sum of `B` over the lifts
descend to `ZMod h` and satisfy the equation on the triples of the image of `s`. -/
theorem descend_average {d h : ℕ} [NeZero d] [NeZero h] (hd : h ∣ d) (B F : ZMod d → K)
    (per : Function.Periodic F (h : ZMod d)) (s : ZMod d)
    (heq : ∀ i j k, i + j + k = s →
      F i * (B j + B k) + F j * (B k + B i) + F k * (B i + B j) = 0) :
    ∃ Bs Fs : ZMod h → K,
      (∀ y, Bs (ZMod.castHom hd (ZMod h) y) = liftSum h B y) ∧
      (∀ y, Fs (ZMod.castHom hd (ZMod h) y) = F y) ∧
      ∀ i j k, i + j + k = ZMod.castHom hd (ZMod h) s →
        Fs i * (Bs j + Bs k) + Fs j * (Bs k + Bs i) + Fs k * (Bs i + Bs j) = 0 := by
  set c := ZMod.castHom hd (ZMod h) with hc
  have cn : ∀ a : ℕ, c (a : ZMod d) = a := fun a => map_natCast c a
  have descend : ∀ G : ZMod d → K, Function.Periodic G (h : ZMod d) →
      ∀ y : ZMod d, G ((c y).val : ZMod d) = G y := by
    intro G pG y
    have e : y = ((c y).val : ZMod d) + (y.val / h : ℕ) * h := by
      have v : (c y).val = y.val % h := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        rw [cn, ZMod.val_natCast]
      rw [v, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
    conv_rhs => rw [e]
    exact ((pG.nat_mul (y.val / h)) _).symm
  set Fs : ZMod h → K := fun x => F (x.val : ZMod d) with hFs
  set Bs : ZMod h → K := fun x => liftSum h B (x.val : ZMod d) with hBs
  have fc : ∀ y : ZMod d, Fs (c y) = F y := fun y => descend F per y
  have bc : ∀ y : ZMod d, Bs (c y) = liftSum h B y := fun y =>
    descend _ (liftSum_periodic hd B) y
  have lift : ∀ x : ZMod h, c (x.val : ZMod d) = x := fun x => by
    rw [cn, ZMod.natCast_zmod_val]
  refine ⟨Bs, Fs, bc, fc, fun i j k hs => ?_⟩
  set i' : ZMod d := (i.val : ZMod d) with hi'
  set j' : ZMod d := (j.val : ZMod d) with hj'
  set k' : ZMod d := s - i' - j' with hk'
  have ck : c k' = k := by
    rw [hk', map_sub, map_sub, hi', hj', lift, lift, ← hs]
    ring
  have z := lift_identity hd B F s per heq i' j' k' (by rw [hk']; ring)
  rwa [← fc i', ← fc j', ← fc k', ← bc i', ← bc j', ← bc k', hi', hj', lift, lift, ck] at z

end SkewExistenceAyb.Changes
