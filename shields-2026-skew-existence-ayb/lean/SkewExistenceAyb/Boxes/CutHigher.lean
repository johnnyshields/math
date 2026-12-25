/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.CutRows

/-!
# The terms of positive grade of `lem:two-cuts`

In `eq:padded-arms` on the lower comparison, the terms of grade `u` with `0 < u < b - T` agree at
the two starts (`higher_term`, and `initial_term` at the start `-T`), from the measured lists,
skewness, the differences of larger reach and the two cuts: the mixed moving intervals have zero
multiplier, the private ones translate, and the clipped ones translate across a cut.

The terms of grade `u ≥ b - T` agree when a strict individual entry of reach at least `b` with a
private endpoint vanishes (`LargeZero`).  `lower_differences_vanish_of_largeZero` then needs only
that and compensated idempotence.
-/

namespace SkewExistenceAyb.Boxes

open Finset Function SkewExistenceAyb SkewGluing SkewRestorationClock.Words
  SkewExistenceAyb.Placements

/-- The two cuts, on the board: no individual entry crosses the cut before `A` or after `C`. -/
structure BoardCuts (Bd : Board HField) (b A C : ℕ) : Prop where
  bA : b ≤ A
  AN : A + b ≤ Bd.l
  bC : b ≤ C
  CN : C + b ≤ Bd.l
  dA : b ∣ A
  dC : b ∣ Bd.l - C
  zA : ∀ x y : ℕ, x < A → A ≤ y → y ≤ Bd.l → Bd.ent x y = 0
  zC : ∀ x y : ℕ, x ≤ C → C < y → y ≤ Bd.l → Bd.ent x y = 0

/-- The differences of every reach strictly between `T` and `b` vanish. -/
def Above (Bd : Board HField) (b c T : ℕ) : Prop :=
  ∀ T', T < T' → T' < b → ∀ x, cutDiff Bd b c T' x = 0

variable {Bd : Board HField} {b c T A C : ℕ} {B : ZMod b → HField}

theorem ent_neg {x y : ℤ} (hx : x < 0) : Bd.ent x y = 0 := by
  unfold Board.ent cint
  exact ite_eq_right fun h => absurd h.1 (not_le.2 hx)

theorem ent_past {x y : ℤ} (hy : (Bd.l : ℤ) < y) : Bd.ent x y = 0 := by
  unfold Board.ent cint
  exact ite_eq_right fun h => by omega

/-- A private interval of larger reach translates by the period. -/
theorem ent_translate (ih : Above Bd b c T) {r : ℕ} (Tr : T < r) (rb : r < b) {z : ℕ}
    (z0 : 0 < z) (z1 : (z : ZMod b) ≠ 0) (z2 : (z : ZMod b) + r ≠ c) (k : ℕ)
    (fit : z + k * b + r < Bd.l) :
    Bd.ent z (z + r : ℕ) = Bd.ent (z + k * b : ℕ) (z + k * b + r : ℕ) := by
  induction k with
  | zero => simp
  | succ k hk =>
    have e : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
    rw [hk (by omega)]
    have cz : ((z + k * b : ℕ) : ZMod b) = z := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have d := ih r Tr rb (z + k * b)
    rw [cutDiff, ite_eq_left ⟨by omega, by omega, by rwa [cz], by rwa [cz]⟩, sub_eq_zero] at d
    rw [d, show z + (k + 1) * b = z + k * b + b by omega, Nat.cast_add (z + k * b) b]

/-- The measured lists, translated by several periods. -/
theorem arm_period (L : LowerFacts Bd b c B) {v i : ℕ} (v0 : 0 < v) (vb : v < b) (vi : v ≤ i)
    (ex : 0 < c → v = b - c → ¬b ∣ i) (k : ℕ) (fit : i + k * b ≤ Bd.l) :
    Bd.arm v (i + k * b) = Bd.arm v i := by
  induction k with
  | zero => simp
  | succ k hk =>
    have e : (k + 1) * b = k * b + b := by rw [Nat.add_mul, one_mul]
    rw [show i + (k + 1) * b = i + k * b + b by omega,
      L.arms v v0 vb (i + k * b) (by omega) (by omega) (fun p q d => ex p q ?_), hk (by omega)]
    exact (Nat.dvd_add_left (dvd_mul_left b k)).1 d

/-- The multiplier of a mixed moving interval vanishes. -/
theorem mixed_zero (L : LowerFacts Bd b c B) {u h y : ℕ} (u0 : 0 < u) (ub : u < b)
    (le : u + h ≤ y) (yl : y ≤ Bd.l) (eq : (y : ZMod b) = u + h) (nd : (y : ZMod b) ≠ 0) :
    Bd.arm u y + Bd.arm u (Bd.l - h) = 0 := by
  have nd' : ¬b ∣ u + h := fun d => nd (by
    rw [eq, ← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ b).2 d)
  have dv : b ∣ y - (u + h) := by
    refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
    rw [Nat.cast_sub le, Nat.cast_add, eq, sub_self]
  obtain ⟨k, hk⟩ := dv
  have per := arm_period L u0 ub (i := u + h) (by omega) (fun _ _ => nd') k
    (by rw [mul_comm]; omega)
  rw [show u + h + k * b = y by rw [mul_comm]; omega] at per
  have sk := Bd.arm_skew (u := u) (i := Bd.l - h) (j := u + h) (by rw [L.zero]; omega)
  rw [per, sk]
  ring

/-- **The terms of grade `0 < u < b - T` agree** at the starts `x` and `x + b`. -/
theorem higher_term (L : LowerFacts Bd b c B) (K : BoardCuts Bd b A C) (cb : c < b)
    (ih : Above Bd b c T) {x h u : ℕ} (x0 : 0 < x) (_ : (x : ZMod b) ≠ 0)
    (x2 : (x : ZMod b) + T ≠ c) (h0 : 0 < h) (hb : h ≤ b) (fit : x + h + b + T < Bd.l)
    (land : (x : ZMod b) + h ≠ 0) (u0 : 0 < u) (uT : u + T < b) :
    Bd.armsZ (x : ℕ) T h (x + h) (x + T) u
      = Bd.armsZ (x + b : ℕ) T h (x + b + h) (x + b + T) u := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have ub : u < b := by omega
  have xb : ((x + b : ℕ) : ZMod b) = x := by rw [Nat.cast_add, self, add_zero]
  have lc : (Bd.l : ZMod b) = c := L.span
  have nd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
    ne ((ZMod.natCast_eq_zero_iff i b).2 d)
  have dI : ((x + h : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add]
  -- the first moving family
  have one' : (Bd.arm u (x + h) + Bd.arm u (Bd.l - h)) * Bd.ent ((x : ℤ) - u) (x + T : ℕ)
      = (Bd.arm u (x + b + h) + Bd.arm u (Bd.l - h))
        * Bd.ent (((x + b : ℕ) : ℤ) - u) (x + b + T : ℕ) := by
    rcases lt_or_ge x u with xu | ux
    · rw [ent_neg (by omega : (x : ℤ) - u < 0)]
      have zc : ((x + b - u : ℕ) : ZMod b) ≠ 0 := by
        intro e
        rw [show x + b - u = b - (u - x) by omega] at e
        have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ b).1 e) (by omega)
        omega
      obtain ⟨m, hm⟩ := K.dA
      have m0 : 0 < m := by
        refine Nat.pos_of_ne_zero fun e => ?_
        have := K.bA
        rw [e, mul_zero] at hm
        omega
      have Am : (m - 1) * b + b = A := by
        rw [Nat.sub_one_mul, hm, mul_comm b m]
        have := Nat.le_mul_of_pos_left b m0
        omega
      have AN := K.AN
      have bA := K.bA
      have t := ent_translate ih (r := T + u) (by omega) (by omega) (z := x + b - u) (by omega) zc
        (by
          rw [← Nat.cast_add, show x + b - u + (T + u) = x + T + b by omega, Nat.cast_add, self,
            add_zero, Nat.cast_add]
          exact x2) (m - 1) (by omega)
      rw [K.zA (x + b - u + (m - 1) * b) _ (by omega) (by omega) (by omega)] at t
      rw [show ((x + b : ℕ) : ℤ) - u = ((x + b - u : ℕ) : ℤ) by omega,
        show x + b + T = x + b - u + (T + u) by omega, t, mul_zero, mul_zero]
    by_cases mix : ((x - u : ℕ) : ZMod b) = 0
    · have e : (x : ZMod b) = u := by
        rwa [Nat.cast_sub ux, sub_eq_zero] at mix
      have le : u + h ≤ x + h := by omega
      rw [mixed_zero L u0 ub le (by omega) (by rw [Nat.cast_add, e]) dI,
        mixed_zero L u0 ub (y := x + b + h) (h := h) (by omega) (by omega)
          (by rw [Nat.cast_add, xb, e]) (by rwa [Nat.cast_add, xb]), zero_mul, zero_mul]
    have xu : u < x := by
      refine lt_of_le_of_ne ux fun e => mix ?_
      rw [e, Nat.sub_self, Nat.cast_zero]
    have arm : Bd.arm u (x + b + h) = Bd.arm u (x + h) := by
      have := arm_period L u0 ub (i := x + h) (by omega) (fun _ _ => nd _ dI) 1 (by omega)
      rwa [one_mul, show x + h + b = x + b + h by omega] at this
    have t := ent_translate ih (r := T + u) (by omega) (by omega) (z := x - u) (by omega) mix
      (by
        rw [← Nat.cast_add, show x - u + (T + u) = x + T by omega, Nat.cast_add]
        exact x2) 1 (by omega)
    rw [arm, show (x : ℤ) - u = ((x - u : ℕ) : ℤ) by omega,
      show ((x + b : ℕ) : ℤ) - u = ((x - u + 1 * b : ℕ) : ℤ) by omega,
      show x + T = x - u + (T + u) by omega,
      show x + b + T = x - u + 1 * b + (T + u) by omega, t]
  -- the second moving family
  have two' : (Bd.arm u (Bd.l - (x + T)) + Bd.arm u (Bd.l - h))
        * Bd.ent (x + h : ℕ) (x + h + (T + u) : ℕ)
      = (Bd.arm u (Bd.l - (x + b + T)) + Bd.arm u (Bd.l - h))
        * Bd.ent (x + b + h : ℕ) (x + b + h + (T + u) : ℕ) := by
    have i0 : ((Bd.l - (x + b + T) : ℕ) : ZMod b) = c - x - T := by
      rw [Nat.cast_sub (by omega), lc, Nat.cast_add, xb]
      ring
    have i1 : ((Bd.l - (x + T) : ℕ) : ZMod b) = c - x - T := by
      rw [Nat.cast_sub (by omega), lc, Nat.cast_add]
      ring
    have ne : (c : ZMod b) - x - T ≠ 0 := fun e => x2 (by linear_combination -e)
    by_cases clos : (x : ZMod b) + h + (T + u : ℕ) = c
    · have e : (c : ZMod b) - x - T = u + h := by
        rw [← clos, Nat.cast_add]; ring
      have le : u + h ≤ Bd.l - (x + b + T) := by
        have d : b ∣ Bd.l - (x + h + (T + u)) := by
          refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
          rw [Nat.cast_sub (by omega), lc, ← clos]
          push_cast
          ring
        have pos : 0 < Bd.l - (x + h + (T + u)) := by omega
        have := Nat.le_of_dvd pos d
        omega
      rw [mixed_zero L u0 ub (y := Bd.l - (x + T)) (by omega) (Nat.sub_le _ _) (i1.trans e)
          (i1 ▸ ne),
        mixed_zero L u0 ub (y := Bd.l - (x + b + T)) le (Nat.sub_le _ _) (i0.trans e) (i0 ▸ ne),
        zero_mul, zero_mul]
    have z1 : ((x + h : ℕ) : ZMod b) + (T + u : ℕ) ≠ c := by rwa [Nat.cast_add]
    have ne' : x + b + h + (T + u) ≠ Bd.l := by
      intro e
      have := congrArg (fun n : ℕ => (n : ZMod b)) e
      simp only [Nat.cast_add, self, add_zero, lc] at this
      exact clos (by rw [Nat.cast_add]; exact this)
    rcases ne'.lt_or_gt with inside | past
    · have arm : Bd.arm u (Bd.l - (x + T)) = Bd.arm u (Bd.l - (x + b + T)) := by
        have := arm_period L u0 ub (i := Bd.l - (x + b + T)) (by omega)
          (fun _ _ => nd _ (i0 ▸ ne)) 1 (by omega)
        rwa [one_mul, show Bd.l - (x + b + T) + b = Bd.l - (x + T) by omega] at this
      have t := ent_translate ih (r := T + u) (by omega) (by omega) (z := x + h) (by omega) dI z1 1
        (by omega)
      rw [arm, t, show x + h + 1 * b = x + b + h by omega]
    · rw [ent_past (Bd := Bd) (y := ((x + b + h + (T + u) : ℕ) : ℤ)) (by exact_mod_cast past),
        mul_zero]
      obtain ⟨m, hm⟩ := K.dC
      have CN := K.CN
      have bC := K.bC
      have m0 : 0 < m := by
        refine Nat.pos_of_ne_zero fun e => ?_
        rw [e, mul_zero] at hm
        omega
      have mb : (m - 1) * b + b + C = Bd.l := by
        rw [Nat.sub_one_mul]
        have := Nat.le_mul_of_pos_left b m0
        rw [mul_comm m b] at this ⊢
        omega
      have zc : ((x + h - (m - 1) * b : ℕ) : ZMod b) = (x + h : ℕ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, self, mul_zero, sub_zero]
      have back : x + h - (m - 1) * b + (m - 1) * b = x + h := by omega
      have t := ent_translate ih (r := T + u) (by omega) (by omega)
        (z := x + h - (m - 1) * b) (by omega) (zc ▸ dI) (zc ▸ z1) (m - 1) (by omega)
      rw [K.zC (x + h - (m - 1) * b) _ (by omega) (by omega) (by omega), back] at t
      rw [← t, mul_zero]
  -- the two fixed families
  have three : Bd.arm u (Bd.l - (x + T)) * Bd.ent ((h : ℤ) - T - u) h
      = Bd.arm u (Bd.l - (x + b + T)) * Bd.ent ((h : ℤ) - T - u) h := by
    rcases lt_or_ge h (T + u) with s | s
    · rw [ent_neg (by omega : (h : ℤ) - T - u < 0), mul_zero, mul_zero]
    have i0 : ((Bd.l - (x + b + T) : ℕ) : ZMod b) ≠ 0 := by
      rw [Nat.cast_sub (by omega), lc, Nat.cast_add, xb]
      exact fun e => x2 (by linear_combination -e)
    have := arm_period L u0 ub (i := Bd.l - (x + b + T)) (by omega) (fun _ _ => nd _ i0) 1
      (by omega)
    rw [one_mul, show Bd.l - (x + b + T) + b = Bd.l - (x + T) by omega] at this
    rw [this]
  have four : Bd.arm u (x + h) * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u)
      = Bd.arm u (x + b + h) * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u) := by
    rcases lt_or_ge h (T + u) with s | s
    · rw [ent_past (by omega : (Bd.l : ℤ) < (Bd.l : ℤ) - h + T + u), mul_zero, mul_zero]
    have := arm_period L u0 ub (i := x + h) (by omega) (fun _ _ => nd _ dI) 1 (by omega)
    rw [one_mul, show x + h + b = x + b + h by omega] at this
    rw [this]
  unfold Board.armsZ
  rw [L.zero,
    show ((x + T : ℕ) : ℤ) + h - (0 : ℕ) + u = ((x + h + (T + u) : ℕ) : ℤ) by omega,
    show ((x + b + T : ℕ) : ℤ) + h - (0 : ℕ) + u = ((x + b + h + (T + u) : ℕ) : ℤ) by omega]
  linear_combination one' - two' + three - four

/-- **The terms of grade `0 < u < b - T` agree at the start `-T`**, at `h = b`. -/
theorem initial_term (L : LowerFacts Bd b c B) (K : BoardCuts Bd b A C) (cb : c < b)
    (ih : Above Bd b c T) (c0 : 0 < c) (T0 : 0 < T) (long : 3 * b ≤ Bd.l) {u : ℕ} (u0 : 0 < u)
    (uT : u + T < b) :
    Bd.armsZ (-(T : ℤ)) T b (b - T) 0 u = Bd.armsZ (-(T : ℤ) + b) T b (b + b - T) b u := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have ub : u < b := by omega
  have lc : (Bd.l : ZMod b) = c := L.span
  have cz : (c : ZMod b) ≠ 0 := fun e =>
    c0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 e) cb)
  have small : ∀ n : ℕ, 0 < n → n < b → (n : ZMod b) ≠ 0 := fun n n0 nb e =>
    n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)
  have nd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
    ne ((ZMod.natCast_eq_zero_iff i b).2 d)
  have lb : ((Bd.l - b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_sub (by omega), lc, self, sub_zero]
  have bT : ((b - T : ℕ) : ZMod b) ≠ 0 := small _ (by omega) (by omega)
  -- the interval ending on the grid crosses the cut before `A`
  have gone : Bd.ent ((b : ℤ) - T - u) b = 0 := by
    obtain ⟨m, hm⟩ := K.dA
    have bA := K.bA
    have AN := K.AN
    have m0 : 0 < m := by
      refine Nat.pos_of_ne_zero fun e => ?_
      rw [e, mul_zero] at hm
      omega
    have Am : (m - 1) * b + b = A := by
      rw [Nat.sub_one_mul, hm, mul_comm b m]
      have := Nat.le_mul_of_pos_left b m0
      omega
    have end_ : b - T - u + (T + u) = b := by omega
    have t := ent_translate ih (r := T + u) (by omega) (by omega) (z := b - T - u) (by omega)
      (small _ (by omega) (by omega))
      (by rw [← Nat.cast_add, end_, self]; exact cz.symm) (m - 1) (by omega)
    rw [K.zA (b - T - u + (m - 1) * b) _ (by omega) (by omega) (by omega), end_] at t
    rwa [show ((b - T - u : ℕ) : ℤ) = (b : ℤ) - T - u by omega] at t
  have armL : Bd.arm u Bd.l = Bd.arm u (Bd.l - b) := by
    have := arm_period L u0 ub (i := Bd.l - b) (by omega) (fun _ _ => nd _ (lb ▸ cz)) 1 (by omega)
    rwa [one_mul, show Bd.l - b + b = Bd.l by omega] at this
  have armI : Bd.arm u (b + b - T) = Bd.arm u (b - T) := by
    have := arm_period L u0 ub (i := b - T) (by omega) (fun _ _ => nd _ bT) 1 (by omega)
    rwa [one_mul, show b - T + b = b + b - T by omega] at this
  -- the second moving family
  have two' : (Bd.arm u (Bd.l - b) + Bd.arm u (Bd.l - b))
        * Bd.ent (b - T : ℕ) (b - T + (T + u) : ℕ)
      = (Bd.arm u (Bd.l - b) + Bd.arm u (Bd.l - b))
        * Bd.ent (b + b - T : ℕ) (b + b - T + (T + u) : ℕ) := by
    by_cases uc : u = c
    · have z := mixed_zero L u0 ub (h := b) (y := Bd.l - b) (by
        have d : b ∣ Bd.l - b - c := by
          refine (ZMod.natCast_eq_zero_iff _ b).1 ?_
          have : b + c ≤ Bd.l := by omega
          rw [Nat.cast_sub (by omega), lb, sub_self]
        have := Nat.le_of_dvd (by omega) d
        omega) (Nat.sub_le _ _) (by rw [lb, uc, self, add_zero]) (lb ▸ cz)
      rw [z, zero_mul, zero_mul]
    have end_ : b - T + (T + u) = b + u := by omega
    have t := ent_translate ih (r := T + u) (by omega) (by omega) (z := b - T) (by omega) bT
      (by
        rw [← Nat.cast_add, end_, Nat.cast_add, self, zero_add]
        intro e
        refine uc ?_
        have : NeZero b := ⟨b0.ne'⟩
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast_of_lt ub, ZMod.val_natCast_of_lt cb] at this) 1 (by omega)
    rw [t, show b - T + 1 * b = b + b - T by omega]
  unfold Board.armsZ
  rw [L.zero, ent_neg (by omega : -(T : ℤ) - u < 0),
    show -(T : ℤ) + b - u = (b : ℤ) - T - u by omega,
    show ((b : ℕ) : ℤ) - T - u = (b : ℤ) - T - u by rfl, gone,
    show ((0 : ℕ) : ℤ) + b - (0 : ℕ) + u = ((b - T + (T + u) : ℕ) : ℤ) by omega,
    show (b : ℤ) + b - (0 : ℕ) + u = ((b + b - T + (T + u) : ℕ) : ℤ) by omega,
    Nat.sub_zero, armL, armI]
  linear_combination -two'

/-! ## The reduced inputs -/

/-- The inputs after the terms of grade `0 < u < b - T`: the terms of grade `u ≥ b - T` and
compensated idempotence. -/
structure TailInputs (Bd : Board HField) (b c T : ℕ) (B : ZMod b → HField) : Prop where
  higher : ∀ x h : ℕ, 0 < x → (x : ZMod b) ≠ 0 → (x : ZMod b) + T ≠ c → 0 < h →
    h < b ∨ h = b ∧ 0 < T ∧ 0 < c → x + h + b + T < Bd.l → (x : ZMod b) + h ≠ 0 →
    ∀ u, 0 < u → b ≤ u + T → u ≤ Bd.l →
      Bd.armsZ (x : ℕ) T h (x + h) (x + T) u
        = Bd.armsZ (x + b : ℕ) T h (x + b + h) (x + b + T) u
  initial : 0 < c → 0 < T → ∀ u, 0 < u → b ≤ u + T → u ≤ Bd.l →
    Bd.armsZ (-(T : ℤ)) T b (b - T) 0 u = Bd.armsZ (-(T : ℤ) + b) T b (b + b - T) b u
  diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * cutDiff Bd b c T x = 0

theorem core_of_tail (L : LowerFacts Bd b c B) (K : BoardCuts Bd b A C) (cb : c < b)
    (long : 3 * b ≤ Bd.l) (ih : Above Bd b c T) (H : TailInputs Bd b c T B) :
    CoreInputs Bd b c T B where
  higher x h x0 x1 x2 h0 hb fit land := by
    unfold HigherAgree
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    rcases lt_or_ge (u + T) b with s | s
    · exact higher_term L K cb ih x0 x1 x2 h0 (by omega) fit land (by omega) s
    · exact H.higher x h x0 x1 x2 h0 hb fit land u (by omega) s (by omega)
  initial c0 T0 := by
    unfold HigherAgreeZ
    rcases lt_or_ge T b with Tb | Tb
    swap
    · refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      have := H.initial c0 T0 u (by omega) (by omega) (by omega)
      rw [show b - T = (-(T : ℤ) + b).toNat by omega,
        show b + b - T = (-(T : ℤ) + b + b).toNat by omega] at this
      rw [show (-(T : ℤ) + T).toNat = 0 by omega,
        show (-(T : ℤ) + b + T).toNat = b by omega]
      exact this
    rw [show (-(T : ℤ) + b).toNat = b - T by omega,
      show (-(T : ℤ) + T).toNat = 0 by omega,
      show (-(T : ℤ) + b + b).toNat = b + b - T by omega,
      show (-(T : ℤ) + b + T).toNat = b by omega]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    rcases lt_or_ge (u + T) b with s | s
    · exact initial_term L K cb ih c0 T0 long (by omega) s
    · exact H.initial c0 T0 u (by omega) s (by omega)
  diagonal := H.diagonal

/-! ## Vanishing of the long individual entries -/

/-- A strict individual entry of reach at least `b` with a private endpoint vanishes. -/
def LargeZero (Bd : Board HField) (b c : ℕ) : Prop :=
  ∀ x r : ℕ, b ≤ r → x + r ≤ Bd.l → (x : ZMod b) ≠ 0 ∨ (x : ZMod b) + r ≠ c →
    Bd.ent x (x + r : ℕ) = 0

theorem tail_of_largeZero (L : LowerFacts Bd b c B) (cb : c < b) (long : 3 * b ≤ Bd.l)
    (Tb : T < b) (Z : LargeZero Bd b c)
    (diagonal : ∀ x : ℕ, (B x + B ((x : ZMod b) + T)) * cutDiff Bd b c T x = 0) :
    TailInputs Bd b c T B := by
  have b0 : 0 < b := by omega
  have self : (b : ZMod b) = 0 := ZMod.natCast_self b
  have lc : (Bd.l : ZMod b) = c := L.span
  have nd : ∀ i : ℕ, (i : ZMod b) ≠ 0 → ¬b ∣ i := fun i ne d =>
    ne ((ZMod.natCast_eq_zero_iff i b).2 d)
  have small : ∀ n : ℕ, 0 < n → n < b → (n : ZMod b) ≠ 0 := fun n n0 nb e =>
    n0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n b).1 e) nb)
  -- a long interval with a private endpoint
  have zero : ∀ (p q : ℤ) (s e : ℕ), (p < 0 ∨ (Bd.l : ℤ) < q ∨ p = s ∧ q = e ∧ s + b ≤ e ∧
      ((s : ZMod b) ≠ 0 ∨ (e : ZMod b) ≠ c)) → Bd.ent p q = 0 := by
    rintro p q s e (h | h | ⟨rfl, rfl, le, priv⟩)
    · exact ent_neg h
    · exact ent_past h
    rcases lt_or_ge Bd.l e with big | fits
    · exact ent_past (by exact_mod_cast big)
    have := Z s (e - s) (by omega) (by omega) (priv.imp_right fun ne => by
      rwa [Nat.cast_sub (by omega), add_sub_cancel])
    rwa [show s + (e - s) = e by omega] at this
  refine ⟨?_, ?_, diagonal⟩
  · intro x h x0 x1 x2 h0 hb fit land u u0 uT ul
    have xb : ((x + b : ℕ) : ZMod b) = x := by rw [Nat.cast_add, self, add_zero]
    have dI : ((x + h : ℕ) : ZMod b) ≠ 0 := by rwa [Nat.cast_add]
    have first : ∀ y : ℕ, (y : ZMod b) = x → y + T ≤ Bd.l →
        Bd.ent ((y : ℤ) - u) (y + T : ℕ) = 0 := by
      intro y ey _
      rcases lt_or_ge y u with s | s
      · exact ent_neg (by omega)
      refine zero _ _ (y - u) (y + T) (Or.inr (Or.inr ⟨by omega, rfl, by omega, Or.inr ?_⟩))
      rwa [Nat.cast_add, ey]
    have second : ∀ y : ℕ, (y : ZMod b) = x →
        Bd.ent (y + h : ℕ) (((y + T : ℕ) : ℤ) + h - (0 : ℕ) + u) = 0 := by
      intro y ey
      refine zero _ _ (y + h) (y + h + T + u) (Or.inr (Or.inr ⟨rfl, by omega, by omega,
        Or.inl ?_⟩))
      rwa [Nat.cast_add, ey]
    have fixed : h < u + T → Bd.ent ((h : ℤ) - T - u) h = 0 ∧
        Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u) = 0 := fun s =>
      ⟨ent_neg (by omega), ent_past (by omega)⟩
    have rest : Bd.arm u (Bd.l - (x + T)) * Bd.ent ((h : ℤ) - T - u) h
          - Bd.arm u (x + h) * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u)
        = Bd.arm u (Bd.l - (x + b + T)) * Bd.ent ((h : ℤ) - T - u) h
          - Bd.arm u (x + b + h) * Bd.ent ((Bd.l : ℤ) - h) ((Bd.l : ℤ) - h + T + u) := by
      rcases lt_or_ge h (u + T) with s | s
      · obtain ⟨z1, z2⟩ := fixed s
        rw [z1, z2]
        ring
      have eh : h = b ∧ 0 < T := by
        rcases hb with d | d
        · omega
        · exact ⟨d.1, d.2.1⟩
      have ub : u < b := by omega
      have i0 : ((Bd.l - (x + b + T) : ℕ) : ZMod b) ≠ 0 := by
        rw [Nat.cast_sub (by omega), lc, Nat.cast_add, xb]
        exact fun e => x2 (by linear_combination -e)
      have a1 := arm_period L u0 ub (i := Bd.l - (x + b + T)) (by omega) (fun _ _ => nd _ i0) 1
        (by omega)
      rw [one_mul, show Bd.l - (x + b + T) + b = Bd.l - (x + T) by omega] at a1
      have a2 := arm_period L u0 ub (i := x + h) (by omega) (fun _ _ => nd _ dI) 1 (by omega)
      rw [one_mul, show x + h + b = x + b + h by omega] at a2
      rw [a1, a2]
    unfold Board.armsZ
    rw [L.zero, first x rfl (by omega), first (x + b) xb (by omega), second x rfl,
      second (x + b) xb]
    linear_combination rest
  · intro c0 T0 u u0 uT ul
    have cz : (c : ZMod b) ≠ 0 := fun e =>
      c0.ne' (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff c b).1 e) cb)
    have bT : ((b - T : ℕ) : ZMod b) ≠ 0 := small _ (by omega) (by omega)
    have z1 : Bd.ent (-(T : ℤ) - u) (0 : ℕ) = 0 := ent_neg (by omega)
    -- the interval ending at `b`
    have z3 : Bd.ent ((b : ℤ) - T - u) b = 0 := by
      rcases lt_or_ge b (u + T) with s | s
      · exact ent_neg (by omega)
      refine zero _ _ 0 b (Or.inr (Or.inr ⟨by omega, rfl, by omega, Or.inr ?_⟩))
      rw [self]; exact cz.symm
    have z1' : Bd.ent (-(T : ℤ) + b - u) b = 0 := by
      rwa [show -(T : ℤ) + b - u = (b : ℤ) - T - u by omega]
    have z2 : Bd.ent (b - T : ℕ) (((0 : ℕ) : ℤ) + b - (0 : ℕ) + u) = 0 :=
      zero _ _ (b - T) (b + u) (Or.inr (Or.inr ⟨rfl, by omega, by omega, Or.inl bT⟩))
    have z2' : Bd.ent (b + b - T : ℕ) ((b : ℤ) + b - (0 : ℕ) + u) = 0 := by
      refine zero _ _ (b + b - T) (b + b + u) (Or.inr (Or.inr ⟨rfl, by omega, by omega,
        Or.inl ?_⟩))
      rw [show b + b - T = b - T + b by omega, Nat.cast_add, self, add_zero]
      exact bT
    have four : Bd.arm u (b - T) * Bd.ent ((Bd.l : ℤ) - b) ((Bd.l : ℤ) - b + T + u)
        = Bd.arm u (b + b - T) * Bd.ent ((Bd.l : ℤ) - b) ((Bd.l : ℤ) - b + T + u) := by
      rcases lt_or_ge b (u + T) with s | s
      · rw [ent_past (by omega : (Bd.l : ℤ) < (Bd.l : ℤ) - b + T + u), mul_zero, mul_zero]
      have a := arm_period L u0 (by omega : u < b) (i := b - T) (by omega) (fun _ _ => nd _ bT) 1
        (by omega)
      rw [one_mul, show b - T + b = b + b - T by omega] at a
      rw [a]
    unfold Board.armsZ
    rw [L.zero, z1, z2, z2', z1', z3]
    linear_combination -four

/-! ## The conclusion -/

variable {F G : Diagram} {N : ℕ}

/-- The two cuts of the first word give `BoardCuts`. -/
theorem boardCuts {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (bC : b ≤ C) (CN : C ≤ N - b) (bdC : b ∣ N - C)
    (b0 : 0 < b) (cutA : heightB F (A - 1) = 1) (cutC : heightB F C = 1) :
    BoardCuts (h.board 0 hreach) b A C := by
  have l : (h.board 0 hreach).l = N := rfl
  refine ⟨bA, by rw [l]; omega, bC, by rw [l]; omega, bdA, bdC, ?_, ?_⟩
  · intro x y xA Ay yN
    rw [l] at yN
    exact board_ent_cut cutA (by omega) (by omega) (by omega) yN
  · intro x y xC Cy yN
    rw [l] at yN
    exact board_ent_cut cutC (by omega) xC Cy yN

/-- The turned domain has the cuts before `N - C` and after `N - A`. -/
theorem BoardCuts.turned {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (K : BoardCuts (h.board 0 hreach) b A C) (b0 : 0 < b) :
    BoardCuts (h.rot.board 0 (reach_rot hreach)) b (N - C) (N - A) := by
  have l : (h.board 0 hreach).l = N := rfl
  have l' : (h.rot.board 0 (reach_rot hreach)).l = N := rfl
  have AN := K.AN
  have CN := K.CN
  have bA := K.bA
  have bC := K.bC
  rw [l] at AN CN
  have ent : ∀ x y : ℕ, x ≤ N → y ≤ N →
      (h.rot.board 0 (reach_rot hreach)).ent x y
        = (h.board 0 hreach).ent ((N - y : ℕ) : ℤ) ((N - x : ℕ) : ℤ) := by
    intro x y xN yN
    rw [ent_board_rot (h := h) (hreach := hreach), Nat.cast_sub xN, Nat.cast_sub yN]
  refine ⟨by omega, by rw [l']; omega, by omega, by rw [l']; omega, ?_, ?_, ?_, ?_⟩
  · have := K.dC
    rwa [l] at this
  · rw [l', show N - (N - A) = A by omega]
    exact K.dA
  · intro x y h1 h2 yN
    rw [l'] at yN
    rw [ent x y (by omega) yN]
    exact K.zC _ _ (by omega) (by omega) (by rw [l]; omega)
  · intro x y h1 h2 yN
    rw [l'] at yN
    rw [ent x y (by omega) yN]
    exact K.zA _ _ (by omega) (by omega) (by rw [l]; omega)

/-- The vanishing of the long entries passes to the turned domain. -/
theorem LargeZero.turned {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (Z : LargeZero (h.board 0 hreach) b c) (NZ : (N : ZMod b) = c) :
    LargeZero (h.rot.board 0 (reach_rot hreach)) b c := by
  intro x r br le priv
  have le' : x + r ≤ N := le
  have e1 : ((N - (x + r) : ℕ) : ZMod b) = c - x - r := by
    rw [Nat.cast_sub le', NZ, Nat.cast_add]
    ring
  have z := Z (N - (x + r)) r br (show N - (x + r) + r ≤ N by omega) (by
    rcases priv with p | p
    · exact Or.inr fun e => p (by rw [e1] at e; linear_combination -e)
    · exact Or.inl fun e => p (by rw [e1] at e; linear_combination -e))
  rw [ent_board_rot (h := h) (hreach := hreach),
    show (N : ℤ) - ((x + r : ℕ) : ℤ) = ((N - (x + r) : ℕ) : ℤ) by omega,
    show (N : ℤ) - (x : ℤ) = ((N - (x + r) + r : ℕ) : ℤ) by omega]
  exact z

/-- **The individual differences vanish** (`lem:two-cuts`), from the two cuts of the first word,
the vanishing of the long individual entries with a private endpoint, and compensated idempotence
on the two headings. -/
theorem lower_differences_vanish_of_largeZero {h : Coequal F G N}
    {hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent h.xM i j = 0}
    (L : LowerFacts (h.board 0 hreach) b c B) (cb : c < b) (NL : b ∣ N - c) (cN : c ≤ N)
    (long : if c = 0 then 4 * b ≤ N else 5 * b + c ≤ N) (least : ∀ p, Periodic B p → p = 0)
    (bA : b ≤ A) (AN : A ≤ N - b) (bdA : b ∣ A) (bC : b ≤ C) (CN : C ≤ N - b)
    (bdC : b ∣ N - C) (cutA : heightB F (A - 1) = 1) (cutC : heightB F C = 1)
    (Z : LargeZero (h.board 0 hreach) b c)
    (diagonal : ∀ T < b, Above (h.board 0 hreach) b c T →
      Above (h.rot.board 0 (reach_rot hreach)) b c T → ∀ x : ℕ,
      (B x + B ((x : ZMod b) + T)) * cutDiff (h.board 0 hreach) b c T x = 0 ∧
      (-B x + -B ((x : ZMod b) + T))
        * cutDiff (h.rot.board 0 (reach_rot hreach)) b c T x = 0) :
    ∀ T < b, ∀ x, cutDiff (h.board 0 hreach) b c T x = 0 := by
  have b0 : 0 < b := by omega
  have NZ : (N : ZMod b) = c := by
    have := (ZMod.natCast_eq_zero_iff (N - c) b).2 NL
    rwa [Nat.cast_sub cN, sub_eq_zero] at this
  have N3 : 3 * b ≤ N := by split_ifs at long <;> omega
  have K := boardCuts (h := h) (hreach := hreach) bA AN bdA bC CN bdC b0 cutA cutC
  refine lower_differences_vanish_of_cuts L cb NL cN long least bA AN bdA bC CN bdC cutA cutC
    fun T Tb ih => ?_
  have up : Above (h.board 0 hreach) b c T := fun T' h1 h2 x => (ih T' h1 h2 x).1
  have up' : Above (h.rot.board 0 (reach_rot hreach)) b c T := fun T' h1 h2 x => (ih T' h1 h2 x).2
  have L' := L.turned (h := h) (hreach := hreach)
  refine ⟨core_of_tail L K cb N3 up (tail_of_largeZero L cb N3 Tb Z
      (fun x => (diagonal T Tb up up' x).1)),
    core_of_tail L' (K.turned b0) cb N3 up' (tail_of_largeZero L' cb N3 Tb (Z.turned NZ)
      (fun x => (diagonal T Tb up up' x).2))⟩

end SkewExistenceAyb.Boxes
