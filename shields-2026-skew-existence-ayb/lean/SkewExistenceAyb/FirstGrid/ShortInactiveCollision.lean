/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.ShortInactive

/-!
# Collision grid reads (`subsec:tied-first`)

The singular grid-list argument in the paper explicitly excludes `a+v=d`.
Here the boundary is treated at actual fitted cubic stations instead.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- At an inactive old grid site the whole old leg vanishes. -/
theorem collision_old_inactive [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    {I : ℕ} (dI : d ∣ I) (In : I ≤ n) (old : X I (n - I) = 0)
    (v w : ℕ) : SiteArrays.oldLeg X Y n a I v w = 0 := by
  have := D.a_lt
  unfold SiteArrays.oldLeg
  refine sum_eq_zero fun p hp => ?_
  have pp := mem_range.1 hp
  by_cases zero : X I p = 0
  · rw [zero, zero_mul]
  exfalso
  have dp := (D.X_old I p (by omega) zero).2
  have np : n ≤ I + p := by
    by_contra h
    exact zero (D.X_below _ _ (by omega))
  have div : d ∣ p - (n - I) := Nat.dvd_sub dp (Nat.dvd_sub D.d_n dI)
  have eq := Nat.eq_zero_of_dvd_of_lt div (by omega : p - (n - I) < d)
  exact zero (by rw [show p = n - I by omega]; exact old)

/-- At the axis the old leg vanishes, independently of the other two sites. -/
theorem collision_old_axis [NeZero d]
    (D : UpperData d n a e N M P X Y F B) (v w : ℕ) :
    SiteArrays.oldLeg X Y n a n v w = 0 := by
  have := D.a_lt
  unfold SiteArrays.oldLeg
  refine sum_eq_zero fun p hp => ?_
  have pp := mem_range.1 hp
  by_cases zero : X n p = 0
  · rw [zero, zero_mul]
  exfalso
  have dp := (D.X_old n p (by omega) zero).2
  have eq := Nat.eq_zero_of_dvd_of_lt dp (by omega : p < d)
  subst p
  exact zero (D.toSiteArrays.X_axis n)

/-- A positive comparison grade through `e` has no actual lift. -/
theorem collision_low_lift [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    {g u : ℕ} (g0 : 0 < g) (ge : g ≤ e) (un : u ≤ n) :
    lift Y n g u = 0 := by
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + g - u).toNat = n + g - u by omega]
  exact D.grades _ _ (by omega) (by omega)

/-- The pure low-grade cubic after vanishing of the three actual old legs. -/
theorem collision_low_station [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    {s u v w : ℕ} (se : s ≤ e) (un : u ≤ n) (vn : v ≤ n) (wn : w ≤ n)
    (sum : u + v + w = n + (n + a) + s)
    (ou : SiteArrays.oldLeg X Y n a u v w = 0)
    (ov : SiteArrays.oldLeg X Y n a v w u = 0)
    (ow : SiteArrays.oldLeg X Y n a w u v = 0) :
    lift Y n 0 u * (X v (n + a + s - v) + X w (n + a + s - w)) +
      lift Y n 0 v * (X u (n + a + s - u) + X w (n + a + s - w)) +
      lift Y n 0 w * (X u (n + a + s - u) + X v (n + a + s - v)) = 0 := by
  have eq := D.toSiteArrays.sites (s := s) (u := u) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  rw [ou, ov, ow, add_zero, add_zero, add_zero] at eq
  have split : (∑ g ∈ range (s + 1),
        (lift Y n g u * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) +
         lift Y n g v * (X u (n + a + s - g - u) + X w (n + a + s - g - w)) +
         lift Y n g w * (X u (n + a + s - g - u) + X v (n + a + s - g - v)))) =
      lift Y n 0 u * (X v (n + a + s - v) + X w (n + a + s - w)) +
      lift Y n 0 v * (X u (n + a + s - u) + X w (n + a + s - w)) +
      lift Y n 0 w * (X u (n + a + s - u) + X v (n + a + s - v)) := by
    rw [sum_eq_single 0]
    · simp
    · intro g hg ne
      have gg : 0 < g ∧ g ≤ e := by have := mem_range.1 hg; omega
      rw [collision_low_lift D gg.1 gg.2 un, collision_low_lift D gg.1 gg.2 vn,
        collision_low_lift D gg.1 gg.2 wn]
      simp
    · simp
  rw [split] at eq
  exact eq

/-- The collision forces the grade-`a+1` axis-grid value to vanish:
the station is `(d,n,n)` at grade `a+1`. -/
theorem collision_grade_aplus1_axis [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (collision : 2 * a + 1 = d) :
    X n d = 0 := by
  have := D.M4
  have := D.a_pos
  have old : X d (n - d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D (dvd_rfl : d ∣ d) (by omega) nz
    omega
  have eq := collision_low_station D (s := a + 1) (u := d) (v := n) (w := n)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (collision_old_inactive D dvd_rfl (by omega) old _ _)
    (collision_old_axis D _ _) (collision_old_axis D _ _)
  have ln : lift Y n 0 n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - n).toNat = 0 by omega]
    exact D.below 0 n (by omega)
  have ld : lift Y n 0 d = Y (n - d) d := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - d).toNat = n - d by omega]
  rw [ln, zero_mul, add_zero, add_zero, ld,
    show n + a + (a + 1) - n = d by omega] at eq
  have pivot : Y (n - d) d ≠ 0 := by
    rw [D.Y_skew]
    exact neg_ne_zero.2 D.toTiedData.pivot
  have two : (2 : K) ≠ 0 := NeZero.ne _
  have z := (mul_eq_zero.1 eq).resolve_left pivot
  have : (2 : K) * X n d = 0 := by linear_combination z
  exact (mul_eq_zero.1 this).resolve_left two

 
/-- The next actual double-grid test at `(2d,n-d,n)` gives the exact
singular boundary relation, without asserting an unconditional grid step. -/
theorem collision_grade_aplus1_two_grid [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (collision : 2 * a + 1 = d) :
    (Y d (n - d) - Y (n - 2 * d) (2 * d)) * X (2 * d) (n - d) = 0 := by
  have := D.M4
  have := D.a_pos
  have oldd : X d (n - d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D (dvd_rfl : d ∣ d) (by omega) nz
    omega
  have old2 : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D (dvd_mul_left d 2) (by omega) nz
    omega
  have oldn : X (n - d) (n - (n - d)) = 0 := by
    rw [show n - (n - d) = d by omega, D.X_skew, oldd, neg_zero]
  have eq := collision_low_station D (s := a + 1) (u := 2 * d) (v := n - d) (w := n)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (collision_old_inactive D (dvd_mul_left d 2) (by omega) old2 _ _)
    (collision_old_inactive D (Nat.dvd_sub D.d_n dvd_rfl) (by omega) oldn _ _)
    (collision_old_axis D _ _)
  have ln : lift Y n 0 n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - n).toNat = 0 by omega]
    exact D.below 0 n (by omega)
  have l2 : lift Y n 0 (2 * d) = Y (n - 2 * d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - (2 * d : ℕ)).toNat = n - 2 * d by omega]
  have lv : lift Y n 0 (n - d) = Y d (n - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - (n - d : ℕ)).toNat = d by omega]
  have ax := collision_grade_aplus1_axis D ae collision
  rw [ln, zero_mul, add_zero, l2, lv,
    show n + a + (a + 1) - n = d by omega,
    show n + a + (a + 1) - (n - d) = 2 * d by omega,
    show n + a + (a + 1) - 2 * d = n - d by omega,
    ax, add_zero, D.X_skew (n - d) (2 * d)] at eq
  linear_combination eq

 
/-- The double-grid relation at every fitted pair of inactive old sites.
The comparison values are actual leading-array entries; no period is
asserted at the excluded singular grade. -/
theorem collision_grade_aplus1_inactive_pair [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (collision : 2 * a + 1 = d)
    {I : ℕ} (dI : d ∣ I) (dle : d ≤ I) (In : I ≤ n)
    (oldI : X I (n - I) = 0)
    (oldJ : X (n + d - I) (n - (n + d - I)) = 0) :
    (Y (I - d) (n + d - I) - Y (n - I) I) *
      X I (n + d - I) = 0 := by
  have := D.M4
  have := D.a_pos
  have dn : d ∣ n + d - I := Nat.dvd_sub (dvd_add D.d_n dvd_rfl) dI
  have eq := collision_low_station D (s := a + 1) (u := I) (v := n + d - I) (w := n)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (collision_old_inactive D dI (by omega) oldI _ _)
    (collision_old_inactive D dn (by omega) oldJ _ _)
    (collision_old_axis D _ _)
  have ln : lift Y n 0 n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - n).toNat = 0 by omega]
    exact D.below 0 n (by omega)
  have li : lift Y n 0 I = Y (n - I) I := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - I).toNat = n - I by omega]
  have lj : lift Y n 0 (n + d - I) = Y (I - d) (n + d - I) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - (n + d - I : ℕ)).toNat = I - d by omega]
  have ax := collision_grade_aplus1_axis D ae collision
  rw [ln, zero_mul, add_zero, li, lj,
    show n + a + (a + 1) - n = d by omega,
    show n + a + (a + 1) - (n + d - I) = I by omega,
    show n + a + (a + 1) - I = n + d - I by omega,
    ax, add_zero, D.X_skew (n + d - I) I] at eq
  linear_combination eq

 
/-- The leading and grade-`d` histories combine into this exact scalar
relation after the fitted grade-`a+1` axis read. -/
theorem collision_history_factor [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (collision : 2 * a + 1 = d) :
    collisionTerm n a d 0 X Y + collisionTerm n a d d X Y =
      2 * (Y (n - 2 * d) (2 * d) * X n (2 * d) +
        Y d n * X (2 * d) (n - d)) := by
  have h := collision_history_terms D collision
  have ax := collision_grade_aplus1_axis D ae collision
  rw [h.1, h.2, ax]
  ring

/-- An inactive leading comparison at the actual short site eliminates both
exceptional predecessor responses, including the collision. -/
theorem collision_history_of_leading_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (collision : 2 * a + 1 = d)
    (leadzero : Y (n - 2 * d) (2 * d) = 0) :
    collisionTerm n a d 0 X Y + collisionTerm n a d d X Y = 0 := by
  have rel := collision_grade_aplus1_two_grid D ae collision
  rw [leadzero, sub_zero] at rel
  have xzero := (mul_eq_zero.1 rel).resolve_left D.toTiedData.pivot
  rw [collision_history_factor D ae collision, leadzero, xzero]
  ring

/-- Both short orientations are zero in the double-grid collision if the
actual leading comparison coefficient at that site is zero. -/
theorem collision_short_of_leading_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 = d)
    (nonzero : F 0 ≠ 0) (leadzero : Y (n - 2 * d) (2 * d) = 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ∧
      Y (n + a + 1 - d) (2 * d) = 0 :=
  collision_short_of_history D post norm ae ed collision nonzero
    (collision_history_of_leading_zero D ae collision leadzero)

/-- Full next-grade support in the leading-inactive collision branch. -/
theorem collision_next_support_of_leading_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 = d)
    (nonzero : F 0 ≠ 0) (leadzero : Y (n - 2 * d) (2 * d) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.M4
  have := D.a_pos
  have short := collision_short_of_leading_zero D post norm ae ed collision nonzero leadzero
  by_cases xs : x = 2 * d
  · subst x
    have qval : q = n + a + 1 - d := by omega
    exact absurd (by rw [qval]; exact short.1) ne
  by_cases qs : q = 2 * d
  · subst q
    have xval : x = n + a + 1 - d := by omega
    exact absurd (by rw [xval]; exact short.2) ne
  exact next_high_support_except_short D post norm norm_next ae ed sum xs qs ne

 
/-- The apparent companion grid test `(d,n,n+d)` is outside the physical
box `N=n+e` whenever `e<d`; it is not a fitted substitute for `(2d,n,n)`. -/
theorem collision_missing_companion_fit {N n d e : ℕ} (span : N = n + e)
    (ed : e < d) : N < n + d := by omega

 
end SkewExistenceAyb.FirstGrid
