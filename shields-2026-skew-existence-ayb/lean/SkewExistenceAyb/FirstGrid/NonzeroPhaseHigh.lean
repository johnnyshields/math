/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.ZeroPhaseNormalization

/-!
# The nonzero-phase short grid probe (`subsec:first-grid`)

The two-grid collision and the noncollision station are kept separate.
No proper mover is inferred from a nonzero zero-phase coefficient.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- The actual grade-`a+1` factors cancel at both grid legs of the
noncollision station. -/
theorem nonzero_short_grade_d [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 ≠ d) :
    X n (2 * a + 1) + X (n + 2 * a + 1 - d) d = 0 ∧
    X (2 * d) (n + 2 * a + 1 - 2 * d) +
      X (n + 2 * a + 1 - d) d = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have grid := D.grid
  have M4 : 4 ≤ M := by
    by_contra h
    have t := Nat.mul_le_mul_right d (show M ≤ 3 by omega)
    omega
  have h1 := next_short_grid_constant D ae ed collision (i := M - 1) (by omega)
  have h2 := next_short_grid_constant D ae ed collision (i := M - 2) (by omega)
  have m1 : (M - 1) * d + d = n := by
    have h : (M - 1) * d + 1 * d = n := by
      rw [grid, ← Nat.add_mul]
      congr 1
      omega
    simpa using h
  have m2 : (M - 2) * d + 2 * d = n := by
    rw [grid, ← Nat.add_mul]
    congr 1
    omega
  rw [show n - (M - 1) * d = d by omega,
    show a + (M - 1) * d + (a + 1) = n + 2 * a + 1 - d by omega,
    show a + (a + 1) = 2 * a + 1 by omega] at h1
  rw [show n - (M - 2) * d = 2 * d by omega,
    show a + (M - 2) * d + (a + 1) = n + 2 * a + 1 - 2 * d by omega,
    show a + (a + 1) = 2 * a + 1 by omega] at h2
  constructor
  · rw [D.X_skew (n + 2 * a + 1 - d) d, h1, add_neg_cancel]
  · rw [D.X_skew (n + 2 * a + 1 - d) d, h1, h2, add_neg_cancel]

/-- If the grade `d-a` lies in the true vanishing band, the fitted
double-grid station forces the actual old-component value `X n d` to zero. -/
theorem nonzero_low_grid_axis [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) (band : d - a ≤ e) :
    X n d = 0 := by
  have := D.M4
  have := D.a_pos
  have := D.a_lt
  have old : X d (n - d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D (dvd_rfl : d ∣ d) (by omega) nz
    omega
  have eq := collision_low_station D (s := d - a) (u := d) (v := n) (w := n)
    band (by omega) (by omega) (by omega) (by omega)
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
    show n + a + (d - a) - n = d by omega] at eq
  have pivot : Y (n - d) d ≠ 0 := by
    rw [D.Y_skew]
    exact neg_ne_zero.2 D.toTiedData.pivot
  have two : (2 : K) ≠ 0 := NeZero.ne _
  have z := (mul_eq_zero.1 eq).resolve_left pivot
  have : (2 : K) * X n d = 0 := by linear_combination z
  exact (mul_eq_zero.1 this).resolve_left two

/-- The second fitted low-grade grid station supplies the exact product
relation even away from the collision, provided grade `d-a` is in the band. -/
theorem nonzero_low_grid_pair [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) (band : d - a ≤ e) :
    (Y d (n - d) - Y (n - 2 * d) (2 * d)) * X (2 * d) (n - d) = 0 := by
  have := D.M4
  have := D.a_pos
  have := D.a_lt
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
  have eq := collision_low_station D (s := d - a) (u := 2 * d) (v := n - d) (w := n)
    band (by omega) (by omega) (by omega) (by omega)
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
  have ax := nonzero_low_grid_axis D band
  rw [ln, zero_mul, add_zero, l2, lv,
    show n + a + (d - a) - n = d by omega,
    show n + a + (d - a) - (n - d) = 2 * d by omega,
    show n + a + (d - a) - 2 * d = n - d by omega,
    ax, add_zero, D.X_skew (n - d) (2 * d)] at eq
  linear_combination eq

 
/-- The actual noncollision station reduces to the leading grid read, one
possible previous cap at grade `2a+1`, and the short current entry.
Neither the cap nor the leading grid read is assumed zero. -/
theorem nonzero_short_general_station [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 ≠ d) :
    Y (n - 2 * d) (2 * d) *
        (X n (d + (2 * a + 1)) + X (n + 2 * a + 1 - d) (2 * d)) +
      Y d (n + 2 * a + 1 - d) * (X (2 * d) (n - d) + X n d) +
      Y (n + a + 1 - d) (2 * d) *
        (F a + F (-((a + 1 : ℕ) : ZMod d))) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + a + 1 with hs
  set w := n + 2 * a + 1 - d with hw
  set q := 2 * a + 1 with hq
  have ow : ¬d ∣ w := by
    intro dw
    have div : d ∣ q := by
      have h := dvd_add dw (dvd_rfl : d ∣ d)
      rw [show w + d = n + q by dsimp [w, q]; omega] at h
      exact (Nat.dvd_add_right D.d_n).1 h
    rcases lt_trichotomy q d with lt | eq | gt
    · have z := Nat.eq_zero_of_dvd_of_lt div lt
      dsimp [q] at z
      omega
    · exact collision (by dsimp [q] at eq; omega)
    · have dd := Nat.dvd_sub div (dvd_rfl : d ∣ d)
      have z := Nat.eq_zero_of_dvd_of_lt dd (by dsimp [q]; omega : q - d < d)
      dsimp [q] at z
      omega
  have sum : 2 * d + n + w = n + (n + a) + s := by dsimp [s, w]; omega
  have eq := D.toSiteArrays.sites (s := s) (u := 2 * d) (v := n) (w := w)
    (by omega) (by omega) (by omega) sum
  have old : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D (dvd_mul_left d 2) (by omega) nz
    omega
  have old2 : SiteArrays.oldLeg X Y n a (2 * d) n w = 0 :=
    collision_old_inactive D (dvd_mul_left d 2) (by omega) old n w
  have oldn : SiteArrays.oldLeg X Y n a n w (2 * d) = 0 := collision_old_axis D w (2 * d)
  have oldw : SiteArrays.oldLeg X Y n a w (2 * d) n = 0 := D.toSiteArrays.old_off ow _
  have L := next_high_active_lower D post norm ae
  have wz : ∀ g, g < s → g ≠ q → lift Y n g w = 0 := by
    intro g gs gne
    by_cases zero : lift Y n g w = 0
    · exact zero
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · unfold lift zEntry at zero
      split_ifs at zero with c
      swap
      · exact absurd rfl zero
      rw [Int.toNat_natCast] at zero
      have div := Nat.dvd_sub D.d_n (D.lead _ _ (by omega) zero)
      have : d ∣ w := by rwa [show n - ((n : ℤ) + (0 : ℕ) - w).toNat = w by omega] at div
      exact absurd this ow
    obtain ⟨_, cap⟩ := L.caps g w g0 gs ow zero
    exact False.elim (gne (by dsimp [w, q] at *; omega))
  let t : ℕ → K := fun g =>
    lift Y n g (2 * d) * (X n (n + a + s - g - n) + X w (n + a + s - g - w)) +
    lift Y n g n * (X (2 * d) (n + a + s - g - 2 * d) + X w (n + a + s - g - w)) +
    lift Y n g w * (X (2 * d) (n + a + s - g - 2 * d) + X n (n + a + s - g - n))
  change (∑ g ∈ range (s + 1), t g) +
    (SiteArrays.oldLeg X Y n a (2 * d) n w + SiteArrays.oldLeg X Y n a n w (2 * d) +
      SiteArrays.oldLeg X Y n a w (2 * d) n) = 0 at eq
  have history : ∀ g, 0 < g → g < s → g ≠ q → t g = 0 := by
    intro g g0 gs gne
    by_cases gd : g = d
    · subst g
      have factors := nonzero_short_grade_d D ae ed collision
      dsimp [t]
      rw [wz d (by dsimp [s]; omega) (by dsimp [q]; omega), zero_mul, add_zero,
        show n + a + s - d - n = 2 * a + 1 by dsimp [s]; omega,
        show n + a + s - d - w = d by dsimp [s, w]; omega,
        show n + a + s - d - 2 * d = n + 2 * a + 1 - 2 * d by dsimp [s]; omega,
        hw, factors.1, factors.2, mul_zero, mul_zero, add_zero]
    · have lifts := collision_predecessor_lifts D post norm g0 (by dsimp [s] at gs; omega) gd
      dsimp [t]
      rw [lifts.1, lifts.2, wz g gs gne, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  have middle : (∑ g ∈ range (d + a), t (g + 1)) = t q := by
    rw [sum_eq_single (q - 1)]
    · rw [show q - 1 + 1 = q by omega]
    · intro g hg ne
      apply history (g + 1) (by omega) (by have := mem_range.1 hg; dsimp [s]; omega)
      intro eq
      apply ne
      omega
    · intro notmem
      exfalso
      apply notmem
      exact mem_range.2 (by dsimp [q]; omega)
  rw [old2, oldn, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_range_succ', middle] at eq
  have leadn : lift Y n 0 n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - n).toNat = 0 by omega]
    exact D.below 0 n (by omega)
  have lead2 : lift Y n 0 (2 * d) = Y (n - 2 * d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (0 : ℕ) - (2 * d : ℕ)).toNat = n - 2 * d by omega]
  have currn : lift Y n s n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - n).toNat = s by omega]
    exact post _ _ (by dsimp [s]; omega) (by dsimp [s]; omega)
  have currw : lift Y n s w = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [s, w]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - w).toNat = 2 * d - a by dsimp [s, w]; omega]
    apply next_high_off_off_all D post norm ae ed (by dsimp [s, w]; omega)
    · intro div
      have z : d ∣ a := by
        have h := Nat.dvd_sub (dvd_mul_left d 2) div
        rwa [show 2 * d - (2 * d - a) = a by omega] at h
      have := Nat.le_of_dvd D.a_pos z
      omega
    · exact ow
  have curr2 : lift Y n s (2 * d) = Y (n + a + 1 - d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [s]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - (2 * d : ℕ)).toNat = n + a + 1 - d by dsimp [s]; omega]
  have prevw : lift Y n q w = Y d w := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [q, w]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + q - w).toNat = d by dsimp [q, w]; omega]
  have prevgrid := collision_predecessor_lifts D post norm (g := q) (by dsimp [q]; omega)
    (by dsimp [q, s]; omega) (by dsimp [q]; omega)
  have fn : X n (n + a - n) = F a := by
    rw [show n + a - n = a by omega]
    have h := D.values a D.a_pos (by omega)
    rwa [show n + a - a = n by omega] at h
  have fw : X w (n + a - w) = F (-((a + 1 : ℕ) : ZMod d)) := by
    have h := D.values (d - a - 1) (by omega) (by omega)
    have cast : ((d - a - 1 : ℕ) : ZMod d) = -((a + 1 : ℕ) : ZMod d) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
      push_cast
      ring
    rw [show n + a - (d - a - 1) = w by dsimp [w]; omega, cast] at h
    rwa [show n + a - w = d - a - 1 by dsimp [w]; omega]
  dsimp [t] at eq
  rw [lead2, leadn, wz 0 (by dsimp [s]; omega) (by dsimp [q]; omega),
    prevgrid.1, prevgrid.2, prevw, curr2, currn, currw] at eq
  simp only [zero_mul, zero_add, add_zero] at eq
  rw [show n + a + s - s - n = n + a - n by omega,
    show n + a + s - s - w = n + a - w by omega,
    show n + a + s - n = d + (2 * a + 1) by dsimp [s]; omega,
    show n + a + s - w = 2 * d by dsimp [s, w]; omega,
    show n + a + s - q - 2 * d = n - d by dsimp [s, q]; omega,
    show n + a + s - q - n = d by dsimp [s, q]; omega,
    fn, fw] at eq
  dsimp [w]
  linear_combination eq

 
/-- In every noncollision geometry with a nonzero actual leading multiplier,
the short-site vanishing is equivalent to cancellation of the two exact
remaining fitted earlier responses. -/
theorem nonzero_short_general_iff [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 ≠ d)
    (mult : F a + F (-((a + 1 : ℕ) : ZMod d)) ≠ 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ↔
      Y (n - 2 * d) (2 * d) *
          (X n (d + (2 * a + 1)) + X (n + 2 * a + 1 - d) (2 * d)) +
        Y d (n + 2 * a + 1 - d) * (X (2 * d) (n - d) + X n d) = 0 := by
  have eq := nonzero_short_general_station D post norm ae ed collision
  constructor
  · intro target
    have flip : Y (n + a + 1 - d) (2 * d) = 0 := by
      rw [D.Y_skew, target, neg_zero]
    rw [flip, zero_mul, add_zero] at eq
    exact eq
  · intro history
    rw [history, zero_add] at eq
    have out := (mul_eq_zero.1 eq).resolve_right mult
    rw [D.Y_skew, out, neg_zero]

 
/-- In the true low-band range, leading inactivity eliminates both
remaining responses at every noncollision station. The actual multiplier
is kept explicit. -/
theorem nonzero_short_band_leading_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 ≠ d)
    (band : d - a ≤ e) (leadzero : Y (n - 2 * d) (2 * d) = 0)
    (mult : F a + F (-((a + 1 : ℕ) : ZMod d)) ≠ 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ∧ Y (n + a + 1 - d) (2 * d) = 0 := by
  have ax := nonzero_low_grid_axis D band
  have rel := nonzero_low_grid_pair D band
  rw [leadzero, sub_zero] at rel
  have xzero := (mul_eq_zero.1 rel).resolve_left D.toTiedData.pivot
  have eq := nonzero_short_general_station D post norm ae ed collision
  rw [leadzero, zero_mul, zero_add, ax, xzero, add_zero, mul_zero, zero_add] at eq
  have out := (mul_eq_zero.1 eq).resolve_right mult
  exact ⟨by rw [D.Y_skew, out, neg_zero], out⟩

 
/-- The narrow noncollision grid-leg probe, with the paper's negative blank
reaching `-(a+1)`, leaves exactly one current grid-list difference. -/
theorem nonzero_short_narrow_station [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d)
    (blank : F (-((a + 1 : ℕ) : ZMod d)) = 0) :
    Y (n - 2 * d) (2 * d) *
        (X n (d + (2 * a + 1)) + X (n + 2 * a + 1 - d) (2 * d)) +
      Y (n + a + 1 - d) (2 * d) * (-F 0) = 0 := by
  have := D.a_pos
  have := D.M4
  have cap : Y d (n + 2 * a + 1 - d) = 0 :=
    D.grades _ _ (by omega) (by omega)
  have eq := nonzero_short_general_station D post norm (by omega) ed (by omega)
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  rw [cap, zero_mul, add_zero, odd, blank, add_zero] at eq
  exact eq

/-- The short-site conclusion is exactly equivalent to cancellation of
the remaining fitted leading-grid response in the narrow noncollision case. -/
theorem nonzero_short_narrow_iff [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d)
    (blank : F (-((a + 1 : ℕ) : ZMod d)) = 0) (nonzero : F 0 ≠ 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ↔
      Y (n - 2 * d) (2 * d) *
        (X n (d + (2 * a + 1)) + X (n + 2 * a + 1 - d) (2 * d)) = 0 := by
  have eq := nonzero_short_narrow_station D post norm wide ed blank
  constructor
  · intro target
    have flip : Y (n + a + 1 - d) (2 * d) = 0 := by
      rw [D.Y_skew, target, neg_zero]
    rw [flip, zero_mul, add_zero] at eq
    exact eq
  · intro history
    rw [history, zero_add] at eq
    have out := (mul_eq_zero.1 eq).resolve_right (neg_ne_zero.2 nonzero)
    rw [D.Y_skew, out, neg_zero]

 
/-- The narrow noncollision short site vanishes in both orientations if
its actual leading comparison coefficient is zero. -/
theorem nonzero_short_narrow_leading_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d)
    (blank : F (-((a + 1 : ℕ) : ZMod d)) = 0)
    (nonzero : F 0 ≠ 0) (leadzero : Y (n - 2 * d) (2 * d) = 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ∧ Y (n + a + 1 - d) (2 * d) = 0 := by
  have eq := nonzero_short_narrow_station D post norm wide ed blank
  rw [leadzero, zero_mul, zero_add] at eq
  have out := (mul_eq_zero.1 eq).resolve_right (neg_ne_zero.2 nonzero)
  exact ⟨by rw [D.Y_skew, out, neg_zero], out⟩

/-- At the double-grid collision, the same short-site conclusion is
equivalent to the exact combined scalar found at the fitted doubled station. -/
theorem nonzero_short_collision_iff [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 = d)
    (nonzero : F 0 ≠ 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ↔
      Y (n - 2 * d) (2 * d) * X n (2 * d) +
        Y d n * X (2 * d) (n - d) = 0 := by
  constructor
  · intro short
    have flip : Y (n + a + 1 - d) (2 * d) = 0 := by
      rw [D.Y_skew, short, neg_zero]
    have eq := collision_three_terms D post norm collision
    rw [collision_current_term D post ae ed, flip, zero_mul, add_zero,
      collision_history_factor D ae collision] at eq
    exact (mul_eq_zero.1 eq).resolve_left (NeZero.ne (2 : K))
  · intro history
    have h : collisionTerm n a d 0 X Y + collisionTerm n a d d X Y = 0 := by
      rw [collision_history_factor D ae collision, history, mul_zero]
    exact (collision_short_of_history D post norm ae ed collision nonzero h).1

 
/-- Full next-grade support follows from the two actual short orientations
and the established other stations; no mover or new normalization is hidden. -/
theorem nonzero_next_support_of_short [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (short : Y (2 * d) (n + a + 1 - d) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.M4
  by_cases xs : x = 2 * d
  · subst x
    have qval : q = n + a + 1 - d := by omega
    exact absurd (by rw [qval]; exact short) ne
  by_cases qs : q = 2 * d
  · subst q
    have xval : x = n + a + 1 - d := by omega
    exact absurd (by rw [xval, D.Y_skew, short, neg_zero]) ne
  exact next_high_support_except_short D post norm norm_next ae ed sum xs qs ne

 
/-- Once the actual short site is eliminated, the next predecessor family
and its active-only lower and anchor inputs are produced on the same array. -/
theorem nonzero_next_inputs_of_short [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (short : Y (2 * d) (n + a + 1 - d) = 0) :
    ActiveLowerGrades d n a N (d + (a + 2)) X Y ∧
    (∀ g, 0 < g → g < d + (a + 2) → ∀ v w, ¬d ∣ v → ¬d ∣ w →
      v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + (d + (a + 2)) →
      lift Y n g (n - d) * (X v (n + a + (d + (a + 2)) - g - v) +
        X w (n + a + (d + (a + 2)) - g - w)) = 0) := by
  have prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
    intro g lo hi x q sum ne
    by_cases eq : g = d + a
    · subst g
      exact first_high_support D post norm sum ne
    · have eq : g = d + a + 1 := by omega
      subst g
      exact nonzero_next_support_of_short D post norm norm_next (by omega) ed short sum ne
  exact ⟨later_high_active_lower D (by omega) two prior,
    later_high_anchor D (by omega) two ed prior⟩

 
/-- The collision equivalence and general noncollision station both hold
on one pair obtained by the actual common normalization chain, without
assuming leading inactivity or a fitted private mover. -/
theorem normalized_nonzero_fitted_equations [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ae : a < e) (ed : e < d) (nonzero : F 0 ≠ 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j) ∧
      Y' (n - d) (d + (d + a)) = 0 ∧
      Y' (n - d) (d + (d + a + 1)) = 0 ∧
      (2 * a + 1 = d →
        (Y' (2 * d) (n + a + 1 - d) = 0 ↔
          Y' (n - 2 * d) (2 * d) * X' n (2 * d) +
            Y' d n * X' (2 * d) (n - d) = 0)) ∧
      (2 * a + 1 ≠ d →
        Y' (n - 2 * d) (2 * d) *
            (X' n (d + (2 * a + 1)) + X' (n + 2 * a + 1 - d) (2 * d)) +
          Y' d (n + 2 * a + 1 - d) * (X' (2 * d) (n - d) + X' n d) +
          Y' (n + a + 1 - d) (2 * d) *
            (F a + F (-((a + 1 : ℕ) : ZMod d))) = 0) := by
  obtain ⟨X', Y', chain, data, post', norms, keep⟩ :=
    fresh_chain_prefix D post ed 1 (by omega)
  have norm0 := norms a (by omega) (by omega)
  have norm1 : Y' (n - d) (d + (d + a + 1)) = 0 := by
    have h := norms (a + 1) (by omega) (by omega)
    simpa [Nat.add_assoc] using h
  refine ⟨X', Y', chain, data, post', keep, norm0, norm1, ?_, ?_⟩
  · intro collision
    exact nonzero_short_collision_iff data post' norm0 ae ed collision nonzero
  · intro collision
    exact nonzero_short_general_station data post' norm0 ae ed collision

 
/-- Actual common normalization followed by nonzero-phase next-grade
support, in the leading-inactive collision or narrow noncollision branch. -/
theorem normalized_nonzero_next_leading_zero [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ae : a < e) (ed : e < d)
    (nonzero : F 0 ≠ 0) (leadzero : Y (n - 2 * d) (2 * d) = 0)
    (geometry : 2 * a + 1 = d ∨ 2 * a + 1 ≤ e ∨
      (d - a ≤ e ∧ F a + F (-((a + 1 : ℕ) : ZMod d)) ≠ 0))
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j) ∧
      Y' (n - d) (d + (d + a)) = 0 ∧
      Y' (n - d) (d + (d + a + 1)) = 0 ∧
      Y' (2 * d) (n + a + 1 - d) = 0 ∧
      (∀ x q, x + q = n + (d + a + 1) → Y' x q ≠ 0 → x = d ∨ q = d) ∧
      (a + 2 ≤ e →
        ActiveLowerGrades d n a N (d + (a + 2)) X' Y' ∧
        (∀ g, 0 < g → g < d + (a + 2) → ∀ v w, ¬d ∣ v → ¬d ∣ w →
          v ≤ n + a → w ≤ n + a →
          n - d + v + w = n + (n + a) + (d + (a + 2)) →
          lift Y' n g (n - d) * (X' v (n + a + (d + (a + 2)) - g - v) +
            X' w (n + a + (d + (a + 2)) - g - w)) = 0)) := by
  have := D.a_pos
  have := D.M4
  obtain ⟨X', Y', chain, data, post', norms, keep⟩ :=
    fresh_chain_prefix D post ed 1 (by omega)
  have norm0 := norms a (by omega) (by omega)
  have norm1 : Y' (n - d) (d + (d + a + 1)) = 0 := by
    have h := norms (a + 1) (by omega) (by omega)
    simpa [Nat.add_assoc] using h
  have leadzero' : Y' (n - 2 * d) (2 * d) = 0 := by
    rw [(keep (n - 2 * d) (2 * d) (by omega)).2]
    exact leadzero
  have short : Y' (2 * d) (n + a + 1 - d) = 0 := by
    rcases geometry with collision | wide | ⟨band, mult⟩
    · exact (collision_short_of_leading_zero data post' norm0 ae ed collision
        nonzero leadzero').1
    · exact (nonzero_short_narrow_leading_zero data post' norm0 wide ed
        (blank (a + 1) (by omega) (by omega)) nonzero leadzero').1
    · by_cases collision : 2 * a + 1 = d
      · exact (collision_short_of_leading_zero data post' norm0 ae ed collision
          nonzero leadzero').1
      · exact (nonzero_short_band_leading_zero data post' norm0 ae ed collision
          band leadzero' mult).1
  refine ⟨X', Y', chain, data, post', keep, norm0, norm1, short, ?_, ?_⟩
  · intro x q sum ne
    exact nonzero_next_support_of_short data post' norm0 norm1 ae ed short sum ne
  · intro two
    exact nonzero_next_inputs_of_short data post' norm0 norm1 two ed short

 
end SkewExistenceAyb.FirstGrid
