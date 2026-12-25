/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.NonzeroPhaseHigh

/-!
# The literal-zero short probe (`subsec:first-grid`)

The leading value at a literal axis is zero, not a proper zero-phase lift.
The reflected current leg supplies the required skew correction.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- The fitted literal-zero triple `(2d,n+a,n+a+1-d)` proves the short
site in both orientations. The axis has actual value zero; the reflected
current leg contributes the nonzero `F(a)=-F(0)` multiplier. -/
theorem nonzero_short_literal_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (zero : F 0 ≠ 0) (blank : F (-(1 : ZMod d)) = 0) :
    Y (2 * d) (n + a + 1 - d) = 0 ∧
      Y (n + a + 1 - d) (2 * d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + a + 1 with hs
  set v := n + a with hv
  set w := n + a + 1 - d with hw
  have Idiv : d ∣ 2 * d := dvd_mul_left d 2
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have da : ¬d ∣ a := fun div => by
    have := Nat.le_of_dvd D.a_pos div
    omega
  have da1 : ¬d ∣ a + 1 := fun div => by
    have := Nat.le_of_dvd (by omega : 0 < a + 1) div
    omega
  have ov : ¬d ∣ v := by
    rw [hv]
    exact fun div => da ((Nat.dvd_add_right D.d_n).1 div)
  have ow : ¬d ∣ w := by
    intro div
    apply da1
    have h := dvd_add div (dvd_rfl : d ∣ d)
    have h' : d ∣ n + (a + 1) := by
      convert h using 1
      dsimp [w]
      omega
    exact (Nat.dvd_add_right D.d_n).1 h'
  have sum : 2 * d + v + w = n + (n + a) + s := by dsimp [v, w, s]; omega
  have eq := D.toSiteArrays.sites (s := s) (u := 2 * d) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have old : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D Idiv (by omega) nz
    omega
  have oldv : SiteArrays.oldLeg X Y n a v w (2 * d) = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w (2 * d) v = 0 := D.toSiteArrays.old_off ow _
  have oldu : SiteArrays.oldLeg X Y n a (2 * d) v w = 0 :=
    collision_old_inactive D Idiv (by omega) old v w
  have L := next_high_active_lower D post norm ae
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    swap
    · exact next_high_grid_history D post norm ae ed Idiv (by omega) (by omega)
        g g0 gs v w ov ow (by omega) (by omega) sum
    obtain ⟨m, hm⟩ : d ∣ n - 2 * d := Nat.dvd_sub D.d_n Idiv
    rw [Nat.mul_comm d m] at hm
    have op : ¬d ∣ (0 : ℕ) + s := by
      simpa [s, Nat.add_assoc, Nat.dvd_add_right dvd_rfl] using da1
    have slide := iterate_step (h := s)
      (fun i => next_high_step D post norm norm_next ae ed (j := i))
      m 0 (by simpa [v] using ov) op (by omega)
    have e1 : X v (n + a + s - 0 - v) = X (n + a - 0) (0 + s) := by
      rw [show n + a - 0 = v by omega, show n + a + s - 0 - v = 0 + s by omega]
    have e2 : X w (n + a + s - 0 - w) =
        -X (n + a - (0 + m * d)) (0 + m * d + s) := by
      rw [D.X_skew,
        show n + a + s - 0 - w = n + a - (0 + m * d) by dsimp [s, w]; omega,
        show w = 0 + m * d + s by dsimp [s, w]; omega]
    rw [e1, e2, slide, add_neg_cancel, mul_zero]
  have fv : X v (n + a - v) = 0 := by
    rw [show n + a - v = 0 by dsimp [v]; omega, D.toSiteArrays.X_axis]
  have fw : X w (n + a - w) = 0 := by
    have value := D.values (d - 1) (by omega) (by omega)
    have cast : ((d - 1 : ℕ) : ZMod d) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      simp
    rw [cast, blank, show n + a - (d - 1) = w by dsimp [w]; omega] at value
    rwa [show n + a - w = d - 1 by dsimp [w]; omega]
  have fI : X (2 * d) (n + a - 2 * d) = -F 0 := by
    have value := D.values (n + a - 2 * d) (by omega) (by omega)
    have cast : ((n + a - 2 * d : ℕ) : ZMod d) = a := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add,
        Nat.cast_mul, ZMod.natCast_self, mul_zero, sub_zero]
    rw [show n + a - (n + a - 2 * d) = 2 * d by omega, cast] at value
    have odd := D.cycle.odd 0
    rw [sub_zero] at odd
    rw [odd] at value
    exact value
  have lv : lift Y n s v = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [v, s]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - v).toNat = d + 1 by dsimp [v, s]; omega]
    exact post _ _ (by omega) (by omega)
  have lw : lift Y n s w = Y (2 * d) (n + a + 1 - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [w, s]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - w).toNat = 2 * d by dsimp [w, s]; omega, hw]
  rw [show n + a + s - s - (2 * d) = n + a - 2 * d by omega,
    show n + a + s - s - v = n + a - v by omega,
    show n + a + s - s - w = n + a - w by omega,
    fv, fw, fI, lv, lw] at eq
  simp only [add_zero, zero_add, zero_mul, mul_zero] at eq
  have out := (mul_eq_zero.1 eq).resolve_right (neg_ne_zero.2 zero)
  exact ⟨out, by rw [D.Y_skew, out, neg_zero]⟩

/-- At every higher grade the actual literal-zero split handles the short
grid site when `F(0)≠0`. The regular base is explicit; no private mover is
asserted and the reflected current leg supplies the skew correction. -/
theorem nonzero_high_short_literal [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {b : ℕ} (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    (norm : Y (n - d) (d + (d + b)) = 0)
    (zero : F 0 ≠ 0) (blank : F (-((b - a : ℕ) : ZMod d)) = 0) :
    Y (2 * d) (n + b - d) = 0 ∧ Y (n + b - d) (2 * d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + b with hs
  set v := n + a with hv
  set w := n + b - d with hw
  have Idiv : d ∣ 2 * d := dvd_mul_left d 2
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have da : ¬d ∣ a := fun div => by
    have := Nat.le_of_dvd D.a_pos div
    omega
  have db : ¬d ∣ b := fun div => by
    have := Nat.le_of_dvd (by omega : 0 < b) div
    omega
  have ov : ¬d ∣ v := by
    rw [hv]
    exact fun div => da ((Nat.dvd_add_right D.d_n).1 div)
  have ow : ¬d ∣ w := by
    intro div
    apply db
    have h := dvd_add div (dvd_rfl : d ∣ d)
    have h' : d ∣ n + b := by
      convert h using 1
      dsimp [w]
      omega
    exact (Nat.dvd_add_right D.d_n).1 h'
  have sum : 2 * d + v + w = n + (n + a) + s := by dsimp [v, w, s]; omega
  have eq := D.toSiteArrays.sites (s := s) (u := 2 * d) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have old : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have h := first_high_active_fit D Idiv (by omega) nz
    omega
  have oldv : SiteArrays.oldLeg X Y n a v w (2 * d) = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w (2 * d) v = 0 := D.toSiteArrays.old_off ow _
  have oldu : SiteArrays.oldLeg X Y n a (2 * d) v w = 0 :=
    collision_old_inactive D Idiv (by omega) old v w
  have L := later_high_active_lower D ab be prior
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    swap
    · exact zero_high_grid_history D ab be ed prior Idiv (by omega) (by omega)
        g g0 gs v w ov ow (by omega) (by omega) sum
    obtain ⟨m, hm⟩ : d ∣ n - 2 * d := Nat.dvd_sub D.d_n Idiv
    rw [Nat.mul_comm d m] at hm
    have op : ¬d ∣ (0 : ℕ) + s := by
      simpa [s, Nat.dvd_add_right dvd_rfl] using db
    have slide := iterate_step (h := s)
      (fun i => zero_high_step D post ab be ed prior base norm (j := i))
      m 0 (by simpa [v] using ov) op (by omega)
    have e1 : X v (n + a + s - 0 - v) = X (n + a - 0) (0 + s) := by
      rw [show n + a - 0 = v by omega, show n + a + s - 0 - v = 0 + s by omega]
    have e2 : X w (n + a + s - 0 - w) =
        -X (n + a - (0 + m * d)) (0 + m * d + s) := by
      rw [D.X_skew,
        show n + a + s - 0 - w = n + a - (0 + m * d) by dsimp [s, w]; omega,
        show w = 0 + m * d + s by dsimp [s, w]; omega]
    rw [e1, e2, slide, add_neg_cancel, mul_zero]
  have fv : X v (n + a - v) = 0 := by
    rw [show n + a - v = 0 by dsimp [v]; omega, D.toSiteArrays.X_axis]
  have fw : X w (n + a - w) = 0 := by
    have value := D.values (d - (b - a)) (by omega) (by omega)
    have cast : ((d - (b - a) : ℕ) : ZMod d) = -((b - a : ℕ) : ZMod d) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [cast, blank, show n + a - (d - (b - a)) = w by dsimp [w]; omega] at value
    rwa [show n + a - w = d - (b - a) by dsimp [w]; omega]
  have fI : X (2 * d) (n + a - 2 * d) = -F 0 := by
    have value := D.values (n + a - 2 * d) (by omega) (by omega)
    have cast : ((n + a - 2 * d : ℕ) : ZMod d) = a := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add,
        Nat.cast_mul, ZMod.natCast_self, mul_zero, sub_zero]
    rw [show n + a - (n + a - 2 * d) = 2 * d by omega, cast] at value
    have odd := D.cycle.odd 0
    rw [sub_zero] at odd
    rw [odd] at value
    exact value
  have lv : lift Y n s v = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [v, s]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - v).toNat = d + (b - a) by dsimp [v, s]; omega]
    exact post _ _ (by omega) (by omega)
  have lw : lift Y n s w = Y (2 * d) (n + b - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [w, s]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - w).toNat = 2 * d by dsimp [w, s]; omega, hw]
  rw [show n + a + s - s - (2 * d) = n + a - 2 * d by omega,
    show n + a + s - s - v = n + a - v by omega,
    show n + a + s - s - w = n + a - w by omega,
    fv, fw, fI, lv, lw] at eq
  simp only [add_zero, zero_add, zero_mul, mul_zero] at eq
  have out := (mul_eq_zero.1 eq).resolve_right (neg_ne_zero.2 zero)
  exact ⟨out, by rw [D.Y_skew, out, neg_zero]⟩

 
/-- At symbolic grades `d+b` with `a<b`, the genuinely wide inactive
grid test needs no condition on `F(0)`: the shift is already different
from the pulse offset. -/
theorem high_inactive_wide_all_phases [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {b : ℕ} (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    (norm : Y (n - d) (d + (d + b)) = 0)
    {I : ℕ} (dI : d ∣ I) (I3 : 3 * d ≤ I) (In : I < n)
    (old : X I (n - I) = 0) : Y I (n + (d + b) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + b with hs
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have off_s : (s : ZMod d) ≠ 0 := by
    intro h
    have z : (b : ZMod d) = 0 := by simpa [s, Nat.cast_add] using h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < b) div
    omega
  have nontriv : (s : ZMod d) ≠ a := by
    intro h
    have z : (b : ZMod d) = a := by simpa [s, Nat.cast_add] using h
    have div : d ∣ b - a := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), z, sub_self]
    have := Nat.le_of_dvd (by omega : 0 < b - a) div
    omega
  have L := later_high_active_lower D ab be prior
  have regular : ∀ i : ℕ, 0 < i → i + s < n + 2 * a → i ≤ n + a →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0 := by
    intro i i0 room iA r1 r2
    exact L.regular_vanish (by omega) D.cycle D.values base i0 room iA r1 r2
  have out := L.grid_vanish (by omega) D.X_below D.cycle D.values off_s (Or.inl nontriv)
    regular dI (by omega) (by omega) old
    (zero_high_grid_history D ab be ed prior dI (by omega) In) (by
      intro j j0 jd r1 r2
      have jA : j ≤ n + a := by omega
      have oj : ¬d ∣ n + a - j := fun c => by
        have h := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_sub jA, Nat.cast_add, n0, zero_add, sub_eq_zero] at h
        exact r1 h.symm
      have opart : ¬d ∣ j + s := fun c => by
        have h := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_add] at h
        exact r2 (by linear_combination h)
      obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub D.d_n dI
      rw [Nat.mul_comm d m] at hm
      have it := iterate_step (h := s)
        (fun j => zero_high_step D post ab be ed prior base norm (j := j))
        m j oj opart (by omega)
      rwa [show n + a - (j + m * d) = I + a - j by omega,
        show j + m * d + s = n + s + j - I by omega] at it)
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - I).toNat = n + s - I by omega] at out
  rw [D.Y_skew, out, neg_zero]

 
/-- For nonzero phase, the symbolic mixed/grid step is fully discharged
once the genuine regular base and fresh normalization are available. -/
theorem nonzero_high_support_of_base [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {b : ℕ} (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : F (-((b - a : ℕ) : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    (norm : Y (n - d) (d + (d + b)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + b)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have gridzero : ∀ I, d ∣ I → I ≠ d → I ≤ n + (d + b) →
      Y I (n + (d + b) - I) = 0 := by
    intro I dI Id Is
    rcases Nat.lt_or_ge n I with nI | In
    · have h : d ≤ I - n := Nat.le_of_dvd (by omega) (Nat.dvd_sub dI D.d_n)
      rw [D.Y_skew, D.below _ I (by omega), neg_zero]
    rcases Nat.eq_zero_or_pos I with iz | ip
    · rw [iz]
      exact D.below 0 _ (by omega)
    rcases In.lt_or_eq with Il | eq
    swap
    · subst I
      rw [show n + (d + b) - n = d + b by omega, D.Y_skew,
        post (d + b) n (by omega) (by omega), neg_zero]
    by_cases short : I = 2 * d
    · subst I
      have out := (nonzero_high_short_literal D post ab be ed prior base norm zero blank).1
      rwa [show n + (d + b) - 2 * d = n + b - d by omega]
    by_cases active : X I (n - I) = 0
    swap
    · exact zero_high_old_active D post ab be ed prior dI Il active
    have I3 : 3 * d ≤ I := by
      obtain ⟨m, hm⟩ := dI
      have m3 : 3 ≤ m := by
        by_contra h
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp at hm
          omega
        · simp at hm
          omega
        · have eq : I = 2 * d := by simpa [Nat.mul_comm] using hm
          exact short eq
      have v := Nat.mul_le_mul_left d m3
      rw [← hm] at v
      omega
    exact high_inactive_wide_all_phases D post ab be ed prior base norm dI I3 Il active
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · apply ne
    have h := gridzero x dx none.1 (by omega)
    rwa [show n + (d + b) - x = q by omega] at h
  by_cases dq : d ∣ q
  · apply ne
    have h := gridzero q dq none.2 (by omega)
    rw [show n + (d + b) - q = x by omega] at h
    rw [D.Y_skew, h, neg_zero]
  exact ne (zero_high_off_off D post ab be ed prior base sum dx dq)

 
/-- The two earlier responses in the fitted noncollision station cancel
without assuming the current multiplier is nonzero. -/
theorem nonzero_short_general_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 ≠ d)
    (zero : F 0 ≠ 0) (blank : F (-(1 : ZMod d)) = 0) :
    Y (n - 2 * d) (2 * d) *
        (X n (d + (2 * a + 1)) + X (n + 2 * a + 1 - d) (2 * d)) +
      Y d (n + 2 * a + 1 - d) * (X (2 * d) (n - d) + X n d) = 0 := by
  have eq := nonzero_short_general_station D post norm ae ed collision
  have short := nonzero_short_literal_zero D post norm norm_next ae ed zero blank
  rw [short.2, zero_mul, add_zero] at eq
  exact eq

/-- In the narrow band, an active leading coefficient pays the precise
current-list response requested by the noncollision station. -/
theorem nonzero_short_narrow_grid_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d)
    (zero : F 0 ≠ 0) (lead : Y (n - 2 * d) (2 * d) ≠ 0)
    (blank1 : F (-(1 : ZMod d)) = 0)
    (blank : F (-((a + 1 : ℕ) : ZMod d)) = 0) :
    X n (d + (2 * a + 1)) + X (n + 2 * a + 1 - d) (2 * d) = 0 := by
  have := D.a_pos
  have short := (nonzero_short_literal_zero D post norm norm_next (by omega) ed zero blank1).1
  have prod := (nonzero_short_narrow_iff D post norm wide ed blank zero).1 short
  exact (mul_eq_zero.1 prod).resolve_left lead

/-- The doubled-grid collision's two earlier responses cancel as a
consequence of the same literal-zero probe. -/
theorem nonzero_short_collision_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 = d)
    (zero : F 0 ≠ 0) (blank : F (-(1 : ZMod d)) = 0) :
    Y (n - 2 * d) (2 * d) * X n (2 * d) +
      Y d n * X (2 * d) (n - d) = 0 := by
  have short := (nonzero_short_literal_zero D post norm norm_next ae ed zero blank).1
  exact (nonzero_short_collision_iff D post norm ae ed collision zero).1 short

 
/-- Full support at the first next grade for nonzero zero phase, without
a geometric width assumption or a private-mover premise. -/
theorem nonzero_next_support_literal [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (zero : F 0 ≠ 0) (blank : F (-(1 : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.M4
  have short := nonzero_short_literal_zero D post norm norm_next ae ed zero blank
  by_cases xs : x = 2 * d
  · subst x
    have qval : q = n + a + 1 - d := by omega
    exact absurd (by rw [qval]; exact short.1) ne
  by_cases qs : q = 2 * d
  · subst q
    have xval : x = n + a + 1 - d := by omega
    exact absurd (by rw [xval]; exact short.2) ne
  exact next_high_support_except_short D post norm norm_next ae ed sum xs qs ne

/-- Both zero-phase cases give the same first next-grade support under the
actual `-1` blank, with both fresh normalizations explicit. -/
theorem next_support_all_phases [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (blank : F (-(1 : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  by_cases zero : F 0 = 0
  · exact next_high_support_zero D post norm norm_next ae ed zero blank sum ne
  · exact nonzero_next_support_literal D post norm norm_next ae ed zero blank sum ne

 
/-- In the nonzero branch, the symbolic induction through `d+e` requires
only the genuine remaining short regular-base sites and fresh normalizations. -/
theorem nonzero_high_through_of_short [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (norms : ∀ b, a ≤ b → b ≤ e → Y (n - d) (d + (d + b)) = 0)
    (short : ∀ b, a + 2 ≤ b → b ≤ e → ∀ i : ℕ,
      0 < i → i ≤ d → d + a ≤ i + b →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0) :
    ∀ b, a ≤ b → b ≤ e → ∀ x q,
      x + q = n + (d + b) → Y x q ≠ 0 → x = d ∨ q = d := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro ab be x q sum ne
    by_cases eq : b = a
    · subst b
      exact first_high_support D post (norms a (by omega) (by omega)) sum ne
    have strict : a < b := by omega
    by_cases next : b = a + 1
    · subst b
      have first : Y (n - d) (d + (d + a)) = 0 := norms a (by omega) (by omega)
      have second : Y (n - d) (d + (d + a + 1)) = 0 := by
        have h := norms (a + 1) (by omega) (by omega)
        simpa [Nat.add_assoc] using h
      exact next_support_all_phases D post first second (by omega) ed
        (by simpa using blank 1 (by omega) (by omega)) (by simpa [Nat.add_assoc] using sum) ne
    have prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
        x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
      intro g lo hi x q total nz
      have sub : g - d < b := by omega
      have goal := ih (g - d) sub (by omega) (by omega) x q
      apply goal
      · convert total using 1
        omega
      · exact nz
    have small := zero_high_base D post strict be ed (short b (by omega) be)
    exact nonzero_high_support_of_base D post strict be ed zero
      (blank (b - a) (by omega) (by omega)) prior small (norms b ab be) sum ne

 
/-- In the narrow band the requested grid-list equality holds on the
successively normalized actual arrays whenever the leading coefficient is
nonzero. Both used blanks are taken from the actual negative interval. -/
theorem normalized_nonzero_narrow_history [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d)
    (zero : F 0 ≠ 0) (lead : Y (n - 2 * d) (2 * d) ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j) ∧
      Y' (n - d) (d + (d + a)) = 0 ∧
      Y' (n - d) (d + (d + a + 1)) = 0 ∧
      X' n (d + (2 * a + 1)) + X' (n + 2 * a + 1 - d) (2 * d) = 0 := by
  have := D.a_pos
  have := D.M4
  obtain ⟨X', Y', chain, data, post', norms, keep⟩ :=
    fresh_chain_prefix D post ed 1 (by omega)
  have norm0 := norms a (by omega) (by omega)
  have norm1 : Y' (n - d) (d + (d + a + 1)) = 0 := by
    have h := norms (a + 1) (by omega) (by omega)
    simpa [Nat.add_assoc] using h
  have lead' : Y' (n - 2 * d) (2 * d) ≠ 0 := by
    rwa [(keep (n - 2 * d) (2 * d) (by omega)).2]
  refine ⟨X', Y', chain, data, post', keep, norm0, norm1, ?_⟩
  exact nonzero_short_narrow_grid_history data post' norm0 norm1 wide ed zero lead'
    (by simpa using blank 1 (by omega) (by omega))
    (blank (a + 1) (by omega) (by omega))

 
/-- The actual common normalization chain yields full next-grade support
in both phase cases, without any short-site or grid-history hypothesis. -/
theorem normalized_next_support_all_phases [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ae : a < e) (ed : e < d) (blank : F (-(1 : ZMod d)) = 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j) ∧
      Y' (n - d) (d + (d + a)) = 0 ∧
      Y' (n - d) (d + (d + a + 1)) = 0 ∧
      ∀ x q, x + q = n + (d + a + 1) → Y' x q ≠ 0 → x = d ∨ q = d := by
  obtain ⟨X', Y', chain, data, post', norms, keep⟩ :=
    fresh_chain_prefix D post ed 1 (by omega)
  have norm0 := norms a (by omega) (by omega)
  have norm1 : Y' (n - d) (d + (d + a + 1)) = 0 := by
    have h := norms (a + 1) (by omega) (by omega)
    simpa [Nat.add_assoc] using h
  exact ⟨X', Y', chain, data, post', keep, norm0, norm1,
    fun _ _ sum ne => next_support_all_phases data post' norm0 norm1 ae ed blank sum ne⟩

 
end SkewExistenceAyb.FirstGrid
