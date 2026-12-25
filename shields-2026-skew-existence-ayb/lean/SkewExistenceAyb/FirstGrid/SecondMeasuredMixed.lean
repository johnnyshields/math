/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.SecondMeasuredGrade

/-!
# Mixed grid sites at the second higher grade (`subsec:first-grid`)

All probes use the actual fitted positions. The fresh current normalization
is retained wherever the current regular slide is used.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- On a fitted grid leg, the entire positive earlier history cancels.
The grade-`d` term uses the established grade-`a+2` regular shifts. -/
theorem second_grid_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {I : ℕ} (dI : d ∣ I) (_I2 : 2 * d ≤ I) (In : I < n) :
    ∀ g, 0 < g → g < d + (a + 2) → ∀ v w, ¬d ∣ v → ¬d ∣ w →
      v ≤ n + a → w ≤ n + a → I + v + w = n + (n + a) + (d + (a + 2)) →
      lift Y n g I * (X v (n + a + (d + (a + 2)) - g - v) +
        X w (n + a + (d + (a + 2)) - g - w)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  intro g g0 gs v w ov ow vA wA sum
  have val : lift Y n g I = Y (n + g - I) I := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - I).toNat = n + g - I by omega]
  have cap : g ≠ d → (n + g - I = d ∨ I = d) → False := by
    intro gd h
    rcases h with h | h
    swap
    · omega
    have h1 : d ∣ g := by
      have : d ∣ n + g := by
        rw [show n + g = I + d by omega]
        exact dvd_add dI dvd_rfl
      exact (Nat.dvd_add_right D.d_n).1 this
    obtain ⟨m, hm⟩ := h1
    have m2 : m < 2 := by
      by_contra q
      have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
      omega
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · omega
    · exact gd (by rw [hm, Nat.mul_one])
  rcases lt_trichotomy g d with gd | ge | gd
  · refine mul_eq_zero_of_left ?_ _
    rw [val]
    by_contra nz
    exact cap (by omega) ((D.toTiedData.settled g0 gd).support _ _ (by omega) nz).2
  · subst g
    refine mul_eq_zero_of_right _ ?_
    set j := n + a - v with hj
    obtain ⟨m, hm⟩ : d ∣ n - I + d := dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl
    rw [Nat.mul_comm d m] at hm
    have oj : ¬d ∣ n + a - j := by rwa [show n + a - j = v by omega]
    have opart : ¬d ∣ j + (a + 2) := fun c => by
      refine ow ?_
      rw [show w = (j + (a + 2)) + (n - I + d) by omega]
      exact dvd_add c (dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl)
    have it := iterate_step (h := a + 2)
      (D.toTiedData.settled (h := a + 2) (by omega) (by omega)).regular m j oj opart (by omega)
    have e1 : X v (n + a + (d + (a + 2)) - d - v) = X (n + a - j) (j + (a + 2)) := by
      congr 1 <;> omega
    have e2 : X w (n + a + (d + (a + 2)) - d - w) =
        -X (n + a - (j + m * d)) (j + m * d + (a + 2)) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [e1, e2, it, add_neg_cancel]
  · refine mul_eq_zero_of_left ?_ _
    rw [val]
    by_contra nz
    by_cases before : g < d + a
    · exact cap (by omega) ((D.upper gd before).1 _ _ (by omega) nz)
    · exact cap (by omega) (prior g (by omega) gs _ _ (by omega) nz)

/-- The actual short probe `(2d,n+a-j,n+a-k)`, with `j+k=d-2`.
Both small legs are proper and private; no wide-site fit is used. -/
theorem second_short_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    {j : ℕ} (j0 : 0 < j) (fit : j + 2 < d)
    (ja : (j : ZMod d) ≠ a)
    (jpartner : (j : ZMod d) ≠ -((d + (a + 2) : ℕ) : ZMod d))
    (move : F j ≠ F ((j : ZMod d) + ((d + (a + 2) : ℕ) : ZMod d))) :
    Y (2 * d) (n + a + 2 - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + (a + 2) with hs
  set k := d - 2 - j with hk
  set v := n + a - j with hv
  set w := n + a - k with hw
  have Idiv : d ∣ 2 * d := dvd_mul_left d 2
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have ck : (k : ZMod d) = (a : ZMod d) - s - j := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
    dsimp [s]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have nk : (k : ZMod d) ≠ a := fun h => jpartner (by linear_combination ck - h)
  have prior := two_grade_prior D post norm norm_next (by omega) ed (Or.inl ⟨zero, blank1⟩)
  have L := later_high_active_lower D (b := a + 2) (by omega) two prior
  have off : ∀ i : ℕ, i ≤ n + a → (i : ZMod d) ≠ a → ¬d ∣ n + a - i := by
    intro i bound ne div
    have h := (ZMod.natCast_eq_zero_iff _ _).2 div
    rw [Nat.cast_sub bound, Nat.cast_add, n0, zero_add, sub_eq_zero] at h
    exact ne h.symm
  have ov : ¬d ∣ v := by rw [hv]; exact off j (by omega) ja
  have ow : ¬d ∣ w := by rw [hw]; exact off k (by omega) nk
  have sum : 2 * d + v + w = n + (n + a) + s := by dsimp [s]; omega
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
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    swap
    · exact second_grid_history D two ed prior Idiv (by omega) (by omega)
        g g0 gs v w ov ow (by omega) (by omega) sum
    obtain ⟨m, hm⟩ : d ∣ n - 2 * d := Nat.dvd_sub D.d_n Idiv
    rw [Nat.mul_comm d m] at hm
    have op : ¬d ∣ j + s := by
      intro div
      have h := (ZMod.natCast_eq_zero_iff _ _).2 div
      rw [Nat.cast_add] at h
      exact jpartner (by linear_combination h)
    have slide := iterate_step (h := s)
      (fun i => second_zero_step D post norm norm_next norm_second two ed zero blank1 (j := i))
      m j ov op (by omega)
    have e1 : X v (n + a + s - 0 - v) = X (n + a - j) (j + s) := by
      rw [show n + a - j = v by omega, show n + a + s - 0 - v = j + s by omega]
    have e2 : X w (n + a + s - 0 - w) =
        -X (n + a - (j + m * d)) (j + m * d + s) := by
      rw [D.X_skew,
        show n + a + s - 0 - w = n + a - (j + m * d) by dsimp [s]; omega,
        show w = j + m * d + s by dsimp [s]; omega]
    rw [e1, e2, slide, add_neg_cancel, mul_zero]
  have rj : (j : ZMod d) ≠ a - s := by
    intro h
    have div : d ∣ j + 2 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
      dsimp [s] at h
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have z := Nat.eq_zero_of_dvd_of_lt div (by omega : j + 2 < d)
    omega
  have rk : (k : ZMod d) ≠ a - s := by
    intro h
    have z : (j : ZMod d) = 0 := by linear_combination ck - h
    exact (Nat.not_dvd_of_pos_of_lt j0 (by omega)) ((ZMod.natCast_eq_zero_iff _ _).1 z)
  have base := second_zero_base D post norm norm_next two ed zero blank1
  have zv : lift Y n s v = 0 := L.regular_vanish (by omega) D.cycle D.values base
    j0 (by omega) (by omega) ja rj
  have zw : lift Y n s w = 0 := L.regular_vanish (by omega) D.cycle D.values base
    (i := k) (by omega) (by omega) (by omega) nk rk
  have fv : X v (n + a - v) = F j := by
    rw [hv, show n + a - (n + a - j) = j by omega, D.values j j0 (by omega)]
  have fw : X w (n + a - w) = -F ((j : ZMod d) + s) := by
    rw [hw, show n + a - (n + a - k) = k by omega, D.values k (by omega) (by omega), ck,
      show (a : ZMod d) - s - j = a - (j + s) by ring, D.cycle.odd]
  rw [show n + a + s - s - v = n + a - v by omega,
    show n + a + s - s - w = n + a - w by omega, zv, zw, zero_mul, zero_mul,
    add_zero, add_zero, fv, fw, ← sub_eq_add_neg] at eq
  have out := (mul_eq_zero.1 eq).resolve_right (sub_ne_zero.2 move)
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - (2 * d : ℕ)).toNat = n + a + 2 - d by dsimp [s]; omega] at out
  rw [D.Y_skew, out, neg_zero]

 
/-- The two genuine paired blanks force a moving representative inside the
short aperture; both orientations of `I=2d` then vanish. -/
theorem second_short_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    (blank2 : F (-(2 : ZMod d)) = 0) :
    Y (2 * d) (n + a + 2 - d) = 0 ∧
      Y (n + a + 2 - d) (2 * d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    omega
  have s0 : ((d + (a + 2) : ℕ) : ZMod d) ≠ 0 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < a + 2) h
    omega
  have pos1 : F ((a : ZMod d) + 1) = 0 := by
    have odd := D.cycle.odd (-1)
    rw [sub_neg_eq_add, blank1, neg_zero] at odd
    exact odd
  have pos2 : F ((a : ZMod d) + 2) = 0 := by
    have odd := D.cycle.odd (-2)
    rw [sub_neg_eq_add, blank2, neg_zero] at odd
    exact odd
  obtain ⟨x, xa, xn, xlast, move⟩ := moving_exists D.cycle a0 s0 (Or.inr zero)
  have x0 : x ≠ 0 := by
    intro h
    apply move
    rw [h, zero_add, zero]
    simpa using pos2.symm
  have xneg1 : x ≠ -1 := by
    intro h
    apply move
    rw [h, blank1]
    have phase : (-1 : ZMod d) + ((d + (a + 2) : ℕ) : ZMod d) = a + 1 := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [phase, pos1]
  have xpos : 0 < x.val := by
    by_contra h
    exact x0 ((ZMod.val_eq_zero x).1 (by omega))
  have xfit : x.val + 2 < d := by
    have lt := ZMod.val_lt x
    by_contra h
    rcases (show x.val = d - 1 ∨ x.val = d - 2 by omega) with val | val
    · apply xneg1
      rw [← ZMod.natCast_zmod_val x, val, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      simp
    · apply xlast
      have cast : x = -2 := by
        rw [← ZMod.natCast_zmod_val x, val, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        norm_num
      rw [cast]
      push_cast
      rw [ZMod.natCast_self]
      ring
  have out := second_short_private D post norm norm_next norm_second two ed zero blank1
    (j := x.val) xpos xfit (by simpa using xa) (by simpa using xn) (by simpa using move)
  exact ⟨out, by rw [D.Y_skew, out, neg_zero]⟩

 
/-- Every genuinely wide inactive interior grid site vanishes, with the
actual grade-`a+2` history and the fitted current regular slide. -/
theorem second_inactive_wide_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    {I : ℕ} (dI : d ∣ I) (I3 : 3 * d ≤ I) (In : I < n)
    (old : X I (n - I) = 0) :
    Y I (n + (d + (a + 2)) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + (a + 2) with hs
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have off_s : (s : ZMod d) ≠ 0 := by
    intro h
    have z : ((a + 2 : ℕ) : ZMod d) = 0 := by
      simpa [s, Nat.cast_add] using h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < a + 2) div
    omega
  have prior := two_grade_prior D post norm norm_next (by omega) ed (Or.inl ⟨zero, blank1⟩)
  have L := later_high_active_lower D (b := a + 2) (by omega) two prior
  have base := second_zero_base D post norm norm_next two ed zero blank1
  have regular : ∀ i : ℕ, 0 < i → i + s < n + 2 * a → i ≤ n + a →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0 := by
    intro i i0 room iA r1 r2
    exact L.regular_vanish (by omega) D.cycle D.values base i0 room iA r1 r2
  have out := L.grid_vanish (by omega) D.X_below D.cycle D.values off_s (Or.inr zero)
    regular dI (by omega) (by omega) old
    (second_grid_history D two ed prior dI (by omega) In) (by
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
        (fun j => second_zero_step D post norm norm_next norm_second two ed zero blank1 (j := j))
        m j oj opart (by omega)
      rwa [show n + a - (j + m * d) = I + a - j by omega,
        show j + m * d + s = n + s + j - I by omega] at it)
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - I).toNat = n + s - I by omega] at out
  rw [D.Y_skew, out, neg_zero]

 
/-- The grade-two list is constant on its fitted grid stations; this is
the settled singular read at comparison grade `a+2`. -/
theorem second_two_grid [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (two : a + 2 ≤ e) (ed : e < d)
    {u : ℕ} (du : d ∣ u) (d_u : d ≤ u) (un : u ≤ n) :
    X u (n + a + 2 - u) = X n (a + 2) := by
  have := D.a_pos
  have := D.M4
  obtain ⟨i, hi⟩ : d ∣ n - u := Nat.dvd_sub D.d_n du
  rw [Nat.mul_comm d i] at hi
  have iM : i < M := by
    by_contra c
    have mul := Nat.mul_le_mul_right d (show M ≤ i by omega)
    have nm : M * d ≤ i * d := by simpa [Nat.mul_comm] using mul
    have grid := D.grid
    omega
  have h := (D.toTiedData.settled (h := a + 2) (by omega) (by omega)).singular 2
    (by omega) (by omega) i iM
  rw [show n - i * d = u by omega, show a + i * d + 2 = n + a + 2 - u by omega] at h
  exact h

/-- The two grade-`d` responses in the actual old-active triple cancel
using the grade-two grid list. -/
theorem second_active_grade_d [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (two : a + 2 ≤ e) (ed : e < d)
    {I : ℕ} (dI : d ∣ I) (I2 : 2 * d ≤ I) (In : I < n) :
    X n (n + a + 2 - n) + X (n + (d + (a + 2)) - I)
        (n + a + 2 - (n + (d + (a + 2)) - I)) = 0 ∧
      X I (n + a + 2 - I) + X (n + (d + (a + 2)) - I)
        (n + a + 2 - (n + (d + (a + 2)) - I)) = 0 := by
  have := D.a_pos
  have := D.M4
  have lower : d ∣ I - d := Nat.dvd_sub dI dvd_rfl
  have g1 := second_two_grid D two ed dI (by omega) (by omega)
  have g2 := second_two_grid D two ed lower (by omega) (by omega)
  have other : X (n + (d + (a + 2)) - I) (n + a + 2 - (n + (d + (a + 2)) - I)) =
      -X n (a + 2) := by
    rw [D.X_skew, show n + a + 2 - (n + (d + (a + 2)) - I) = I - d by omega,
      show n + (d + (a + 2)) - I = n + a + 2 - (I - d) by omega, g2]
  rw [show n + a + 2 - n = a + 2 by omega, g1, other, add_neg_cancel]
  exact ⟨rfl, rfl⟩

 
/-- The fitted old-active triple `(I,n,n+s-I)` eliminates both orientations
at every old-active interior grid site. -/
theorem second_old_active [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {I : ℕ} (dI : d ∣ I) (In : I < n) (act : X I (n - I) ≠ 0) :
    Y I (n + (d + (a + 2)) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have := D.fit
  have Ibig := first_high_active_fit D dI In act
  set s := d + (a + 2) with hs
  set z := n + s - I with hz
  have oz : ¬d ∣ z := by
    intro dz
    have v : d ∣ n + d + (a + 2) := by
      have v := dvd_add dz dI
      rwa [show z + I = n + d + (a + 2) by omega] at v
    have da : d ∣ a + 2 := (Nat.dvd_add_right (dvd_add D.d_n dvd_rfl)).1 v
    have := Nat.le_of_dvd (by omega : 0 < a + 2) da
    omega
  have zA : z ≤ n + a := by omega
  have sum : I + n + z = n + (n + a) + (d + 2) := by omega
  have eq := D.toSiteArrays.sites (s := d + 2) (u := I) (v := n) (w := z)
    (by omega) (by omega) zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have supp : ∀ g, 0 < g → g < d + 3 → g ≠ d → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
    intro g g0 gs gd x q total nz
    rcases lt_or_gt_of_ne gd with lt | gt
    · exact ((D.toTiedData.settled g0 lt).support x q total nz).2
    · by_cases small : g < d + a
      · exact (D.upper gt small).1 x q total nz
      · exact prior g (by omega) (by omega) x q total nz
  have gI : ∀ g ≤ d + 2, g ≠ d → lift Y n g I = 0 := by
    intro g gs gd
    rw [entry g I (by omega)]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · rw [Nat.add_zero, D.Y_skew, D.disjoint I (n - I) (by omega) act, neg_zero]
    by_contra nz
    rcases supp g g0 (by omega) gd _ _ (by omega) nz with h | h
    · have gdiv : d ∣ g := by
        have v : d ∣ n + g := by
          rw [show n + g = I + d by omega]
          exact dvd_add dI dvd_rfl
        exact (Nat.dvd_add_right D.d_n).1 v
      obtain ⟨m, hm⟩ := gdiv
      have m2 : m < 2 := by
        by_contra c
        have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
        omega
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · omega
      · exact gd (by rw [hm, Nat.mul_one])
    · omega
  have gn : ∀ g ≤ d + 2, g ≠ d → lift Y n g n = 0 := by
    intro g gs gd
    rw [entry g n (by omega), show n + g - n = g by omega]
    by_cases below : g < d
    · exact D.below g n below
    by_contra nz
    rcases supp g (by omega) (by omega) gd g n (by omega) nz with h | h <;> omega
  have gz : ∀ g ≤ d + 2, lift Y n g z = 0 := by
    intro g gs
    rcases Nat.lt_or_ge (n + g) z with c | c
    · unfold lift zEntry
      rw [ite_eq_right (by omega)]
    rw [entry g z c]
    by_contra nz
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · have dv := D.lead _ _ (by omega) nz
      have other : d ∣ z := by
        have v := Nat.dvd_sub D.d_n dv
        rwa [show n - (n + 0 - z) = z by omega] at v
      exact oz other
    by_cases gd : g = d
    · subst g
      exact oz (D.grid_at_d (by omega) nz).2
    rcases supp g g0 (by omega) gd _ _ (by omega) nz with cap | cap
    · have div : d ∣ I - 2 * d := Nat.dvd_sub dI (dvd_mul_left d 2)
      have iz : I - 2 * d = 0 := Nat.eq_zero_of_dvd_of_lt div (by omega)
      omega
    · exact oz (cap ▸ dvd_rfl)
  have gdterm := second_active_grade_d D two ed dI (by omega) In
  have history : ∀ g, g ≤ d + 2 →
      lift Y n g I * (X n (n + a + (d + 2) - g - n) + X z (n + a + (d + 2) - g - z)) +
      lift Y n g n * (X I (n + a + (d + 2) - g - I) + X z (n + a + (d + 2) - g - z)) +
      lift Y n g z * (X I (n + a + (d + 2) - g - I) + X n (n + a + (d + 2) - g - n)) = 0 := by
    intro g gs
    by_cases gd : g = d
    · subst g
      rw [gz d (by omega), zero_mul, add_zero,
        show n + a + (d + 2) - d - n = n + a + 2 - n by omega,
        show n + a + (d + 2) - d - I = n + a + 2 - I by omega,
        show n + a + (d + 2) - d - z = n + a + 2 - z by omega,
        gdterm.1, gdterm.2, mul_zero, mul_zero, add_zero]
    · rw [gI g gs gd, gn g gs gd, gz g gs, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  rw [sum_eq_zero (fun g hg => history g (by have := mem_range.1 hg; omega)), zero_add] at eq
  have oldz : SiteArrays.oldLeg X Y n a z I n = 0 := D.toSiteArrays.old_off oz _
  have oldn : SiteArrays.oldLeg X Y n a n z I = 0 := collision_old_axis D z I
  have oldI : SiteArrays.oldLeg X Y n a I n z = X I (n - I) * Y I z := by
    unfold SiteArrays.oldLeg
    rw [sum_eq_single (n - I)]
    · have z1 : zEntry Y ((n : ℤ) - (n - I : ℕ)) z = Y I z := by
        unfold zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) - (n - I : ℕ)).toNat = I by omega]
      have z2 : zEntry Y ((z : ℤ) - (n - I : ℕ)) n = 0 := by
        unfold zEntry
        split_ifs with c
        swap
        · rfl
        rw [Int.toNat_natCast, show ((z : ℤ) - (n - I : ℕ)).toNat = s by omega]
        exact post s n (by omega) (by omega)
      rw [z1, z2, add_zero]
    · intro p hp pne
      have := mem_range.1 hp
      by_cases c : X I p = 0
      · rw [c, zero_mul]
      exfalso
      have dp := (D.X_old I p (by omega) c).2
      have np : n ≤ I + p := by
        by_contra b
        exact c (D.X_below _ _ (by omega))
      have q := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub dp (Nat.dvd_sub D.d_n dI))
        (by omega : p - (n - I) < d)
      omega
    · exact fun c => absurd (mem_range.2 (by omega)) c
  rw [oldI, oldn, oldz, add_zero, add_zero] at eq
  exact (mul_eq_zero.1 eq).resolve_left act

 
/-- Full cap support at `d+a+2` in the zero-phase branch, with the two
actual negative blanks and all three fresh normalizations explicit. -/
theorem second_support_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    (blank2 : F (-(2 : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 2))) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.M4
  have prior := two_grade_prior D post norm norm_next (by omega) ed (Or.inl ⟨zero, blank1⟩)
  have gridzero : ∀ I, d ∣ I → d < I → I < n →
      Y I (n + (d + (a + 2)) - I) = 0 := by
    intro I dI Id In
    by_cases short : I = 2 * d
    · subst I
      have out := (second_short_zero D post norm norm_next norm_second two ed zero blank1 blank2).1
      rwa [show n + (d + (a + 2)) - 2 * d = n + a + 2 - d by omega]
    by_cases old : X I (n - I) = 0
    swap
    · exact second_old_active D post two ed prior dI In old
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
    exact second_inactive_wide_zero D post norm norm_next norm_second two ed zero blank1
      dI I3 In old
  rcases second_zero_support_interior_grid D post norm norm_next two ed zero blank1 sum ne with
    cap | cap | ⟨dx, xbig, xn⟩ | ⟨dq, qbig, qn⟩
  · exact Or.inl cap
  · exact Or.inr cap
  · exfalso
    apply ne
    have h := gridzero x dx xbig xn
    rwa [show n + (d + (a + 2)) - x = q by omega] at h
  · exfalso
    apply ne
    have h := gridzero q dq qbig qn
    rw [show n + (d + (a + 2)) - q = x by omega] at h
    rw [D.Y_skew, h, neg_zero]

 
/-- The three measured support grades furnish the full predecessor
contract for `d+a+3`. No current-grade endpoint or normalization is asserted. -/
theorem third_zero_prior [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (three : a + 3 ≤ e) (ed : e < d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    (blank2 : F (-(2 : ZMod d)) = 0) :
    ∀ g, d + a ≤ g → g < d + (a + 3) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
  intro g lo hi x q sum ne
  by_cases eq : g = d + a
  · subst g
    exact first_high_support D post norm sum ne
  by_cases eq : g = d + a + 1
  · subst g
    exact next_high_support_zero D post norm norm_next (by omega) ed zero blank1 sum ne
  have eq : g = d + (a + 2) := by omega
  subst g
  exact second_support_zero D post norm norm_next norm_second (by omega) ed zero blank1 blank2
    sum ne

/-- The next active-only lower package and anchor cancellation are genuine
consequences of the three measured grades. -/
theorem third_zero_inputs [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (three : a + 3 ≤ e) (ed : e < d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    (blank2 : F (-(2 : ZMod d)) = 0) :
    ActiveLowerGrades d n a N (d + (a + 3)) X Y ∧
    (∀ g, 0 < g → g < d + (a + 3) → ∀ v w, ¬d ∣ v → ¬d ∣ w →
      v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + (d + (a + 3)) →
      lift Y n g (n - d) * (X v (n + a + (d + (a + 3)) - g - v) +
        X w (n + a + (d + (a + 3)) - g - w)) = 0) := by
  have prior := third_zero_prior D post norm norm_next norm_second three ed zero blank1 blank2
  exact ⟨later_high_active_lower D (by omega) three prior,
    later_high_anchor D (by omega) three ed prior⟩

 
end SkewExistenceAyb.FirstGrid
