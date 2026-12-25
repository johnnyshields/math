/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.NonzeroShortHistory

/-!
# Nonzero-phase higher-grade base (`subsec:first-grid`)

The small grid-leg probe is used only at actual fitted stations. Its
possible doubled-grid collision and the actual leading multiplier remain
explicit.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P b : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- A fitted grid/private split at an arbitrary higher-grade endpoint.
Earlier actual endpoints are used when the other private leg reaches them.
At the singular boundary `h=a`, its multiplier cancels by oddness. -/
theorem nonzero_high_endpoint_grid [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {h : ℕ} (h0 : 0 < h) (ht : h ≤ b - a)
    (previous : ∀ l, 0 < l → l < h → Y (2 * d + l) (n + b - d - l) = 0)
    (collision : a + b - h ≠ d)
    (active : F a + F (-((b - h : ℕ) : ZMod d)) ≠ 0) :
    Y (2 * d + h) (n + b - d - h) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + b with hs
  set k := d - (b - h) with hk
  set v := n + a - k with hv
  set w := 2 * d + h with hw
  have vk : (k : ZMod d) = -((b - h : ℕ) : ZMod d) := by
    rw [hk, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have ov : ¬d ∣ v := by
    intro div
    have dsum : d ∣ n + (a + b - h) := by
      have t := dvd_add div (dvd_rfl : d ∣ d)
      convert t using 1
      dsimp [v, k]
      omega
    have qdiv : d ∣ a + b - h := (Nat.dvd_add_right D.d_n).1 dsum
    rcases lt_trichotomy (a + b - h) d with lt | eq | gt
    · have z := Nat.eq_zero_of_dvd_of_lt qdiv lt
      omega
    · exact collision eq
    · have rem := Nat.dvd_sub qdiv (dvd_rfl : d ∣ d)
      have z := Nat.eq_zero_of_dvd_of_lt rem (by omega : a + b - h - d < d)
      omega
  have ow : ¬d ∣ w := by
    intro div
    have dh : d ∣ h := by
      have t := Nat.dvd_sub div (dvd_mul_left d 2)
      rwa [show w - 2 * d = h by dsimp [w]; omega] at t
    have := Nat.le_of_dvd h0 dh
    omega
  have sum : n + v + w = n + (n + a) + s := by dsimp [s, v, w, k]; omega
  have eq := D.toSiteArrays.sites (s := s) (u := n) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldn : SiteArrays.oldLeg X Y n a n v w = 0 := collision_old_axis D v w
  have oldv : SiteArrays.oldLeg X Y n a v w n = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w n v = 0 := D.toSiteArrays.old_off ow _
  have L := later_high_active_lower D ab be prior
  have grid_history : ∀ g, g < s →
      lift Y n g n * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0 := by
    intro g gs
    have val : lift Y n g n = Y g n := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - n).toNat = g by omega]
    rcases lt_trichotomy g d with gd | ge | gd
    · rw [val, D.below g n gd, zero_mul]
    · subst g
      refine mul_eq_zero_of_right _ ?_
      have step := (first_high_lower D).step b (by omega) (by omega) v
        (by omega) (by omega) (by
          rw [show n + a + d + b - v = w by dsimp [w, v, k]; omega]
          exact ow)
      rw [show n + a + s - d - v = n + a + b - v by dsimp [s]; omega,
        D.X_skew w,
        show n + a + s - d - w = v - d by dsimp [s, w, v, k]; omega,
        show w = n + a + b - (v - d) by dsimp [w, v, k]; omega,
        step, add_neg_cancel]
    · have z : Y g n = 0 := by
        by_contra nz
        by_cases before : g < d + a
        · rcases (D.upper gd before).1 g n (by omega) nz with h | h <;> omega
        · rcases prior g (by omega) gs g n (by omega) nz with h | h <;> omega
      rw [val, z, zero_mul]
  rw [oldn, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [grid_history g gs, L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
  have fn : X n (n + a - n) = F a := by
    rw [show n + a - n = a by omega]
    have value := D.values a D.a_pos (by omega)
    rwa [show n + a - a = n by omega] at value
  have fv : X v (n + a - v) = F (-((b - h : ℕ) : ZMod d)) := by
    have value := D.values k (by dsimp [k]; omega) (by dsimp [k]; omega)
    rw [hv, show n + a - (n + a - k) = k by dsimp [k]; omega, value, vk]
  have nn : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have fw : X w (n + a - w) = F ((a : ZMod d) - h) := by
    have value := D.values (n + a - w) (by dsimp [w]; omega) (by dsimp [w]; omega)
    have cast : ((n + a - w : ℕ) : ZMod d) = a - h := by
      rw [hw, Nat.cast_sub (by omega), Nat.cast_add, nn, zero_add,
        Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rwa [show n + a - (n + a - w) = w by dsimp [w]; omega, cast] at value
  have ln : lift Y n s n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - n).toNat = s by omega]
    exact post _ _ (by dsimp [s]; omega) (by dsimp [s]; omega)
  have lv : lift Y n s v * (F a + F ((a : ZMod d) - h)) = 0 := by
    rcases lt_trichotomy h a with ha | ha | ha
    · have z : lift Y n s v = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by dsimp [s, v, k]; omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + s - v).toNat = 2 * d + h - a by dsimp [s, v, k]; omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
    · subst h
      have odd := D.cycle.odd 0
      rw [sub_zero] at odd
      rw [sub_self, odd, neg_add_cancel, mul_zero]
    · have z : lift Y n s v = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by dsimp [s, v, k]; omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + s - v).toNat = 2 * d + (h - a) by dsimp [s, v, k]; omega,
          show v = n + b - d - (h - a) by dsimp [v, k]; omega]
        exact previous (h - a) (by omega) (by omega)
      rw [z, zero_mul]
  rw [show n + a + s - s - n = n + a - n by omega,
    show n + a + s - s - v = n + a - v by omega,
    show n + a + s - s - w = n + a - w by omega,
    fn, fv, fw, ln, zero_mul, zero_add, lv, zero_add] at eq
  have out := (mul_eq_zero.1 eq).resolve_right active
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by dsimp [s, w]; omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - w).toNat = n + b - d - h by dsimp [s, w]; omega,
    hw, D.Y_skew] at out
  exact neg_eq_zero.mp out

/-- At the doubled small grid station, the collision endpoint is proved
without choosing a nonexistent private leg or assuming a blank at `-b+h`. -/
theorem nonzero_high_endpoint_collision [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {h : ℕ} (h0 : 0 < h) (_ht : h ≤ b - a)
    (collision : a + b - h = d) (zero : F 0 ≠ 0) :
    Y (2 * d + h) (n + b - d - h) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + b with hs
  set w := 2 * d + h with hw
  have ow : ¬d ∣ w := by
    intro div
    have dh : d ∣ h := by
      have t := Nat.dvd_sub div (dvd_mul_left d 2)
      rwa [show w - 2 * d = h by dsimp [w]; omega] at t
    have := Nat.le_of_dvd h0 dh
    omega
  have sum : n + n + w = n + (n + a) + s := by dsimp [s, w]; omega
  have eq := D.toSiteArrays.sites (s := s) (u := n) (v := n) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldn : SiteArrays.oldLeg X Y n a n n w = 0 := collision_old_axis D n w
  have oldn' : SiteArrays.oldLeg X Y n a n w n = 0 := collision_old_axis D w n
  have oldw : SiteArrays.oldLeg X Y n a w n n = 0 := D.toSiteArrays.old_off ow _
  have lower_w : ∀ g, g < s → lift Y n g w = 0 := by
    intro g gs
    rcases Nat.lt_or_ge (n + g) w with c | c
    · unfold lift zEntry
      rw [ite_eq_right (by omega)]
    have val : lift Y n g w = Y (n + g - w) w := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - w).toNat = n + g - w by omega]
    rw [val]
    by_contra nz
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · have dv := D.lead _ _ (by omega) nz
      have dw : d ∣ w := by
        have z := Nat.dvd_sub D.d_n dv
        rwa [show n - (n + 0 - w) = w by omega] at z
      exact ow dw
    rcases lt_trichotomy g d with gd | ge | gd
    · obtain ⟨_, z | z⟩ := (D.toTiedData.settled g0 gd).support _ _ (by omega) nz
      all_goals dsimp [w] at *; omega
    · subst g
      exact ow (D.grid_at_d (by omega) nz).2
    · by_cases before : g < d + a
      · rcases (D.upper gd before).1 _ _ (by omega) nz with z | z
        all_goals dsimp [w] at *; omega
      · rcases prior g (by omega) gs _ _ (by omega) nz with z | z
        all_goals dsimp [w] at *; omega
  have lower_n : ∀ g, g < s →
      lift Y n g n * (X n (n + a + s - g - n) + X w (n + a + s - g - w)) = 0 := by
    intro g gs
    have val : lift Y n g n = Y g n := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - n).toNat = g by omega]
    rcases lt_trichotomy g d with gd | ge | gd
    · rw [val, D.below g n gd, zero_mul]
    · subst g
      refine mul_eq_zero_of_right _ ?_
      have step := (first_high_lower D).step b (by omega) (by omega) n
        (by omega) (by omega) (by
          rw [show n + a + d + b - n = w by dsimp [w]; omega]
          exact ow)
      rw [show n + a + s - d - n = n + a + b - n by dsimp [s]; omega,
        D.X_skew w,
        show n + a + s - d - w = n - d by dsimp [s, w]; omega,
        show w = n + a + b - (n - d) by dsimp [w]; omega,
        step, add_neg_cancel]
    · have z : Y g n = 0 := by
        by_contra nz
        by_cases before : g < d + a
        · rcases (D.upper gd before).1 g n (by omega) nz with t | t <;> omega
        · rcases prior g (by omega) gs g n (by omega) nz with t | t <;> omega
      rw [val, z, zero_mul]
  rw [oldn, oldn', oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    simp only [lower_n g gs, lower_w g gs, zero_mul, add_zero]
  have fn : X n (n + a - n) = F a := by
    rw [show n + a - n = a by omega]
    have value := D.values a D.a_pos (by omega)
    rwa [show n + a - a = n by omega] at value
  have ln : lift Y n s n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - n).toNat = s by omega]
    exact post _ _ (by dsimp [s]; omega) (by dsimp [s]; omega)
  rw [show n + a + s - s - n = n + a - n by omega,
    fn, ln, zero_mul, zero_add, zero_add] at eq
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have fne : F (a : ZMod d) ≠ 0 := by rw [odd]; exact neg_ne_zero.2 zero
  have twone : (2 : K) ≠ 0 := NeZero.ne _
  have sumne : F (a : ZMod d) + F a ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero twone fne
  have out := (mul_eq_zero.1 eq).resolve_right sumne
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by dsimp [s, w]; omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - w).toNat = n + b - d - h by dsimp [s, w]; omega,
    hw, D.Y_skew] at out
  exact neg_eq_zero.mp out

 
/-- If every proper private split at a nonzero offset fails, the actual
cyclic increment sum forces the complementary grid phase to be blank. -/
theorem nonzero_no_private_forces_blank [NeZero d] [NeZero (2 : K)]
    {A R : ZMod d} (cyc : OddCycle F A) (a0 : A ≠ 0) (r0 : R ≠ 0)
    (c0 : A + R ≠ 0) (distinct : A ≠ -(A + R))
    (blank : F (-R) = 0)
    (none : ∀ x : ZMod d, x ≠ 0 → x ≠ -R → x ≠ A → x ≠ -(A + R) →
      F x + F (-R - x) = 0) :
    F (-(A + R)) = 0 := by
  classical
  have rest : ∀ x : ZMod d, x ≠ 0 → x ≠ -R → x ≠ A → x ≠ -(A + R) →
      F (x + (A + R)) - F x = 0 := by
    intro x x0 xr xa xc
    have v := none x x0 xr xa xc
    have odd := cyc.odd (x + (A + R))
    rw [show A - (x + (A + R)) = -R - x by ring] at odd
    linear_combination odd - v
  have total : ∑ x : ZMod d, (F (x + (A + R)) - F x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    refine sum_equiv (Equiv.addRight (A + R)) (fun _ => by simp) fun _ _ => rfl
  have sub : ({0, -R, A, -(A + R)} : Finset (ZMod d)) ⊆ univ := by simp
  rw [← sum_subset sub (fun x _ out => ?_)] at total
  swap
  · simp only [mem_insert, mem_singleton, not_or] at out
    exact rest x out.1 out.2.1 out.2.2.1 out.2.2.2
  have negR0 : -R ≠ 0 := neg_ne_zero.2 r0
  have negC0 : -(A + R) ≠ 0 := neg_ne_zero.2 c0
  have negRA : -R ≠ A := by
    intro h
    apply c0
    linear_combination -h
  have negRC : -R ≠ -(A + R) := by
    intro h
    apply a0
    linear_combination h
  rw [sum_insert (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm negR0, Ne.symm a0, Ne.symm negC0⟩),
    sum_insert (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨negRA, negRC⟩),
    sum_insert (by simpa only [mem_singleton] using distinct), sum_singleton] at total
  rw [show -R + (A + R) = A by ring] at total
  simp only [zero_add, neg_add_cancel, blank, sub_zero] at total
  have o1 := cyc.odd (A + R)
  rw [show A - (A + R) = -R by ring, blank] at o1
  have o2 := cyc.odd (A + (A + R))
  rw [show A - (A + (A + R)) = -(A + R) by ring] at o2
  have twice : (2 : K) * F (-(A + R)) = 0 := by linear_combination -total + o1 + o2
  exact (mul_eq_zero.1 twice).resolve_left (NeZero.ne (2 : K))

 
/-- Failure of all actual proper private pairs implies the cyclic vanishing
condition, including non-fitting residues paid by the real blank interval. -/
theorem nonzero_no_pair_cycle_condition [NeZero d]
    (D : UpperData d n a e N M P X Y F B) (_ed : e < d)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    {r : ℕ} (re : r ≤ e - a)
    (none : ¬∃ j k : ℕ, 0 < j ∧ 0 < k ∧ j + k = d - r ∧
      (j : ZMod d) ≠ a ∧ (k : ZMod d) ≠ a ∧ F j + F k ≠ 0) :
    ∀ x : ZMod d, x ≠ 0 → x ≠ -(r : ZMod d) → x ≠ a →
      x ≠ -((a : ZMod d) + r) → F x + F (-(r : ZMod d) - x) = 0 := by
  intro x x0 xr xa xc
  have := D.a_pos
  have := D.a_lt
  have xpos : 0 < x.val := by
    by_contra h
    exact x0 ((ZMod.val_eq_zero x).1 (by omega))
  have xlt := ZMod.val_lt x
  by_cases fit : x.val + r < d
  · set j := x.val with hj
    set k := d - r - j with hk
    have cj : (j : ZMod d) = x := by rw [hj, ZMod.natCast_zmod_val]
    have ck : (k : ZMod d) = -(r : ZMod d) - x := by
      rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, cj]
      ring
    have ja : (j : ZMod d) ≠ a := by rw [cj]; exact xa
    have ka : (k : ZMod d) ≠ a := by
      rw [ck]
      intro h
      apply xc
      linear_combination -h
    by_contra active
    apply none
    refine ⟨j, k, by dsimp [j]; omega, by dsimp [k]; omega, by dsimp [k]; omega,
      ja, ka, ?_⟩
    rwa [cj, ck]
  · set t := d - x.val with ht
    have t0 : 0 < t := by dsimp [t]; omega
    have tr : t ≤ r := by dsimp [t]; omega
    have cast : x = -(t : ZMod d) := by
      rw [← ZMod.natCast_zmod_val x]
      dsimp [t]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg]
    have ne : t ≠ r := by
      intro eq
      apply xr
      rw [cast, eq]
    have rt : 0 < r - t := by omega
    have neg : -(r : ZMod d) - x = -((r - t : ℕ) : ZMod d) := by
      have castsub : ((r - t : ℕ) : ZMod d) = (r : ZMod d) - t :=
        Nat.cast_sub (by omega)
      rw [castsub, cast]
      ring
    rw [neg, cast, blank t t0 (by omega), blank (r - t) rt (by omega), add_zero]

 
/-- If no fitted private pair exists outside the doubled-grid collision,
the complementary grid-leg phase is forced blank by the cyclic sum. -/
theorem nonzero_no_pair_grid_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) (ed : e < d)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    {r : ℕ} (re : r ≤ e - a) (collision : 2 * a + r ≠ d)
    (none : ¬∃ j k : ℕ, 0 < j ∧ 0 < k ∧ j + k = d - r ∧
      (j : ZMod d) ≠ a ∧ (k : ZMod d) ≠ a ∧ F j + F k ≠ 0) :
    F (-((a : ZMod d) + r)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro div
    have := Nat.le_of_dvd D.a_pos div
    omega
  have c0 : (a : ZMod d) + r ≠ 0 := by
    rw [← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
    intro div
    have := Nat.le_of_dvd (by omega : 0 < a + r) div
    omega
  have distinct : (a : ZMod d) ≠ -((a : ZMod d) + r) := by
    intro h
    have z : ((2 * a + r : ℕ) : ZMod d) = 0 := by
      push_cast
      linear_combination h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    rcases lt_trichotomy (2 * a + r) d with lt | eq | gt
    · have z := Nat.eq_zero_of_dvd_of_lt div lt
      omega
    · exact collision eq
    · have rem := Nat.dvd_sub div (dvd_rfl : d ∣ d)
      have z := Nat.eq_zero_of_dvd_of_lt rem (by omega : 2 * a + r - d < d)
      omega
  have cond := nonzero_no_pair_cycle_condition D ed blank re none
  by_cases rz : r = 0
  · subst r
    have result : F (-(a : ZMod d)) = 0 := by
      apply no_private_forces_blank D.cycle a0 (by simpa using distinct)
      intro x x0 xa xn
      simpa using cond x x0 (by simpa using x0) xa (by simpa using xn)
    simpa using result
  · have rpos : 0 < r := by omega
    have r0 : (r : ZMod d) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt rpos (by omega)
    exact nonzero_no_private_forces_blank D.cycle a0 r0 c0 distinct
      (blank r rpos re) cond

 
/-- Every nonzero-phase short endpoint follows from an actual private
split, or from the grid leg forced active by the cycle, with the doubled
grid collision handled independently. -/
theorem nonzero_high_endpoint_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {h : ℕ} (h0 : 0 < h) (ht : h ≤ b - a)
    (previous : ∀ l, 0 < l → l < h → Y (2 * d + l) (n + b - d - l) = 0) :
    Y (2 * d + h) (n + b - d - h) = 0 := by
  have := D.a_pos
  by_cases split : ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ j + k = d - (b - a - h) ∧
      (j : ZMod d) ≠ a ∧ (k : ZMod d) ≠ a ∧ F j + F k ≠ 0
  · obtain ⟨j, k, j0, k0, jk, ja, ka, active⟩ := split
    exact zero_high_endpoint_private D post ab be ed prior h0 ht previous j0 k0 jk ja ka active
  by_cases collision : a + b - h = d
  · exact nonzero_high_endpoint_collision D post ab be ed prior h0 ht collision zero
  have bz := nonzero_no_pair_grid_blank D ed blank (r := b - a - h) (by omega) (by omega) split
  have comp : F (-((b - h : ℕ) : ZMod d)) = 0 := by
    have eq : b - h = a + (b - a - h) := by omega
    rw [eq, Nat.cast_add]
    exact bz
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have active : F a + F (-((b - h : ℕ) : ZMod d)) ≠ 0 := by
    rw [odd, comp, add_zero]
    exact neg_ne_zero.2 zero
  exact nonzero_high_endpoint_grid D post ab be ed prior h0 ht previous collision active

 
/-- In the real blank window the nonzero phase makes the fitted
grid/private endpoint multiplier nonzero, and collision is impossible. -/
theorem nonzero_high_endpoint_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {h : ℕ} (h0 : 0 < h) (ht : h ≤ b - a) (fit : a + b - h ≤ e)
    (previous : ∀ l, 0 < l → l < h → Y (2 * d + l) (n + b - d - l) = 0) :
    Y (2 * d + h) (n + b - d - h) = 0 := by
  have := D.a_pos
  have bval : F (-((b - h : ℕ) : ZMod d)) = 0 :=
    blank (b - h) (by omega) (by omega)
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have active : F a + F (-((b - h : ℕ) : ZMod d)) ≠ 0 := by
    rw [odd, bval, add_zero]
    exact neg_ne_zero.2 zero
  exact nonzero_high_endpoint_grid D post ab be ed prior h0 ht previous (by omega) active

/-- In the blank-window range all short endpoint entries are proved in
increasing order, with no current support or fresh normalization assumed. -/
theorem nonzero_high_endpoints_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (fit : a + b - 1 ≤ e)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ h, 0 < h → h ≤ b - a → Y (2 * d + h) (n + b - d - h) = 0 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h0 ht
    apply nonzero_high_endpoint_blank D post ab be ed zero blank prior h0 ht (by omega)
    intro l l0 lh
    exact ih l lh l0 (by omega)

/-- The complete regular small-site base in the explicit blank-window
range; the true singular residue is excluded, not assigned zero. -/
theorem nonzero_high_base_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (fit : a + b - 1 ≤ e)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0 := by
  have := D.a_pos
  have := D.M4
  have ends := nonzero_high_endpoints_blank D post ab be ed zero blank fit prior
  apply zero_high_base D post ab be ed
  intro i i0 id aperture ia ir
  have singular : i ≠ d - (b - a) := by
    intro eq
    apply ir
    rw [eq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
      Nat.cast_sub (by omega : a ≤ b)]
    push_cast
    rw [ZMod.natCast_self]
    ring
  set h := i - (d - (b - a)) with hh
  have h0 : 0 < h := by omega
  have ht : h ≤ b - a := by omega
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + b : ℕ) - (n + a - i : ℕ)).toNat = 2 * d + h by omega,
    show n + a - i = n + b - d - h by omega]
  exact ends h h0 ht

 
/-- All higher-grade nonzero-phase endpoints follow in order from the
actual blank interval, without a width-fit or current-support premise. -/
theorem nonzero_high_endpoints_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ h, 0 < h → h ≤ b - a → Y (2 * d + h) (n + b - d - h) = 0 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h0 ht
    apply nonzero_high_endpoint_all D post ab be ed zero blank prior h0 ht
    intro l l0 lh
    exact ih l lh l0 (by omega)

/-- The nonzero-phase regular base at every symbolic higher grade, from
genuine fitted private/grid probes and earlier cap support. -/
theorem nonzero_high_base_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0 := by
  have := D.a_pos
  have := D.M4
  have ends := nonzero_high_endpoints_all D post ab be ed zero blank prior
  apply zero_high_base D post ab be ed
  intro i i0 id aperture ia ir
  have singular : i ≠ d - (b - a) := by
    intro eq
    apply ir
    rw [eq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
      Nat.cast_sub (by omega : a ≤ b)]
    push_cast
    rw [ZMod.natCast_self]
    ring
  set h := i - (d - (b - a)) with hh
  have h0 : 0 < h := by omega
  have ht : h ≤ b - a := by omega
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + b : ℕ) - (n + a - i : ℕ)).toNat = 2 * d + h by omega,
    show n + a - i = n + b - d - h by omega]
  exact ends h h0 ht

 
/-- The first two higher grades now supply the exact predecessor family in
the nonzero branch, with the true `-1` blank and no assumed current support. -/
theorem nonzero_second_prior [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (blank1 : F (-(1 : ZMod d)) = 0) :
    ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
  intro g lo hi x q sum ne
  by_cases eq : g = d + a
  · subst g
    exact first_high_support D post norm sum ne
  · have eq : g = d + a + 1 := by omega
    subst g
    exact next_support_all_phases D post norm norm_next (by omega) ed blank1 sum ne

/-- The nonzero-phase small-site base at `d+a+2` without an additional
width-fit hypothesis, including every doubled-grid endpoint collision. -/
theorem nonzero_second_base_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + (a + 2) : ℕ) : ZMod d) →
      lift Y n (d + (a + 2)) (n + a - i) = 0 := by
  have prior := nonzero_second_prior D post norm norm_next two ed
    (by simpa using blank 1 (by omega) (by omega))
  exact nonzero_high_base_all D post (b := a + 2) (by omega) two ed zero blank prior

 
/-- At `d+a+2` both genuine small-site endpoints and the complete regular
base are derived when the real blank window reaches `-(a+1)`. -/
theorem nonzero_second_base_narrow [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + (a + 2) : ℕ) : ZMod d) →
      lift Y n (d + (a + 2)) (n + a - i) = 0 := by
  have := D.a_pos
  have prior := nonzero_second_prior D post norm norm_next (by omega) ed
    (by simpa using blank 1 (by omega) (by omega))
  exact nonzero_high_base_blank D post (b := a + 2) (by omega) (by omega) ed zero
    blank (by omega) prior

/-- Full cap support at `d+a+2` in the nonzero-phase blank-window range,
with the real fresh normalization at this grade explicit. -/
theorem nonzero_second_support_narrow [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (wide : 2 * a + 1 ≤ e) (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 2))) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have prior := nonzero_second_prior D post norm norm_next (by omega) ed
    (by simpa using blank 1 (by omega) (by omega))
  have base := nonzero_high_base_blank D post (b := a + 2) (by omega) (by omega) ed zero
    blank (by omega) prior
  apply nonzero_high_support_of_base D post (b := a + 2) (by omega) (by omega) ed zero
    ?_ prior base norm_second sum ne
  simpa using blank 2 (by omega) (by omega)

/-- Symbolic zero-free-phase support throughout the range where every
grid/private endpoint fits inside the actual blank window. -/
theorem nonzero_high_window_support [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (norms : ∀ b, a ≤ b → b ≤ e → Y (n - d) (d + (d + b)) = 0) :
    ∀ b, a ≤ b → b ≤ e → a + b - 1 ≤ e → ∀ x q,
      x + q = n + (d + b) → Y x q ≠ 0 → x = d ∨ q = d := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro ab be fit x q sum ne
    by_cases eq : b = a
    · subst b
      exact first_high_support D post (norms a (by omega) (by omega)) sum ne
    have strict : a < b := by omega
    have prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
        x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
      intro g lo hi x q total nz
      have sub : g - d < b := by omega
      have goal := ih (g - d) sub (by omega) (by omega) (by omega) x q
      apply goal
      · convert total using 1
        omega
      · exact nz
    have base := nonzero_high_base_blank D post strict be ed zero blank fit prior
    exact nonzero_high_support_of_base D post strict be ed zero
      (blank (b - a) (by omega) (by omega)) prior base (norms b ab be) sum ne

 
/-- Full nonzero-phase higher-grade cap support through `d+e`, conditional
on the actual post rows, negative blank interval, and normalization family. -/
theorem nonzero_high_complete [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (norms : ∀ b, a ≤ b → b ≤ e → Y (n - d) (d + (d + b)) = 0) :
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
    have prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
        x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
      intro g lo hi x q total nz
      have sub : g - d < b := by omega
      have goal := ih (g - d) sub (by omega) (by omega) x q
      apply goal
      · convert total using 1
        omega
      · exact nz
    have base := nonzero_high_base_all D post strict be ed zero blank prior
    exact nonzero_high_support_of_base D post strict be ed zero
      (blank (b - a) (by omega) (by omega)) prior base (norms b ab be) sum ne

/-- The regular step through `d+e` in the nonzero phase on the same
normalized arrays, using the complete earlier cap family. -/
theorem nonzero_high_complete_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 ≠ 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (norms : ∀ b, a ≤ b → b ≤ e → Y (n - d) (d + (d + b)) = 0)
    (ab : a ≤ b) (be : b ≤ e)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (d + b))
    (room : j + d + (d + b) ≤ n + a) :
    X (n + a - j) (j + (d + b)) = X (n + a - (j + d)) (j + d + (d + b)) := by
  by_cases eq : b = a
  · subst b
    exact first_high_step D post (norms a (by omega) (by omega)) oj partner room
  have strict : a < b := by omega
  have all := nonzero_high_complete D post ed zero blank norms
  have prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
    intro g lo hi x q sum ne
    have use := all (g - d) (by omega) (by omega) x q
    apply use
    · convert sum using 1
      omega
    · exact ne
  have base := nonzero_high_base_all D post strict be ed zero blank prior
  exact zero_high_step D post strict be ed prior base (norms b ab be) oj partner room

 
/-- A finite actual common normalization chain yields cap support and the
regular steps through `d+e` in both phase cases. -/
theorem normalized_high_complete_all_phases [NeZero d]
    {X Y : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    ∃ X' Y' : ℕ → ℕ → HField,
      HigherPostcomposition d a e X Y X' Y' ∧
      UpperData d n a e N M P X' Y' F B ∧
      (∀ x q, d < x → x < 2 * d → Y' x q = 0) ∧
      (∀ i j, i + j < n + (d + a) → X' i j = X i j ∧ Y' i j = Y i j) ∧
      (∀ s, 0 < s → s ≤ d + e → s ≠ d → Y' (n - d) (d + s) = 0) ∧
      (∀ b, a ≤ b → b ≤ e → ∀ x q,
        x + q = n + (d + b) → Y' x q ≠ 0 → x = d ∨ q = d) ∧
      ∀ b, a ≤ b → b ≤ e → ∀ j,
        ¬d ∣ n + a - j → ¬d ∣ j + (d + b) → j + d + (d + b) ≤ n + a →
        X' (n + a - j) (j + (d + b)) =
          X' (n + a - (j + d)) (j + d + (d + b)) := by
  have := D.a_le
  obtain ⟨X', Y', chain, data, post', norms, keep⟩ :=
    fresh_chain_prefix D post ed (e - a) (by omega)
  have norms' : ∀ b, a ≤ b → b ≤ e → Y' (n - d) (d + (d + b)) = 0 := by
    intro b ab be
    exact norms b ab (by omega)
  refine ⟨X', Y', chain, data, post', keep, upper_normalizations_all data norms', ?_, ?_⟩
  · by_cases zero : F 0 = 0
    · exact zero_high_complete data post' ed zero blank norms'
    · exact nonzero_high_complete data post' ed zero blank norms'
  · intro b ab be j oj partner room
    by_cases zero : F 0 = 0
    · exact zero_high_complete_step data post' ed zero blank norms' ab be oj partner room
    · exact nonzero_high_complete_step data post' ed zero blank norms' ab be oj partner room

 
end SkewExistenceAyb.FirstGrid
