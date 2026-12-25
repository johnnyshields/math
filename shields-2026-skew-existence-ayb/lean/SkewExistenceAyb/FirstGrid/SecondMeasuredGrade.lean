/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.ShortInactive
import SkewExistenceAyb.FirstGrid.ShortInactiveCollision

/-!
# The second measured higher grade (`subsec:first-grid`)

The predecessor cap-support contract is independent of the current grade.
The small-site base has two actual endpoints; the adjacent `d-2` class is
singular and is not silently included in that base.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- The two potentially missing proper small-site lifts are these actual
entries; neither is a normalization. -/
theorem second_endpoint_entries (D : UpperData d n a e N M P X Y F B)
    (two : a + 2 ≤ e) (ed : e < d) :
    (lift Y n (d + (a + 2)) (n + a - (d - 1)) =
      Y (2 * d + 1) (n + a - (d - 1))) ∧
    (lift Y n (d + (a + 2)) (n + a - d) =
      Y (2 * d + 2) (n + a - d)) := by
  have := D.a_pos
  have := D.M4
  constructor <;> unfold lift zEntry
  · rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 2) : ℕ) - (n + a - (d - 1) : ℕ)).toNat =
        2 * d + 1 by omega]
  · rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 2) : ℕ) - (n + a - d : ℕ)).toNat =
        2 * d + 2 by omega]

private theorem second_private_sites
    (L : ActiveLowerGrades d n a N (d + (a + 2)) X Y)
    {u v w : ℕ} (ou : ¬d ∣ u) (ov : ¬d ∣ v) (ow : ¬d ∣ w)
    (uA : u ≤ n + a) (vA : v ≤ n + a) (wA : w ≤ n + a)
    (sum : u + v + w = n + (n + a) + (d + (a + 2))) :
    lift Y n (d + (a + 2)) u * (X v (n + a - v) + X w (n + a - w)) +
    lift Y n (d + (a + 2)) v * (X u (n + a - u) + X w (n + a - w)) +
    lift Y n (d + (a + 2)) w * (X u (n + a - u) + X v (n + a - v)) = 0 := by
  have eq := L.toSiteArrays.sites uA vA wA sum
  have old : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    L.toSiteArrays.old_off ox _
  rw [old u v w ou, old v w u ov, old w u v ow, add_zero, add_zero, add_zero,
    sum_range_succ, sum_eq_zero (fun g hg => ?_), zero_add] at eq
  · rwa [show n + a + (d + (a + 2)) - (d + (a + 2)) - u = n + a - u by omega,
      show n + a + (d + (a + 2)) - (d + (a + 2)) - v = n + a - v by omega,
      show n + a + (d + (a + 2)) - (d + (a + 2)) - w = n + a - w by omega] at eq
  · have gs := mem_range.1 hg
    rw [L.leg_off gs ou ow vA wA (by omega), L.leg_off gs ov ow uA wA sum,
      L.leg_off gs ow ov uA vA (by omega), add_zero, add_zero]

/-- A genuinely fitted two-private probe proves the first missing endpoint.
The proper small indices add to `d-1`; the endpoint multiplier and both
private exclusions are explicit and do not assert a mover exists. -/
theorem second_endpoint_one_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {j k : ℕ} (j0 : 0 < j) (k0 : 0 < k) (jk : j + k = d - 1)
    (ja : (j : ZMod d) ≠ a) (ka : (k : ZMod d) ≠ a)
    (active : F j + F k ≠ 0) :
    Y (2 * d + 1) (n + a - (d - 1)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have L := later_high_active_lower D (b := a + 2) (by omega) two prior
  set r := n + a - 2 * d - 1 with hr
  set u := n + a - j with hu
  set v := n + a - k with hv
  set w := 2 * d + 1 with hw
  have cr : (r : ZMod d) = a - 1 := by
    rw [hr, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
      n0, ZMod.natCast_self, mul_zero]
    push_cast
    ring
  have off : ∀ i : ℕ, i ≤ n + a → (i : ZMod d) ≠ a → ¬d ∣ n + a - i := by
    intro i bound ne div
    have h := (ZMod.natCast_eq_zero_iff _ _).2 div
    rw [Nat.cast_sub bound, Nat.cast_add, n0, zero_add, sub_eq_zero] at h
    exact ne h.symm
  have ou : ¬d ∣ u := by rw [hu]; exact off j (by omega) ja
  have ov : ¬d ∣ v := by rw [hv]; exact off k (by omega) ka
  have ow : ¬d ∣ w := by
    rw [show w = n + a - r by dsimp [w, r]; omega]
    apply off r (by omega)
    rw [cr]
    intro h
    have z : ((1 : ℕ) : ZMod d) = 0 := by linear_combination -h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < 1) div
    omega
  have sum : u + v + w = n + (n + a) + (d + (a + 2)) := by dsimp [u, v, w]; omega
  have eq := second_private_sites L ou ov ow (by dsimp [u]; omega) (by dsimp [v]; omega)
    (by dsimp [w]; omega) sum
  have Fu : X u (n + a - u) = F j := by
    rw [hu, show n + a - (n + a - j) = j by omega, D.values j j0 (by omega)]
  have Fv : X v (n + a - v) = F k := by
    rw [hv, show n + a - (n + a - k) = k by omega, D.values k k0 (by omega)]
  have Fw : X w (n + a - w) = F ((a : ZMod d) - 1) := by
    rw [show w = n + a - r by dsimp [w, r]; omega,
      show n + a - (n + a - r) = r by dsimp [r]; omega,
      D.values r (by dsimp [r]; omega) (by dsimp [r]; omega), cr]
  rw [Fu, Fv, Fw] at eq
  have odd := D.cycle.odd (1 : ZMod d)
  have zu : lift Y n (d + (a + 2)) u * (F k + F ((a : ZMod d) - 1)) = 0 := by
    by_cases endpt : j = d - 2
    · have k1 : k = 1 := by omega
      rw [k1, Nat.cast_one, odd, add_neg_cancel, mul_zero]
    · have z : lift Y n (d + (a + 2)) u = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by dsimp [u]; omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + (a + 2) : ℕ) - u).toNat = d + j + 2 by
            dsimp [u]; omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  have zv : lift Y n (d + (a + 2)) v * (F j + F ((a : ZMod d) - 1)) = 0 := by
    by_cases endpt : k = d - 2
    · have j1 : j = 1 := by omega
      rw [j1, Nat.cast_one, odd, add_neg_cancel, mul_zero]
    · have z : lift Y n (d + (a + 2)) v = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by dsimp [v]; omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + (a + 2) : ℕ) - v).toNat = d + k + 2 by
            dsimp [v]; omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  rw [zu, zv, zero_add, zero_add] at eq
  have zw := (mul_eq_zero.1 eq).resolve_right active
  have wl : lift Y n (d + (a + 2)) w = Y (n + a - (d - 1)) (2 * d + 1) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [w]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 2) : ℕ) - w).toNat = n + a - (d - 1) by
        dsimp [w]; omega, hw]
  rw [wl, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

 
/-- Once the first endpoint is zero, a fitted two-private probe with
small indices summing to `d` proves the second endpoint. -/
theorem second_endpoint_two_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (end1 : Y (2 * d + 1) (n + a - (d - 1)) = 0)
    {j k : ℕ} (j0 : 0 < j) (k0 : 0 < k) (jk : j + k = d)
    (ja : (j : ZMod d) ≠ a) (ka : (k : ZMod d) ≠ a)
    (active : F j + F k ≠ 0) :
    Y (2 * d + 2) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have L := later_high_active_lower D (b := a + 2) (by omega) two prior
  set r := n + a - 2 * d - 2 with hr
  set u := n + a - j with hu
  set v := n + a - k with hv
  set w := 2 * d + 2 with hw
  have cr : (r : ZMod d) = a - 2 := by
    rw [hr, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
      n0, ZMod.natCast_self, mul_zero]
    push_cast
    ring
  have off : ∀ i : ℕ, i ≤ n + a → (i : ZMod d) ≠ a → ¬d ∣ n + a - i := by
    intro i bound ne div
    have h := (ZMod.natCast_eq_zero_iff _ _).2 div
    rw [Nat.cast_sub bound, Nat.cast_add, n0, zero_add, sub_eq_zero] at h
    exact ne h.symm
  have ou : ¬d ∣ u := by rw [hu]; exact off j (by omega) ja
  have ov : ¬d ∣ v := by rw [hv]; exact off k (by omega) ka
  have ow : ¬d ∣ w := by
    rw [show w = n + a - r by dsimp [w, r]; omega]
    apply off r (by omega)
    rw [cr]
    intro h
    have z : ((2 : ℕ) : ZMod d) = 0 := by linear_combination -h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < 2) div
    omega
  have sum : u + v + w = n + (n + a) + (d + (a + 2)) := by dsimp [u, v, w]; omega
  have eq := second_private_sites L ou ov ow (by dsimp [u]; omega) (by dsimp [v]; omega)
    (by dsimp [w]; omega) sum
  have Fu : X u (n + a - u) = F j := by
    rw [hu, show n + a - (n + a - j) = j by omega, D.values j j0 (by omega)]
  have Fv : X v (n + a - v) = F k := by
    rw [hv, show n + a - (n + a - k) = k by omega, D.values k k0 (by omega)]
  have Fw : X w (n + a - w) = F ((a : ZMod d) - 2) := by
    rw [show w = n + a - r by dsimp [w, r]; omega,
      show n + a - (n + a - r) = r by dsimp [r]; omega,
      D.values r (by dsimp [r]; omega) (by dsimp [r]; omega), cr]
  rw [Fu, Fv, Fw] at eq
  have odd := D.cycle.odd (2 : ZMod d)
  have small : ∀ i, 0 < i → i < d → i ≠ d - 2 →
      lift Y n (d + (a + 2)) (n + a - i) = 0 := by
    intro i i0 id nonsing
    by_cases first : i = d - 1
    · rw [first, (second_endpoint_entries D two ed).1, end1]
    · unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + (d + (a + 2) : ℕ) - (n + a - i : ℕ)).toNat =
          d + i + 2 by omega]
      exact post _ _ (by omega) (by omega)
  have zu : lift Y n (d + (a + 2)) u * (F k + F ((a : ZMod d) - 2)) = 0 := by
    by_cases endpt : j = d - 2
    · have k2 : k = 2 := by omega
      rw [k2, Nat.cast_ofNat, odd, add_neg_cancel, mul_zero]
    · rw [hu, small j j0 (by omega) endpt, zero_mul]
  have zv : lift Y n (d + (a + 2)) v * (F j + F ((a : ZMod d) - 2)) = 0 := by
    by_cases endpt : k = d - 2
    · have j2 : j = 2 := by omega
      rw [j2, Nat.cast_ofNat, odd, add_neg_cancel, mul_zero]
    · rw [hv, small k k0 (by omega) endpt, zero_mul]
  rw [zu, zv, zero_add, zero_add] at eq
  have zw := (mul_eq_zero.1 eq).resolve_right active
  have wl : lift Y n (d + (a + 2)) w = Y (n + a - d) (2 * d + 2) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [w]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 2) : ℕ) - w).toNat = n + a - d by
        dsimp [w]; omega, hw]
  rw [wl, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

 
/-- The paper's paired blank excludes the missing zero representative, so
the first endpoint has a genuine positive two-private probe. -/
theorem second_endpoint_one_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (zero : F 0 = 0) (blank : F (-(1 : ZMod d)) = 0) :
    Y (2 * d + 1) (n + a - (d - 1)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    omega
  have s0 : ((d + a + 1 : ℕ) : ZMod d) ≠ 0 := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, ← Nat.cast_one,
      ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < a + 1) h
    omega
  have snea : ((d + a + 1 : ℕ) : ZMod d) ≠ a := by
    intro h
    have z : ((1 : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add] at h
      linear_combination h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < 1) div
    omega
  have posblank : F ((a : ZMod d) + 1) = 0 := by
    have odd := D.cycle.odd (-1)
    rw [sub_neg_eq_add, blank, neg_zero] at odd
    exact odd
  obtain ⟨x, xa, xn, xlast, move⟩ := moving_exists D.cycle a0 s0 (Or.inl snea)
  have x0 : x ≠ 0 := by
    intro h
    apply move
    rw [h, zero_add, zero]
    simpa using posblank.symm
  have xpos : 0 < x.val := by
    by_contra h
    exact x0 ((ZMod.val_eq_zero x).1 (by omega))
  have xfit : x.val + 1 < d := by
    have lt := ZMod.val_lt x
    by_contra h
    have val : x.val = d - 1 := by omega
    have cast : x = -1 := by
      rw [← ZMod.natCast_zmod_val x, val, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      simp
    apply xlast
    rw [cast, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add]
    ring
  set j := x.val with hj
  set k := d - 1 - j with hk
  have cj : (j : ZMod d) = x := by rw [hj, ZMod.natCast_zmod_val]
  have ck : (k : ZMod d) = -1 - x := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, cj]
    ring
  have ja : (j : ZMod d) ≠ a := by rw [cj]; exact xa
  have ka : (k : ZMod d) ≠ a := by
    rw [ck]
    intro h
    apply xn
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add]
    linear_combination -h
  have active : F j + F k ≠ 0 := by
    rw [cj, ck]
    have odd := D.cycle.odd (-1 - x)
    have phase : (a : ZMod d) - (-1 - x) = x + ((d + a + 1 : ℕ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [phase] at odd
    rw [show F (-1 - x) = -F (x + ((d + a + 1 : ℕ) : ZMod d)) by
      exact (neg_eq_iff_eq_neg.mpr odd).symm]
    simpa [sub_eq_add_neg] using (sub_ne_zero.2 move)
  exact second_endpoint_one_private D post two ed prior (j := j) (k := k)
    (by dsimp [j]; omega) (by dsimp [k]; omega) (by dsimp [k]; omega) ja ka active

 
/-- At blank zero phase the actual opposite private pair exists, so the
second endpoint follows from the first without an extra mover hypothesis. -/
theorem second_endpoint_two_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (end1 : Y (2 * d + 1) (n + a - (d - 1)) = 0) (zero : F 0 = 0) :
    Y (2 * d + 2) (n + a - d) = 0 := by
  obtain ⟨j, j0, jd, ja, jna, move⟩ := first_high_short_mover D zero
  have ck : ((d - j : ℕ) : ZMod d) = -(j : ZMod d) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have ka : ((d - j : ℕ) : ZMod d) ≠ a := by
    rw [ck]
    intro h
    apply jna
    linear_combination -h
  have active : F j + F ((d - j : ℕ) : ZMod d) ≠ 0 := by
    rw [ck]
    have odd := D.cycle.odd (-(j : ZMod d))
    rw [sub_neg_eq_add] at odd
    rw [show F (-(j : ZMod d)) = -F ((j : ZMod d) + a) by
      rw [add_comm]
      exact (neg_eq_iff_eq_neg.mpr odd).symm]
    simpa [sub_eq_add_neg] using (sub_ne_zero.2 move)
  exact second_endpoint_two_private D post two ed prior end1 j0 (by omega) (by omega)
    ja ka active

 
/-- The actual post rows give every regular base site except these two
explicit endpoints. The omitted residue `d-2` is singular. -/
theorem second_base [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (end1 : Y (2 * d + 1) (n + a - (d - 1)) = 0)
    (end2 : Y (2 * d + 2) (n + a - d) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + (a + 2) : ℕ) : ZMod d) →
      lift Y n (d + (a + 2)) (n + a - i) = 0 := by
  intro i i0 id ia ir
  have := D.a_pos
  have endpoints := second_endpoint_entries D two ed
  by_cases one : i = d - 1
  · rw [one, endpoints.1, end1]
  by_cases last : i = d
  · rw [last, endpoints.2, end2]
  have fit : i + (a + 2) < d + a := by
    by_contra fail
    have il : i = d - 2 := by omega
    have cast : (i : ZMod d) = -2 := by
      rw [il, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      norm_num
    apply ir
    rw [cast]
    push_cast
    rw [ZMod.natCast_self]
    ring
  exact later_high_base_post D post (b := a + 2) (i := i) (by omega) two ed i0 id fit

/-- All off-grid entries at the second grade, conditional only on the
predecessor support and the two explicit small-site entries. -/
theorem second_off_off [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (end1 : Y (2 * d + 1) (n + a - (d - 1)) = 0)
    (end2 : Y (2 * d + 2) (n + a - d) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 2)))
    (ox : ¬d ∣ x) (oq : ¬d ∣ q) : Y x q = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  let s := d + (a + 2)
  have L := later_high_active_lower D (b := a + 2) (by omega) two prior
  have base := second_base D post two ed end1 end2
  have direct : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q → s < x + a → s < q → Y x q = 0 := by
    intro x q sum ox oq fit proper
    have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
    have qA : q ≤ n + a := by omega
    have ci : ((n + a - q : ℕ) : ZMod d) = a - q := by
      rw [Nat.cast_sub qA, Nat.cast_add, n0, zero_add]
    have r1 : ((n + a - q : ℕ) : ZMod d) ≠ a := by
      rw [ci]
      intro c
      exact oq ((ZMod.natCast_eq_zero_iff _ _).1 (by linear_combination -c))
    have r2 : ((n + a - q : ℕ) : ZMod d) ≠ a - s := by
      rw [ci]
      intro c
      refine ox ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
      have eq := congrArg (Nat.cast : ℕ → ZMod d) sum
      rw [Nat.cast_add, Nat.cast_add, n0, zero_add] at eq
      linear_combination eq + c
    have v := L.regular_vanish (by omega) D.cycle D.values base
      (i := n + a - q) (by omega) (by omega) (by omega) r1 r2
    unfold lift zEntry at v
    rwa [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - (n + a - (n + a - q) : ℕ)).toNat = x by omega,
      show n + a - (n + a - q) = q by omega] at v
  by_cases xd : x < d
  · exact D.below x q xd
  have xgt : d < x := by
    have : x ≠ d := fun h => ox (h ▸ dvd_rfl)
    omega
  by_cases qd : q < d
  · rw [D.Y_skew, D.below q x qd, neg_zero]
  have qgt : d < q := by
    have : q ≠ d := fun h => oq (h ▸ dvd_rfl)
    omega
  by_cases xf : s < x + a
  swap
  · exact post x q xgt (by dsimp [s] at *; omega)
  by_cases qs : s < q
  · exact direct x q sum ox oq xf qs
  by_cases qf : s < q + a
  · rw [D.Y_skew, direct q x (by omega) oq ox qf (by dsimp [s] at *; omega), neg_zero]
  · rw [D.Y_skew, post q x qgt (by dsimp [s] at *; omega), neg_zero]

/-- The fresh normalization at this grade is an explicit actual entry,
as in `subsec:tied-first`; no substitution is constructed here. -/
theorem second_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (two : a + 2 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (end1 : Y (2 * d + 1) (n + a - (d - 1)) = 0)
    (end2 : Y (2 * d + 2) (n + a - d) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (d + (a + 2)))
    (room : j + d + (d + (a + 2)) ≤ n + a) :
    X (n + a - j) (j + (d + (a + 2))) =
      X (n + a - (j + d)) (j + d + (d + (a + 2))) := by
  have L := later_high_active_lower D (b := a + 2) (by omega) two prior
  exact ActiveLowerGrades.step_off D.toTiedData (by have := D.a_pos; omega) L
    (fun _ _ sum ox oq => second_off_off D post two ed prior end1 end2 sum ox oq)
    norm_second (later_high_anchor D (b := a + 2) (by omega) two ed prior) oj partner room

/-- The complete regular small-site base at the second grade in the
zero-phase branch, with the physical negative blank stated. -/
theorem second_zero_base [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : F (-(1 : ZMod d)) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + (a + 2) : ℕ) : ZMod d) →
      lift Y n (d + (a + 2)) (n + a - i) = 0 := by
  have prior := two_grade_prior D post norm norm_next (by omega) ed (Or.inl ⟨zero, blank⟩)
  have end1 := second_endpoint_one_zero D post two ed prior zero blank
  have end2 := second_endpoint_two_zero D post two ed prior end1 zero
  exact second_base D post two ed end1 end2

 
/-- A zero leading phase and the actual negative blank yield both base
endpoints and off-off vanishing at the second measured grade. -/
theorem second_zero_off_off [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : F (-(1 : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 2)))
    (ox : ¬d ∣ x) (oq : ¬d ∣ q) : Y x q = 0 := by
  have prior := two_grade_prior D post norm norm_next (by omega) ed (Or.inl ⟨zero, blank⟩)
  have end1 := second_endpoint_one_zero D post two ed prior zero blank
  have end2 := second_endpoint_two_zero D post two ed prior end1 zero
  exact second_off_off D post two ed prior end1 end2 sum ox oq

/-- At zero phase, every non-cap nonzero entry at the second grade has
an actual interior grid exponent. This does not assert those interior
grid entries vanish. -/
theorem second_zero_support_interior_grid [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : F (-(1 : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 2))) (ne : Y x q ≠ 0) :
    x = d ∨ q = d ∨ (d ∣ x ∧ d < x ∧ x < n) ∨ (d ∣ q ∧ d < q ∧ q < n) := by
  have := D.a_pos
  have := D.M4
  have grid : ∀ I J, I + J = n + (d + (a + 2)) → d ∣ I → Y I J ≠ 0 →
      I = d ∨ (d < I ∧ I < n) := by
    intro I J eq dI nz
    have ip : 0 < I := by
      by_contra h
      have iz : I = 0 := by omega
      subst I
      exact nz (D.below 0 J (by omega))
    have ile : d ≤ I := Nat.le_of_dvd ip dI
    by_cases Id : I = d
    · exact Or.inl Id
    right
    constructor
    · omega
    by_contra h
    have ni : n ≤ I := by omega
    rcases ni.eq_or_lt with same | big
    · subst I
      have Jval : J = d + (a + 2) := by omega
      apply nz
      rw [Jval, D.Y_skew, post _ _ (by omega) (by omega), neg_zero]
    have diff : d ∣ I - n := Nat.dvd_sub dI D.d_n
    have bound := Nat.le_of_dvd (by omega : 0 < I - n) diff
    apply nz
    rw [D.Y_skew, D.below J I (by omega), neg_zero]
  by_cases dx : d ∣ x
  · rcases grid x q sum dx ne with cap | interior
    · exact Or.inl cap
    · exact Or.inr (Or.inr (Or.inl ⟨dx, interior⟩))
  by_cases dq : d ∣ q
  · have neq : Y q x ≠ 0 := by
      rw [D.Y_skew]
      exact neg_ne_zero.2 ne
    rcases grid q x (by omega) dq neq with cap | interior
    · exact Or.inr (Or.inl cap)
    · exact Or.inr (Or.inr (Or.inr ⟨dq, interior⟩))
  exact absurd (second_zero_off_off D post norm norm_next two ed zero blank sum dx dq) ne

 
/-- The actual regular `d`-step at the second grade in the zero-phase
branch, with the fresh normalization separately stated. -/
theorem second_zero_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : F (-(1 : ZMod d)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (d + (a + 2)))
    (room : j + d + (d + (a + 2)) ≤ n + a) :
    X (n + a - j) (j + (d + (a + 2))) =
      X (n + a - (j + d)) (j + d + (d + (a + 2))) := by
  have prior := two_grade_prior D post norm norm_next (by omega) ed (Or.inl ⟨zero, blank⟩)
  have end1 := second_endpoint_one_zero D post two ed prior zero blank
  have end2 := second_endpoint_two_zero D post two ed prior end1 zero
  exact second_step D post two ed prior end1 end2 norm_second oj partner room

/-- The leading-inactive collision branch supplies the same predecessor
contract, without claiming that all collision histories cancel. -/
theorem second_prior_collision_leading_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (two : a + 2 ≤ e) (ed : e < d) (collision : 2 * a + 1 = d)
    (nonzero : F 0 ≠ 0) (leadzero : Y (n - 2 * d) (2 * d) = 0) :
    ∀ g, d + a ≤ g → g < d + (a + 2) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
  intro g lo hi x q sum ne
  by_cases eq : g = d + a
  · subst g
    exact first_high_support D post norm sum ne
  · have eq' : g = d + a + 1 := by omega
    subst g
    exact collision_next_support_of_leading_zero D post norm norm_next (by omega) ed collision
      nonzero leadzero sum ne

 
end SkewExistenceAyb.FirstGrid
