/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.Sites
import SkewExistenceAyb.FirstGrid.Cycle

/-!
# Vanishing of a grade below the leading diagonal (`subsec:first-grid`, `subsec:tied-first`)

`lift Y n g v = Y (n + g - v) v` is the grade `g` of `Y` at the leg `v`.  The grades
`0 < g < s` meet a leg off the grid only at the cap `v = n - d + g`, and the lists of the grades
below `s` have the step `d`, so that they cancel.

* `SiteArrays.sites`: the equation at three legs, grade by grade.
* `LowerGrades`: the hypotheses on the grades below `s`.
* `LowerGrades.regular_vanish`: **the regular vanishing**: grade `s` vanishes at every site off
  `a` and `a - s` modulo `d`, from its vanishing at those sites up to `d`.  At `s = d` this is the
  grid at `d` (`LowerGrades.grid_at_step`).
* `LowerGrades.base_of_rows`: the base of the induction from whole rows.
* `LowerGrades.grid_vanish`: grade `s` vanishes at a grid leg whose old entry is inactive.
* `lowerGrades_witness`: the hypotheses are satisfiable with a nonzero leading list (`Y = 0`).
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewExistenceAyb.Offsets

variable {K : Type*} [Field K]

/-- The grade `g` of `Y` at the leg `v`. -/
def lift (Y : ℕ → ℕ → K) (n g v : ℕ) : K := zEntry Y ((n : ℤ) + g - v) v

namespace SiteArrays

variable {d n a N : ℕ} {X Y : ℕ → ℕ → K}

/-- The old terms of the leg `u`. -/
def oldLeg (X Y : ℕ → ℕ → K) (n a u v w : ℕ) : K :=
  ∑ p ∈ range (n + a - u), X u p * (zEntry Y ((v : ℤ) - p) w + zEntry Y ((w : ℤ) - p) v)

/-- **The equation at three legs**, ordered by grade: each grade at a leg multiplies the lists of
the other two. -/
theorem sites (h : SiteArrays d n a N X Y) {s u v w : ℕ} (uA : u ≤ n + a) (vA : v ≤ n + a)
    (wA : w ≤ n + a) (sum : u + v + w = n + (n + a) + s) :
    ∑ g ∈ range (s + 1),
        (lift Y n g u * (X v (n + a + s - g - v) + X w (n + a + s - g - w))
          + lift Y n g v * (X u (n + a + s - g - u) + X w (n + a + s - g - w))
          + lift Y n g w * (X u (n + a + s - g - u) + X v (n + a + s - g - v)))
      + (oldLeg X Y n a u v w + oldLeg X Y n a v w u + oldLeg X Y n a w u v) = 0 := by
  have := h.fit
  have eq := h.legs (x := u) (y := v) (z := w) (by omega) (by omega) (by omega)
  rw [h.leg uA sum, h.leg (s := s) vA (show v + w + u = _ by omega),
    h.leg (s := s) wA (show w + u + v = _ by omega)] at eq
  rw [← eq]
  have e : ∑ g ∈ range (s + 1),
        (lift Y n g u * (X v (n + a + s - g - v) + X w (n + a + s - g - w))
          + lift Y n g v * (X u (n + a + s - g - u) + X w (n + a + s - g - w))
          + lift Y n g w * (X u (n + a + s - g - u) + X v (n + a + s - g - v)))
      = ∑ g ∈ range (s + 1), X u (n + a + s - g - u) * (lift Y n g w + lift Y n g v)
        + ∑ g ∈ range (s + 1), X v (n + a + s - g - v) * (lift Y n g u + lift Y n g w)
        + ∑ g ∈ range (s + 1), X w (n + a + s - g - w) * (lift Y n g v + lift Y n g u) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by ring
  rw [e]
  unfold oldLeg lift
  ring

end SiteArrays

/-- The grades below `s`: the leading diagonal on `d`; a positive grade meets a leg off the grid
only at its cap, past `a`; and the lists of the grades `h < s - a` have the step `d` wherever the
third leg of a cap is off the grid. -/
structure LowerGrades (d n a N s : ℕ) (X Y : ℕ → ℕ → K) : Prop
    extends SiteArrays d n a N X Y where
  lead : ∀ x y, x + y = n → Y x y ≠ 0 → d ∣ x
  caps : ∀ g v, 0 < g → g < s → ¬d ∣ v → lift Y n g v ≠ 0 → a < g ∧ v + d = n + g
  step : ∀ h, 0 < h → h + a < s → ∀ u, d + h ≤ u → u ≤ n + a → ¬d ∣ n + a + d + h - u →
    X (u - d) (n + a + h - (u - d)) = X u (n + a + h - u)

namespace LowerGrades

variable {d n a N s : ℕ} {X Y : ℕ → ℕ → K}

private theorem lead_off (h : LowerGrades d n a N s X Y) {v : ℕ} (off : ¬d ∣ v) :
    lift Y n 0 v = 0 := by
  unfold lift zEntry
  split_ifs with c
  swap
  · rfl
  have vn : v ≤ n := by omega
  rw [show ((n : ℤ) + (0 : ℕ) - v).toNat = n - v by omega, Int.toNat_natCast]
  by_contra ne
  have := Nat.dvd_sub h.d_n (h.lead _ _ (by omega) ne)
  rw [show n - (n - v) = v by omega] at this
  exact off this

/-- A positive grade below `s` at a leg off the grid cancels. -/
private theorem cancel (h : LowerGrades d n a N s X Y) {g u v w : ℕ} (g0 : 0 < g) (gs : g < s)
    (off : ¬d ∣ v) (ow : ¬d ∣ w) (uA : u ≤ n + a) (wA : w ≤ n + a)
    (sum : u + v + w = n + (n + a) + s) :
    lift Y n g v * (X u (n + a + s - g - u) + X w (n + a + s - g - w)) = 0 := by
  by_cases c : lift Y n g v = 0
  · rw [c, zero_mul]
  obtain ⟨ag, cap⟩ := h.caps g v g0 gs off c
  have du : d + (s - g) ≤ u := by omega
  have e1 : n + a + s - g - u = n + a + (s - g) - u := by omega
  have e2 : n + a + s - g - w = u - d := by omega
  have e3 : w = n + a + (s - g) - (u - d) := by omega
  have st := h.step (s - g) (by omega) (by omega) u du uA
    (by rwa [show n + a + d + (s - g) - u = w by omega])
  rw [e1, e2, h.X_skew w, e3, st, add_neg_cancel, mul_zero]

theorem leg_off (h : LowerGrades d n a N s X Y) {g u v w : ℕ} (gs : g < s)
    (off : ¬d ∣ v) (ow : ¬d ∣ w) (uA : u ≤ n + a) (wA : w ≤ n + a)
    (sum : u + v + w = n + (n + a) + s) :
    lift Y n g v * (X u (n + a + s - g - u) + X w (n + a + s - g - w)) = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · rw [h.lead_off off, zero_mul]
  · exact h.cancel g0 gs off ow uA wA sum

private theorem off_iff (h : LowerGrades d n a N s X Y) {i : ℕ} (iA : i ≤ n + a) :
    ¬d ∣ n + a - i ↔ (i : ZMod d) ≠ a := by
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h.d_n
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub iA, Nat.cast_add, n0, zero_add, sub_eq_zero,
    ne_comm]

/-- The equation at three legs off the grid keeps only the grade `s`. -/
private theorem private_sites (h : LowerGrades d n a N s X Y) {u v w : ℕ}
    (ou : ¬d ∣ u) (ov : ¬d ∣ v) (ow : ¬d ∣ w) (uA : u ≤ n + a) (vA : v ≤ n + a)
    (wA : w ≤ n + a) (sum : u + v + w = n + (n + a) + s) :
    lift Y n s u * (X v (n + a - v) + X w (n + a - w))
      + lift Y n s v * (X u (n + a - u) + X w (n + a - w))
      + lift Y n s w * (X u (n + a - u) + X v (n + a - v)) = 0 := by
  have eq := h.toSiteArrays.sites uA vA wA sum
  have old : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    h.toSiteArrays.old_off ox _
  rw [old u v w ou, old v w u ov, old w u v ow, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero fun g hg => ?_, zero_add] at eq
  · rwa [show n + a + s - s - u = n + a - u by omega,
      show n + a + s - s - v = n + a - v by omega,
      show n + a + s - s - w = n + a - w by omega] at eq
  · have gs := mem_range.1 hg
    rw [h.leg_off gs ou ow vA wA (by omega), h.leg_off gs ov ow uA wA sum,
      h.leg_off gs ow ov uA vA (by omega), add_zero, add_zero]

private theorem flip (h : LowerGrades d n a N s X Y) {v w : ℕ} (sum : v + w = n + s) :
    lift Y n s v = -lift Y n s w := by
  unfold lift
  rw [zEntry_skew h.Y_skew]
  congr 2 <;> omega

/-- **The regular vanishing.**  `F` is the leading list of the new component, read at its proper
sites.  If grade `s` vanishes at the sites `0 < i ≤ d` off `a` and `a - s`, it vanishes at all
such sites. -/
theorem regular_vanish [NeZero d] [NeZero (2 : K)] (h : LowerGrades d n a N s X Y) (s0 : 0 < s)
    {F : ZMod d → K} (cyc : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0)
    {i : ℕ} (i0 : 0 < i) (room : i + s < n + 2 * a) (iA : i ≤ n + a) (r1 : (i : ZMod d) ≠ a)
    (r2 : (i : ZMod d) ≠ a - s) : lift Y n s (n + a - i) = 0 := by
  have := h.a_lt
  have := h.a_pos
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases le_or_gt i d with c | c
  · exact base i i0 c r1 r2
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h.d_n
  obtain ⟨x, x1, x2, nz⟩ := split_exists cyc r1
  -- the two parts
  set i1 := if x.val = 0 then d else x.val with hi1
  have c1 : (i1 : ZMod d) = x := by
    rw [hi1]
    split_ifs with z
    · rw [ZMod.natCast_self, (ZMod.val_eq_zero x).1 z]
    · exact ZMod.natCast_zmod_val x
  have p1 : 0 < i1 ∧ i1 ≤ d := by
    have := ZMod.val_lt x
    rw [hi1]
    split_ifs <;> omega
  set i2 := i - i1 with hi2
  have c2 : (i2 : ZMod d) = i - x := by
    rw [hi2, Nat.cast_sub (by omega), c1]
  set k := n + 2 * a - s - i with hk
  have ck : (k : ZMod d) = 2 * a - s - i := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add,
      Nat.cast_mul, Nat.cast_two]
  have kA : k < n + a := by omega
  have k0 : 0 < k := by omega
  have nk : (k : ZMod d) ≠ a := fun e => r2 (by linear_combination ck - e)
  set u1 := n + a - i1 with hu1
  set u2 := n + a - i2 with hu2
  set u3 := n + a - k with hu3
  have dn : d < n + a := by omega
  have o1 : ¬d ∣ u1 := (h.off_iff (by omega)).2 (by rw [c1]; exact x1)
  have o2 : ¬d ∣ u2 := (h.off_iff (by omega)).2 (by rw [c2]; exact x2)
  have o3 : ¬d ∣ u3 := (h.off_iff (by omega)).2 nk
  have eq := h.private_sites (u := u1) (v := u2) (w := u3) o1 o2 o3 (by omega) (by omega)
    (by omega) (by omega)
  have F1 : X u1 (n + a - u1) = F x := by
    rw [show n + a - u1 = i1 by omega, hu1, sample i1 p1.1 (by omega), c1]
  have F2 : X u2 (n + a - u2) = F (i - x) := by
    rw [show n + a - u2 = i2 by omega, hu2, sample i2 (by omega) (by omega), c2]
  have F3 : X u3 (n + a - u3) = F (2 * a - s - i) := by
    rw [show n + a - u3 = k by omega, hu3, sample k k0 kA, ck]
  rw [F1, F2, F3] at eq
  -- a smaller part is regular, or its multiplier is zero
  have z1 : lift Y n s u1 * (F (i - x) + F (2 * a - s - i)) = 0 := by
    by_cases m : x = a - s
    · have o := cyc.odd (i - x)
      rw [show (a : ZMod d) - (i - x) = 2 * a - s - i by rw [m]; ring] at o
      rw [o, add_neg_cancel, mul_zero]
    · rw [hu1, ih i1 (by omega) p1.1 (by omega) (by omega) (by rw [c1]; exact x1)
        (by rw [c1]; exact m), zero_mul]
  have z2 : lift Y n s u2 * (F x + F (2 * a - s - i)) = 0 := by
    by_cases m : (i : ZMod d) - x = a - s
    · have o := cyc.odd x
      rw [show (a : ZMod d) - x = 2 * a - s - i by linear_combination m] at o
      rw [o, add_neg_cancel, mul_zero]
    · rw [hu2, ih i2 (by omega) (by omega) (by omega) (by omega) (by rw [c2]; exact x2)
        (by rw [c2]; exact m), zero_mul]
  rw [z1, z2, zero_add, zero_add] at eq
  have u30 := (mul_eq_zero.1 eq).resolve_right nz
  rw [h.flip (show n + a - i + u3 = n + s by omega), u30, neg_zero]

/-- The base of the regular vanishing from whole rows: the rows through `d + s - a` other than
`d` vanish at total `n + s` (the lag below `d`, the post rows above it). -/
theorem base_of_rows (h : LowerGrades d n a N s X Y) (dn : d ≤ n)
    (rows : ∀ x q, x + a ≤ d + s → x ≠ d → x + q = n + s → Y x q = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0 := by
  intro i _ id _ r
  have := h.a_lt
  have := h.a_pos
  unfold lift zEntry
  split_ifs with c
  swap
  · rfl
  have v : ((n + a - i : ℕ) : ℤ) = (n : ℤ) + a - i := by omega
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (n : ℤ) + s - (n + a - i : ℕ) = x := ⟨_, (Int.toNat_of_nonneg c.1).symm⟩
  rw [hx, Int.toNat_natCast, Int.toNat_natCast]
  have xi : x + a = i + s := by omega
  have xd : x + a ≤ d + s := by omega
  have ne : x ≠ d := by
    intro e
    have e' := congrArg (Nat.cast : ℕ → ZMod d) (show i + s = d + a by omega)
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add] at e'
    exact r (by linear_combination e')
  exact rows _ _ xd ne (by omega)

/-- **The grid at the step**: grade `d` vanishes at every site off the grid. -/
theorem grid_at_step [NeZero d] [NeZero (2 : K)] (h : LowerGrades d n a N d X Y)
    {F : ZMod d → K} (cyc : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a → lift Y n d (n + a - i) = 0)
    {i : ℕ} (i0 : 0 < i) (room : i + d < n + 2 * a) (iA : i ≤ n + a) (r : (i : ZMod d) ≠ a) :
    lift Y n d (n + a - i) = 0 := by
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine h.regular_vanish d0 cyc sample (fun i i0 id r _ => base i i0 id r) i0 room iA r ?_
  rwa [ZMod.natCast_self, sub_zero]

/-- **Vanishing at a grid leg** (`subsec:tied-first`).  `I` is a grid leg whose old entry
`X I (n - I)` is zero, the lower grades vanish there, and the list of grade `s` slides by
`n - I` off the grid.  With the regular vanishing, grade `s` vanishes at `I`. -/
theorem grid_vanish [NeZero d] [NeZero (2 : K)] (h : LowerGrades d n a N s X Y) (s0 : 0 < s)
    (X_below : ∀ x r, x + r < n → X x r = 0) {F : ZMod d → K} (cyc : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (off_s : (s : ZMod d) ≠ 0) (blank : (s : ZMod d) ≠ a ∨ F 0 = 0)
    (regular : ∀ i : ℕ, 0 < i → i + s < n + 2 * a → i ≤ n + a → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    {I : ℕ} (dI : d ∣ I) (In : I ≤ n) (wide : d + s < I + a) (old : X I (n - I) = 0)
    (below : ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      I + v + w = n + (n + a) + s →
      lift Y n g I * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0)
    (slide : ∀ j : ℕ, 0 < j → j ≤ d → (j : ZMod d) ≠ a → (j : ZMod d) ≠ -(s : ZMod d) →
      X (n + a - j) (j + s) = X (I + a - j) (n + s + j - I)) :
    lift Y n s I = 0 := by
  have := h.a_lt
  have := h.a_pos
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h.d_n
  have I0 : (I : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dI
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro c
    have := Nat.le_of_dvd h.a_pos c
    omega
  have Ipos : 0 < I := by
    refine Nat.pos_of_ne_zero fun c => ?_
    omega
  have dn : d ≤ n := le_trans (Nat.le_of_dvd Ipos dI) In
  obtain ⟨x, x1, x2, x3, mv⟩ := moving_exists cyc a0 off_s blank
  set j := if x.val = 0 then d else x.val with hj
  have cj : (j : ZMod d) = x := by
    rw [hj]
    split_ifs with z
    · rw [ZMod.natCast_self, (ZMod.val_eq_zero x).1 z]
    · exact ZMod.natCast_zmod_val x
  have pj : 0 < j ∧ j ≤ d := by
    have := ZMod.val_lt x
    rw [hj]
    split_ifs <;> omega
  set k := I + a - s - j with hk
  have ck : (k : ZMod d) = a - s - x := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, I0, zero_add, cj]
  have k0 : 0 < k := by omega
  have kA : k < n + a := by omega
  have nk : (k : ZMod d) ≠ a := fun e => x2 (by linear_combination ck - e)
  set uj := n + a - j with huj
  set uk := n + a - k with huk
  have oj : ¬d ∣ uj := (h.off_iff (by omega)).2 (by rw [cj]; exact x1)
  have ok : ¬d ∣ uk := (h.off_iff (by omega)).2 nk
  have sum : I + uj + uk = n + (n + a) + s := by omega
  have IA : I ≤ n + a := by omega
  have eq := h.toSiteArrays.sites (u := I) (v := uj) (w := uk) IA (by omega) (by omega) sum
  -- no old term
  have oldI : SiteArrays.oldLeg X Y n a I uj uk = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X I p = 0
    · rw [c, zero_mul]
    exfalso
    have dp := (h.X_old I p (by omega) c).2
    have np : n ≤ I + p := by
      by_contra b
      exact c (X_below _ _ (by omega))
    have dq : d ∣ p - (n - I) := Nat.dvd_sub dp (Nat.dvd_sub h.d_n dI)
    have q := Nat.eq_zero_of_dvd_of_lt dq (by omega : p - (n - I) < d)
    exact c (by rw [show p = n - I by omega]; exact old)
  have oldp : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    h.toSiteArrays.old_off ox _
  rw [oldI, oldp uj uk I oj, oldp uk I uj ok, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero fun g hg => ?_, zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [h.leg_off gs oj ok IA (by omega) sum, h.leg_off gs ok oj IA (by omega) (by omega),
      add_zero, add_zero]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    swap
    · exact below g g0 gs uj uk oj ok (by omega) (by omega) sum
    -- grade `0` at the grid leg: the list of grade `s` slides
    have e1 : X uj (n + a + s - 0 - uj) = X (n + a - j) (j + s) := by
      rw [show n + a + s - 0 - uj = j + s by omega]
    have e2 : X uk (n + a + s - 0 - uk) = -X (I + a - j) (n + s + j - I) := by
      rw [h.X_skew, show n + a + s - 0 - uk = I + a - j by omega,
        show uk = n + s + j - I by omega]
    rw [e1, e2, slide j pj.1 pj.2 (by rw [cj]; exact x1) (by rw [cj]; exact x2), add_neg_cancel,
      mul_zero]
  rw [show n + a + s - s - I = n + a - I by omega, show n + a + s - s - uj = n + a - uj by omega,
    show n + a + s - s - uk = n + a - uk by omega] at eq
  have FI : X I (n + a - I) = F a := by
    have e := sample (n + a - I) (by omega) (by omega)
    rw [show n + a - (n + a - I) = I by omega, Nat.cast_sub IA, Nat.cast_add, n0, I0, zero_add,
      sub_zero] at e
    exact e
  have Fj : X uj (n + a - uj) = F x := by
    rw [show n + a - uj = j by omega, huj, sample j pj.1 (by omega), cj]
  have Fk : X uk (n + a - uk) = -F (x + s) := by
    rw [show n + a - uk = k by omega, huk, sample k k0 kA, ck,
      show (a : ZMod d) - s - x = a - (x + s) by ring, cyc.odd]
  rw [FI, Fj, Fk] at eq
  -- the two private legs carry nothing
  have zj : lift Y n s uj = 0 :=
    regular j pj.1 (by omega) (by omega) (by rw [cj]; exact x1) (by rw [cj]; exact x3)
  have zk : lift Y n s uk * (F a + F x) = 0 := by
    by_cases m : x = 0
    · have o := cyc.odd 0
      rw [sub_zero] at o
      rw [m, o, neg_add_cancel, mul_zero]
    · rw [huk, regular k k0 (by omega) (by omega) nk (by
        rw [ck]
        exact fun e => m (by linear_combination -e)), zero_mul]
  rw [zj, zero_mul, add_zero, zk, add_zero, ← sub_eq_add_neg] at eq
  exact (mul_eq_zero.1 eq).resolve_right (sub_ne_zero.2 mv)

end LowerGrades

/-- The cycle `0, 0, 1, 0, -1` of length `5`, odd about `1 / 2`. -/
private def ring5 (x : ZMod 5) : ℚ := if x = 2 then 1 else if x = 4 then -1 else 0

/-- A new component of total `11` with leading list `ring5`. -/
private def newX (x y : ℕ) : ℚ := if x + y = 11 then ring5 y else 0

/-- **The hypotheses of the regular and grid vanishing are satisfiable** with a nonzero leading
list: `d = 5`, `n = 10`, `a = 1`, for every grade `s`, with `Y = 0`. -/
theorem lowerGrades_witness (s : ℕ) :
    LowerGrades 5 10 1 11 s newX (fun _ _ => (0 : ℚ)) ∧ OddCycle ring5 ((1 : ℕ) : ZMod 5) ∧
      (∀ i, 0 < i → i < 10 + 1 → newX (10 + 1 - i) i = ring5 i) ∧ ring5 0 = 0 := by
  have odd : ∀ x : ZMod 5, ring5 (1 - x) = -ring5 x := by
    intro x
    unfold ring5
    fin_cases x <;> (simp +decide; try norm_num)
  have skew : ∀ i j, newX i j = -newX j i := by
    intro i j
    unfold newX
    by_cases c : i + j = 11
    · rw [ite_eq_left c, ite_eq_left (by omega : j + i = 11)]
      have e : (j : ZMod 5) = 1 - (i : ZMod 5) := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_add, show j + i = 11 by omega]
        decide
      rw [e, odd]
    · rw [ite_eq_right c, ite_eq_right (by omega : ¬j + i = 11), neg_zero]
  have zero : ∀ x y : ℕ, x + y ≠ 11 → newX x y = 0 := fun x y c => ite_eq_right c
  have z : ∀ x y : ℤ, zEntry (fun _ _ : ℕ => (0 : ℚ)) x y = 0 := fun x y => by
    unfold zEntry
    split_ifs <;> rfl
  refine ⟨⟨⟨⟨skew, fun _ _ => neg_zero.symm, fun _ _ _ _ _ _ => by simp [EquationsEarly.polTerm],
    fun _ _ _ => rfl⟩, by norm_num, by norm_num, by norm_num, by norm_num, fun j => ?_,
    fun x r c ne => absurd (zero x r (by omega)) ne⟩, fun _ _ _ ne => absurd rfl ne,
    fun _ _ _ _ _ ne => absurd (z _ _) ne, fun h h0 _ u du uA _ => ?_⟩, ⟨odd, fun c per => ?_⟩,
    fun i i0 iA => ?_, by simp +decide⟩
  · unfold newX ring5
    split_ifs with c h1 h2
    · obtain rfl : j = 11 := by omega
      exact absurd h1 (by decide)
    · obtain rfl : j = 11 := by omega
      exact absurd h2 (by decide)
    · rfl
    · rfl
  · rw [zero _ _ (by omega), zero _ _ (by omega)]
  · have h0 := per 0
    have h2 := per 2
    rw [zero_add] at h0
    unfold ring5 at h0 h2
    revert h0 h2
    fin_cases c <;> (simp +decide; try norm_num)
    all_goals rfl
  · rw [newX, ite_eq_left (by omega)]

end SkewExistenceAyb.FirstGrid
