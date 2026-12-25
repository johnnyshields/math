/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.SecondMeasuredMixed

/-!
# Symbolic higher grades in the zero-phase branch (`subsec:first-grid`)

The predecessor family is an actual cap-support contract. Small-site
endpoints and the current normalization are kept separate from it.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset

variable {K : Type*} [Field K]
variable {d n a e N M P b : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- The missing short aperture is stated only on regular residues; every
other base site is furnished by a real post row. -/
theorem zero_high_base [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (short : ∀ i : ℕ, 0 < i → i ≤ d → d + a ≤ i + b →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0 := by
  intro i i0 id ia ir
  by_cases fit : i + b < d + a
  · exact later_high_base_post D post ab be ed i0 id fit
  · exact short i i0 id (by omega) ia ir

/-- Off-off vanishing follows from the explicit base and prior cap support.
The boundary positions are inside actual post rows. -/
theorem zero_high_off_off [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    {x q : ℕ} (sum : x + q = n + (d + b)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  let s := d + b
  have L := later_high_active_lower D ab be prior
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

/-- The actual regular step at `d+b`, with fresh normalization as a
separate physical hypothesis. -/
theorem zero_high_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    (norm : Y (n - d) (d + (d + b)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (d + b))
    (room : j + d + (d + b) ≤ n + a) :
    X (n + a - j) (j + (d + b)) = X (n + a - (j + d)) (j + d + (d + b)) := by
  have L := later_high_active_lower D ab be prior
  exact ActiveLowerGrades.step_off D.toTiedData (by have := D.a_pos; omega) L
    (fun _ _ sum ox oq => zero_high_off_off D post ab be ed prior base sum ox oq)
    norm (later_high_anchor D ab be ed prior) oj partner room

/-- Positive earlier grid responses cancel at every fitted grid leg. At
grade `d` the list read is the settled grade `b` regular transfer. -/
theorem zero_high_grid_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {I : ℕ} (dI : d ∣ I) (_I2 : 2 * d ≤ I) (In : I < n) :
    ∀ g, 0 < g → g < d + b → ∀ v w, ¬d ∣ v → ¬d ∣ w →
      v ≤ n + a → w ≤ n + a → I + v + w = n + (n + a) + (d + b) →
      lift Y n g I * (X v (n + a + (d + b) - g - v) +
        X w (n + a + (d + b) - g - w)) = 0 := by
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
    have opart : ¬d ∣ j + b := fun c => by
      refine ow ?_
      rw [show w = (j + b) + (n - I + d) by omega]
      exact dvd_add c (dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl)
    have it := iterate_step (h := b)
      (D.toTiedData.settled (h := b) (by omega) (by omega)).regular m j oj opart (by omega)
    have e1 : X v (n + a + (d + b) - d - v) = X (n + a - j) (j + b) := by
      congr 1 <;> omega
    have e2 : X w (n + a + (d + b) - d - w) =
        -X (n + a - (j + m * d)) (j + m * d + b) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [e1, e2, it, add_neg_cancel]
  · refine mul_eq_zero_of_left ?_ _
    rw [val]
    by_contra nz
    by_cases before : g < d + a
    · exact cap (by omega) ((D.upper gd before).1 _ _ (by omega) nz)
    · exact cap (by omega) (prior g (by omega) gs _ _ (by omega) nz)

 
/-- All old-inactive grid sites at or beyond `3d` vanish from the
symbolic regular base, fresh normalization, and actual fitted slide. -/
theorem zero_high_inactive_wide [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 = 0)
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
  have L := later_high_active_lower D ab be prior
  have regular : ∀ i : ℕ, 0 < i → i + s < n + 2 * a → i ≤ n + a →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0 := by
    intro i i0 room iA r1 r2
    exact L.regular_vanish (by omega) D.cycle D.values base i0 room iA r1 r2
  have out := L.grid_vanish (by omega) D.X_below D.cycle D.values off_s (Or.inr zero)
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

 
/-- The actual short cubic at `I=2d`, for a properly fitted moving
representative. No wide-site fit is assumed. -/
theorem zero_high_short_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    (norm : Y (n - d) (d + (d + b)) = 0)
    {j : ℕ} (j0 : 0 < j) (fit : j + (b - a) < d)
    (ja : (j : ZMod d) ≠ a)
    (jpartner : (j : ZMod d) ≠ -((d + b : ℕ) : ZMod d))
    (move : F j ≠ F ((j : ZMod d) + ((d + b : ℕ) : ZMod d))) :
    Y (2 * d) (n + b - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + b with hs
  set k := d - (b - a) - j with hk
  set v := n + a - j with hv
  set w := n + a - k with hw
  have Idiv : d ∣ 2 * d := dvd_mul_left d 2
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have ck : (k : ZMod d) = (a : ZMod d) - s - j := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      Nat.cast_sub (by omega)]
    dsimp [s]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have nk : (k : ZMod d) ≠ a := fun h => jpartner (by linear_combination ck - h)
  have L := later_high_active_lower D ab be prior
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
    · exact zero_high_grid_history D ab be ed prior Idiv (by omega) (by omega)
        g g0 gs v w ov ow (by omega) (by omega) sum
    obtain ⟨m, hm⟩ : d ∣ n - 2 * d := Nat.dvd_sub D.d_n Idiv
    rw [Nat.mul_comm d m] at hm
    have op : ¬d ∣ j + s := by
      intro div
      have h := (ZMod.natCast_eq_zero_iff _ _).2 div
      rw [Nat.cast_add] at h
      exact jpartner (by linear_combination h)
    have slide := iterate_step (h := s)
      (fun i => zero_high_step D post ab be ed prior base norm (j := i))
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
    have div : d ∣ j + (b - a) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub (by omega)]
      dsimp [s] at h
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have z := Nat.eq_zero_of_dvd_of_lt div (by omega : j + (b - a) < d)
    omega
  have rk : (k : ZMod d) ≠ a - s := by
    intro h
    have z : (j : ZMod d) = 0 := by linear_combination ck - h
    exact (Nat.not_dvd_of_pos_of_lt j0 (by omega)) ((ZMod.natCast_eq_zero_iff _ _).1 z)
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
    show ((n : ℤ) + s - (2 * d : ℕ)).toNat = n + b - d by dsimp [s]; omega] at out
  rw [D.Y_skew, out, neg_zero]

 
/-- The actual blank interval excludes all non-fitting short representatives.
This closes the `2d` site at every symbolic higher grade. -/
theorem zero_high_short [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ b - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0)
    (norm : Y (n - d) (d + (d + b)) = 0) :
    Y (2 * d) (n + b - d) = 0 ∧ Y (n + b - d) (2 * d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    omega
  have s0 : ((d + b : ℕ) : ZMod d) ≠ 0 := by
    intro h
    have z : (b : ZMod d) = 0 := by simpa [Nat.cast_add] using h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < b) div
    omega
  have posblank : ∀ r : ℕ, 0 < r → r ≤ b - a → F ((a : ZMod d) + r) = 0 := by
    intro r r0 rt
    have odd := D.cycle.odd (-(r : ZMod d))
    rw [sub_neg_eq_add, blank r r0 rt, neg_zero] at odd
    exact odd
  obtain ⟨x, xa, xn, xlast, move⟩ := moving_exists D.cycle a0 s0 (Or.inr zero)
  have x0 : x ≠ 0 := by
    intro h
    apply move
    rw [h, zero_add, zero]
    have val := posblank (b - a) (by omega) (by omega)
    have phase : (a : ZMod d) + (b - a : ℕ) = ((d + b : ℕ) : ZMod d) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      ring
    rw [phase] at val
    exact val.symm
  have xpos : 0 < x.val := by
    by_contra h
    exact x0 ((ZMod.val_eq_zero x).1 (by omega))
  have xfit : x.val + (b - a) < d := by
    have lt := ZMod.val_lt x
    by_contra h
    let r := d - x.val
    have r0 : 0 < r := by dsimp [r]; omega
    have rt : r ≤ b - a := by dsimp [r]; omega
    have cast : x = -(r : ZMod d) := by
      rw [← ZMod.natCast_zmod_val x]
      dsimp [r]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg]
    by_cases last : r = b - a
    · apply xlast
      rw [cast, last, Nat.cast_sub (by omega)]
      push_cast
      rw [ZMod.natCast_self]
      ring
    · have remain : 0 < b - a - r := by omega
      have left := blank r r0 rt
      have right := posblank (b - a - r) remain (by omega)
      have remcast : ((b - a - r : ℕ) : ZMod d) =
          (b : ZMod d) - a - r := by
        rw [Nat.cast_sub (by omega : r ≤ b - a), Nat.cast_sub (by omega : a ≤ b)]
      have phase : -(r : ZMod d) + ((d + b : ℕ) : ZMod d) =
          (a : ZMod d) + ((b - a - r : ℕ) : ZMod d) := by
        rw [remcast, Nat.cast_add, ZMod.natCast_self, zero_add]
        ring
      apply move
      rw [cast, left, phase, right]
  have out := zero_high_short_private D post ab be ed prior base norm
    (j := x.val) xpos xfit (by simpa using xa) (by simpa using xn) (by simpa using move)
  exact ⟨out, by rw [D.Y_skew, out, neg_zero]⟩

 
/-- The earlier list of grade `b-a` has an actual singular grid read at
every fitted positive station. -/
theorem zero_high_active_grid_read [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    {u : ℕ} (du : d ∣ u) (d_u : d ≤ u) (un : u ≤ n) :
    X u (n + b - u) = X n b := by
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
  have h := (D.toTiedData.settled (h := b) (by omega) (by omega)).singular (b - a)
    (by omega) (by omega) i iM
  rw [show n - i * d = u by omega, show a + i * d + (b - a) = n + b - u by omega,
    show a + (b - a) = b by omega] at h
  exact h

/-- The two grade-`d` responses of the old-active triple cancel at
symbolic grade `d+b`. -/
theorem zero_high_active_grade_d [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    {I : ℕ} (dI : d ∣ I) (I2 : 2 * d ≤ I) (In : I < n) :
    X n (n + b - n) + X (n + (d + b) - I)
        (n + b - (n + (d + b) - I)) = 0 ∧
      X I (n + b - I) + X (n + (d + b) - I)
        (n + b - (n + (d + b) - I)) = 0 := by
  have := D.a_pos
  have := D.M4
  have lower : d ∣ I - d := Nat.dvd_sub dI dvd_rfl
  have g1 := zero_high_active_grid_read D ab be ed dI (by omega) (by omega)
  have g2 := zero_high_active_grid_read D ab be ed lower (by omega) (by omega)
  have other : X (n + (d + b) - I) (n + b - (n + (d + b) - I)) = -X n b := by
    rw [D.X_skew, show n + b - (n + (d + b) - I) = I - d by omega,
      show n + (d + b) - I = n + b - (I - d) by omega, g2]
  rw [show n + b - n = b by omega, g1, other, add_neg_cancel]
  exact ⟨rfl, rfl⟩

 
/-- The actual old-active triple proves grid-site vanishing at every
symbolic grade, independently of the current small-site base. -/
theorem zero_high_old_active [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {I : ℕ} (dI : d ∣ I) (In : I < n) (act : X I (n - I) ≠ 0) :
    Y I (n + (d + b) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have := D.fit
  have Ibig := first_high_active_fit D dI In act
  set s := d + b with hs
  set z := n + s - I with hz
  set h := d + (b - a) with hh
  have oz : ¬d ∣ z := by
    intro dz
    have v : d ∣ n + d + b := by
      have v := dvd_add dz dI
      rwa [show z + I = n + d + b by omega] at v
    have db : d ∣ b := (Nat.dvd_add_right (dvd_add D.d_n dvd_rfl)).1 v
    have := Nat.le_of_dvd (by omega : 0 < b) db
    omega
  have zA : z ≤ n + a := by omega
  have sum : I + n + z = n + (n + a) + h := by omega
  have eq := D.toSiteArrays.sites (s := h) (u := I) (v := n) (w := z)
    (by omega) (by omega) zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have supp : ∀ g, 0 < g → g ≤ h → g ≠ d → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
    intro g g0 gs gd x q total nz
    rcases lt_or_gt_of_ne gd with lt | gt
    · exact ((D.toTiedData.settled g0 lt).support x q total nz).2
    · by_cases small : g < d + a
      · exact (D.upper gt small).1 x q total nz
      · exact prior g (by omega) (by dsimp [h] at *; omega) x q total nz
  have gI : ∀ g ≤ h, g ≠ d → lift Y n g I = 0 := by
    intro g gs gd
    rw [entry g I (by omega)]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · rw [Nat.add_zero, D.Y_skew, D.disjoint I (n - I) (by omega) act, neg_zero]
    by_contra nz
    rcases supp g g0 gs gd _ _ (by omega) nz with eq | eq
    · have gdiv : d ∣ g := by
        have v : d ∣ n + g := by
          rw [show n + g = I + d by omega]
          exact dvd_add dI dvd_rfl
        exact (Nat.dvd_add_right D.d_n).1 v
      obtain ⟨m, hm⟩ := gdiv
      have m2 : m < 2 := by
        by_contra c
        have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
        dsimp [h] at gs
        omega
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · omega
      · exact gd (by rw [hm, Nat.mul_one])
    · omega
  have gn : ∀ g ≤ h, g ≠ d → lift Y n g n = 0 := by
    intro g gs gd
    rw [entry g n (by omega), show n + g - n = g by omega]
    by_cases below : g < d
    · exact D.below g n below
    by_contra nz
    rcases supp g (by omega) gs gd g n (by omega) nz with eq | eq <;> omega
  have gz : ∀ g ≤ h, lift Y n g z = 0 := by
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
    rcases supp g g0 gs gd _ _ (by omega) nz with cap | cap
    · have div : d ∣ I - 2 * d := Nat.dvd_sub dI (dvd_mul_left d 2)
      have iz : I - 2 * d = 0 := Nat.eq_zero_of_dvd_of_lt div (by omega)
      omega
    · exact oz (cap ▸ dvd_rfl)
  have gdterm := zero_high_active_grade_d D ab be ed dI (by omega) In
  have history : ∀ g, g ≤ h →
      lift Y n g I * (X n (n + a + h - g - n) + X z (n + a + h - g - z)) +
      lift Y n g n * (X I (n + a + h - g - I) + X z (n + a + h - g - z)) +
      lift Y n g z * (X I (n + a + h - g - I) + X n (n + a + h - g - n)) = 0 := by
    intro g gs
    by_cases gd : g = d
    · subst g
      rw [gz d (by dsimp [h]; omega), zero_mul, add_zero,
        show n + a + h - d - n = n + b - n by dsimp [h]; omega,
        show n + a + h - d - I = n + b - I by dsimp [h]; omega,
        show n + a + h - d - z = n + b - z by dsimp [h]; omega,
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
        by_contra bb
        exact c (D.X_below _ _ (by omega))
      have q := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub dp (Nat.dvd_sub D.d_n dI))
        (by omega : p - (n - I) < d)
      omega
    · exact fun c => absurd (mem_range.2 (by omega)) c
  rw [oldI, oldn, oldz, add_zero, add_zero] at eq
  exact (mul_eq_zero.1 eq).resolve_left act

 
/-- The reusable zero-phase higher-grade support step. The only current
small-site input is the regular base; normalization and the real blank
interval remain explicit. -/
theorem zero_high_support [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ b - a → F (-(r : ZMod d)) = 0)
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
      have out := (zero_high_short D post ab be ed zero blank prior base norm).1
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
    exact zero_high_inactive_wide D post ab be ed zero prior base norm dI I3 Il active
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

 
private theorem zero_high_private_sites
    (L : ActiveLowerGrades d n a N (d + b) X Y)
    {u v w : ℕ} (ou : ¬d ∣ u) (ov : ¬d ∣ v) (ow : ¬d ∣ w)
    (uA : u ≤ n + a) (vA : v ≤ n + a) (wA : w ≤ n + a)
    (sum : u + v + w = n + (n + a) + (d + b)) :
    lift Y n (d + b) u * (X v (n + a - v) + X w (n + a - w)) +
    lift Y n (d + b) v * (X u (n + a - u) + X w (n + a - w)) +
    lift Y n (d + b) w * (X u (n + a - u) + X v (n + a - v)) = 0 := by
  have eq := L.toSiteArrays.sites uA vA wA sum
  have old : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    L.toSiteArrays.old_off ox _
  rw [old u v w ou, old v w u ov, old w u v ow, add_zero, add_zero, add_zero,
    sum_range_succ, sum_eq_zero (fun g hg => ?_), zero_add] at eq
  · rwa [show n + a + (d + b) - (d + b) - u = n + a - u by omega,
      show n + a + (d + b) - (d + b) - v = n + a - v by omega,
      show n + a + (d + b) - (d + b) - w = n + a - w by omega] at eq
  · have gs := mem_range.1 hg
    rw [L.leg_off gs ou ow vA wA (by omega), L.leg_off gs ov ow uA wA sum,
      L.leg_off gs ow ov uA vA (by omega), add_zero, add_zero]

/-- First `d+a+3` endpoint from the actual private split `j+k=d-2`.
Its boundary at `d-3` cancels by oddness; no mover is assumed to exist. -/
theorem third_first_endpoint_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (three : a + 3 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 3) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {j k : ℕ} (j0 : 0 < j) (k0 : 0 < k) (jk : j + k = d - 2)
    (ja : (j : ZMod d) ≠ a) (ka : (k : ZMod d) ≠ a)
    (active : F j + F k ≠ 0) :
    Y (2 * d + 1) (n + a - (d - 2)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have L := later_high_active_lower D (b := a + 3) (by omega) three prior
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
  have sum : u + v + w = n + (n + a) + (d + (a + 3)) := by dsimp [u, v, w]; omega
  have eq := zero_high_private_sites L ou ov ow (by dsimp [u]; omega) (by dsimp [v]; omega)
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
  have zu : lift Y n (d + (a + 3)) u * (F k + F ((a : ZMod d) - 1)) = 0 := by
    by_cases endpoint : j = d - 3
    · have k1 : k = 1 := by omega
      rw [k1, Nat.cast_one, odd, add_neg_cancel, mul_zero]
    · have z : lift Y n (d + (a + 3)) u = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by dsimp [u]; omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + (a + 3) : ℕ) - u).toNat = d + j + 3 by
            dsimp [u]; omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  have zv : lift Y n (d + (a + 3)) v * (F j + F ((a : ZMod d) - 1)) = 0 := by
    by_cases endpoint : k = d - 3
    · have j1 : j = 1 := by omega
      rw [j1, Nat.cast_one, odd, add_neg_cancel, mul_zero]
    · have z : lift Y n (d + (a + 3)) v = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by dsimp [v]; omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + (a + 3) : ℕ) - v).toNat = d + k + 3 by
            dsimp [v]; omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  rw [zu, zv, zero_add, zero_add] at eq
  have zw := (mul_eq_zero.1 eq).resolve_right active
  have wl : lift Y n (d + (a + 3)) w = Y (n + a - (d - 2)) (2 * d + 1) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [w]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 3) : ℕ) - w).toNat = n + a - (d - 2) by
        dsimp [w]; omega, hw]
  rw [wl, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

 
/-- In the zero-phase branch the first third-grade endpoint has the actual
fitted split; the two paper blanks rule out the non-fitting representatives. -/
theorem third_first_endpoint_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (three : a + 3 ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + (a + 3) → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    (zero : F 0 = 0) (blank1 : F (-(1 : ZMod d)) = 0)
    (blank2 : F (-(2 : ZMod d)) = 0) :
    Y (2 * d + 1) (n + a - (d - 2)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    omega
  have s0 : ((d + (a + 2) : ℕ) : ZMod d) ≠ 0 := by
    intro h
    have z : ((a + 2 : ℕ) : ZMod d) = 0 := by
      simpa [Nat.cast_add] using h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < a + 2) div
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
  set j := x.val with hj
  set k := d - 2 - j with hk
  have cj : (j : ZMod d) = x := by rw [hj, ZMod.natCast_zmod_val]
  have ck : (k : ZMod d) = -2 - x := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, cj]
    ring
  have ja : (j : ZMod d) ≠ a := by rw [cj]; exact xa
  have ka : (k : ZMod d) ≠ a := by
    rw [ck]
    intro h
    apply xn
    push_cast
    rw [ZMod.natCast_self]
    linear_combination -h
  have active : F j + F k ≠ 0 := by
    rw [cj, ck]
    have odd := D.cycle.odd (-2 - x)
    have phase : (a : ZMod d) - (-2 - x) = x + ((d + (a + 2) : ℕ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [phase] at odd
    rw [show F (-2 - x) = -F (x + ((d + (a + 2) : ℕ) : ZMod d)) by
      exact (neg_eq_iff_eq_neg.mpr odd).symm]
    simpa [sub_eq_add_neg] using (sub_ne_zero.2 move)
  exact third_first_endpoint_private D post three ed prior (j := j) (k := k)
    (by dsimp [j]; omega) (by dsimp [k]; omega) (by dsimp [k]; omega) ja ka active

 
/-- General fitted endpoint probe: the small positive indices add to
`d-(b-a-h)`. Earlier actual endpoints are used in order, while the
singular boundary multiplier cancels by oddness. -/
theorem zero_high_endpoint_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d)
    {h : ℕ} (h0 : 0 < h) (ht : h ≤ b - a)
    (previous : ∀ l, 0 < l → l < h → Y (2 * d + l) (n + b - d - l) = 0)
    {j k : ℕ} (j0 : 0 < j) (k0 : 0 < k) (jk : j + k = d - (b - a - h))
    (ja : (j : ZMod d) ≠ a) (ka : (k : ZMod d) ≠ a)
    (active : F j + F k ≠ 0) :
    Y (2 * d + h) (n + b - d - h) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have L := later_high_active_lower D ab be prior
  set r := n + a - 2 * d - h with hr
  set u := n + a - j with hu
  set v := n + a - k with hv
  set w := 2 * d + h with hw
  have cr : (r : ZMod d) = a - h := by
    rw [hr, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
      n0, ZMod.natCast_self, mul_zero]
    ring
  have off : ∀ i : ℕ, i ≤ n + a → (i : ZMod d) ≠ a → ¬d ∣ n + a - i := by
    intro i bound ne div
    have hh := (ZMod.natCast_eq_zero_iff _ _).2 div
    rw [Nat.cast_sub bound, Nat.cast_add, n0, zero_add, sub_eq_zero] at hh
    exact ne hh.symm
  have ou : ¬d ∣ u := by rw [hu]; exact off j (by omega) ja
  have ov : ¬d ∣ v := by rw [hv]; exact off k (by omega) ka
  have ow : ¬d ∣ w := by
    rw [show w = n + a - r by dsimp [w, r]; omega]
    apply off r (by omega)
    rw [cr]
    intro hh
    have z : (h : ZMod d) = 0 := by linear_combination -hh
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd h0 div
    omega
  have sum : u + v + w = n + (n + a) + (d + b) := by dsimp [u, v, w]; omega
  have eq := zero_high_private_sites L ou ov ow (by dsimp [u]; omega) (by dsimp [v]; omega)
    (by dsimp [w]; omega) sum
  have Fu : X u (n + a - u) = F j := by
    rw [hu, show n + a - (n + a - j) = j by omega, D.values j j0 (by omega)]
  have Fv : X v (n + a - v) = F k := by
    rw [hv, show n + a - (n + a - k) = k by omega, D.values k k0 (by omega)]
  have Fw : X w (n + a - w) = F ((a : ZMod d) - h) := by
    rw [show w = n + a - r by dsimp [w, r]; omega,
      show n + a - (n + a - r) = r by dsimp [r]; omega,
      D.values r (by dsimp [r]; omega) (by dsimp [r]; omega), cr]
  rw [Fu, Fv, Fw] at eq
  have odd := D.cycle.odd (h : ZMod d)
  have small : ∀ i, 0 < i → i < d - (b - a - h) → i ≠ d - (b - a) →
      lift Y n (d + b) (n + a - i) = 0 := by
    intro i i0 id nonsing
    by_cases before : i < d - (b - a)
    · unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + (d + b : ℕ) - (n + a - i : ℕ)).toNat =
          d + b - a + i by omega]
      exact post _ _ (by omega) (by omega)
    · set l := i - (d - (b - a)) with hl
      have l0 : 0 < l := by omega
      have lh : l < h := by omega
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + (d + b : ℕ) - (n + a - i : ℕ)).toNat = 2 * d + l by omega,
        show n + a - i = n + b - d - l by omega]
      exact previous l l0 lh
  have zu : lift Y n (d + b) u * (F k + F ((a : ZMod d) - h)) = 0 := by
    by_cases boundary : j = d - (b - a)
    · have kh : k = h := by omega
      rw [kh, odd, add_neg_cancel, mul_zero]
    · rw [hu, small j j0 (by omega) boundary, zero_mul]
  have zv : lift Y n (d + b) v * (F j + F ((a : ZMod d) - h)) = 0 := by
    by_cases boundary : k = d - (b - a)
    · have jh : j = h := by omega
      rw [jh, odd, add_neg_cancel, mul_zero]
    · rw [hv, small k k0 (by omega) boundary, zero_mul]
  rw [zu, zv, zero_add, zero_add] at eq
  have zw := (mul_eq_zero.1 eq).resolve_right active
  have wl : lift Y n (d + b) w = Y (n + b - d - h) (2 * d + h) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by dsimp [w]; omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + b : ℕ) - w).toNat = n + b - d - h by
        dsimp [w]; omega, hw]
  rw [wl, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

 
/-- The blank interval furnishes a positive fitted private pair with
sum `d-r`, including the separate opposite-pair case `r=0`. -/
theorem zero_high_fitted_pair [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    {r : ℕ} (re : r ≤ e - a) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ j + k = d - r ∧
      (j : ZMod d) ≠ a ∧ (k : ZMod d) ≠ a ∧ F j + F k ≠ 0 := by
  have := D.a_pos
  have := D.a_lt
  by_cases rz : r = 0
  · subst r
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
    exact ⟨j, d - j, j0, by omega, by omega, ja, ka, active⟩
  have rp : 0 < r := by omega
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    omega
  have s0 : ((d + (a + r) : ℕ) : ZMod d) ≠ 0 := by
    intro h
    have z : ((a + r : ℕ) : ZMod d) = 0 := by simpa [Nat.cast_add] using h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < a + r) div
    omega
  have posblank : ∀ t : ℕ, 0 < t → t ≤ r → F ((a : ZMod d) + t) = 0 := by
    intro t t0 tr
    have odd := D.cycle.odd (-(t : ZMod d))
    rw [sub_neg_eq_add, blank t t0 (by omega), neg_zero] at odd
    exact odd
  obtain ⟨x, xa, xn, xlast, move⟩ := moving_exists D.cycle a0 s0 (Or.inr zero)
  have x0 : x ≠ 0 := by
    intro h
    apply move
    rw [h, zero_add, zero]
    have h := posblank r rp (by omega)
    simpa [Nat.cast_add] using h.symm
  have xpos : 0 < x.val := by
    by_contra h
    exact x0 ((ZMod.val_eq_zero x).1 (by omega))
  have xfit : x.val + r < d := by
    have lt := ZMod.val_lt x
    by_contra h
    let t := d - x.val
    have t0 : 0 < t := by dsimp [t]; omega
    have tr : t ≤ r := by dsimp [t]; omega
    have cast : x = -(t : ZMod d) := by
      rw [← ZMod.natCast_zmod_val x]
      dsimp [t]
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg]
    by_cases last : t = r
    · apply xlast
      rw [cast, last]
      push_cast
      rw [ZMod.natCast_self]
      ring
    · have rem : 0 < r - t := by omega
      have left := blank t t0 (by omega)
      have right := posblank (r - t) rem (by omega)
      have phase : -(t : ZMod d) + ((d + (a + r) : ℕ) : ZMod d) =
          (a : ZMod d) + ((r - t : ℕ) : ZMod d) := by
        rw [Nat.cast_sub (by omega : t ≤ r)]
        push_cast
        rw [ZMod.natCast_self]
        ring
      apply move
      rw [cast, left, phase, right]
  set j := x.val with hj
  set k := d - r - j with hk
  have cj : (j : ZMod d) = x := by rw [hj, ZMod.natCast_zmod_val]
  have ck : (k : ZMod d) = -(r : ZMod d) - x := by
    rw [hk, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, cj]
    ring
  have ja : (j : ZMod d) ≠ a := by rw [cj]; exact xa
  have ka : (k : ZMod d) ≠ a := by
    rw [ck]
    intro h
    apply xn
    push_cast
    rw [ZMod.natCast_self]
    linear_combination -h
  have active : F j + F k ≠ 0 := by
    rw [cj, ck]
    have odd := D.cycle.odd (-(r : ZMod d) - x)
    have phase : (a : ZMod d) - (-(r : ZMod d) - x) =
        x + ((d + (a + r) : ℕ) : ZMod d) := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [phase] at odd
    rw [show F (-(r : ZMod d) - x) = -F (x + ((d + (a + r) : ℕ) : ZMod d)) by
      exact (neg_eq_iff_eq_neg.mpr odd).symm]
    simpa [sub_eq_add_neg] using (sub_ne_zero.2 move)
  exact ⟨j, k, by dsimp [j]; omega, by dsimp [k]; omega, by dsimp [k]; omega,
    ja, ka, active⟩

 
/-- Every actual short endpoint follows in increasing order from fitted
private probes; no current normalization or current cap support is used. -/
theorem zero_high_endpoints [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ h, 0 < h → h ≤ b - a → Y (2 * d + h) (n + b - d - h) = 0 := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h0 ht
    obtain ⟨j, k, j0, k0, jk, ja, ka, active⟩ :=
      zero_high_fitted_pair D ed zero blank (r := b - a - h) (by omega)
    apply zero_high_endpoint_private D post ab be ed prior h0 ht ?_ j0 k0 jk ja ka active
    intro l l0 lh
    exact ih l lh l0 (by omega)

/-- The whole regular base is produced at every zero-phase higher grade.
The singular residue is excluded rather than assigned a value. -/
theorem zero_high_base_derived [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ab : a < b) (be : b ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + b : ℕ) : ZMod d) →
      lift Y n (d + b) (n + a - i) = 0 := by
  have := D.a_pos
  have := D.M4
  have ends := zero_high_endpoints D post ab be ed zero blank prior
  apply zero_high_base D post ab be ed
  intro i i0 id fit ia ir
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

 
/-- For the first unmeasured grade `d+a+3`, the post-row base has three
actual endpoint entries. The adjacent `d-3` residue is singular. -/
theorem third_zero_base [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (three : a + 3 ≤ e) (ed : e < d)
    (end1 : Y (2 * d + 1) (n + a - (d - 2)) = 0)
    (end2 : Y (2 * d + 2) (n + a - (d - 1)) = 0)
    (end3 : Y (2 * d + 3) (n + a - d) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + (a + 3) : ℕ) : ZMod d) →
      lift Y n (d + (a + 3)) (n + a - i) = 0 := by
  have := D.a_pos
  have := D.M4
  apply zero_high_base D post (b := a + 3) (by omega) three ed
  intro i i0 id fit ia ir
  have singular : i ≠ d - 3 := by
    intro eq
    apply ir
    rw [eq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have cases : i = d - 2 ∨ i = d - 1 ∨ i = d := by omega
  rcases cases with first | second | third
  · subst i
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 3) : ℕ) - (n + a - (d - 2) : ℕ)).toNat =
        2 * d + 1 by omega, end1]
  · subst i
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 3) : ℕ) - (n + a - (d - 1) : ℕ)).toNat =
        2 * d + 2 by omega, end2]
  · subst i
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + (a + 3) : ℕ) - (n + a - d : ℕ)).toNat =
        2 * d + 3 by omega, end3]

/-- The next actual grade follows from the first three literal base entries,
the measured predecessor family, and its fresh normalization. -/
theorem third_zero_support_of_endpoints [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (norm_third : Y (n - d) (d + (d + (a + 3))) = 0)
    (three : a + 3 ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank1 : F (-(1 : ZMod d)) = 0) (blank2 : F (-(2 : ZMod d)) = 0)
    (blank3 : F (-(3 : ZMod d)) = 0)
    (end1 : Y (2 * d + 1) (n + a - (d - 2)) = 0)
    (end2 : Y (2 * d + 2) (n + a - (d - 1)) = 0)
    (end3 : Y (2 * d + 3) (n + a - d) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 3))) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have prior := third_zero_prior D post norm norm_next norm_second three ed zero blank1 blank2
  have base := third_zero_base D post three ed end1 end2 end3
  apply zero_high_support D post (b := a + 3) (by omega) three ed zero ?_ prior base
    norm_third sum ne
  intro r r0 rt
  have choices : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases choices with rfl | rfl | rfl
  · simpa using blank1
  · simpa using blank2
  · simpa using blank3

 
/-- The first third-grade endpoint is produced; only the two later actual
small-site entries remain explicit. -/
theorem third_zero_support_of_last_endpoints [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (norm_second : Y (n - d) (d + (d + (a + 2))) = 0)
    (norm_third : Y (n - d) (d + (d + (a + 3))) = 0)
    (three : a + 3 ≤ e) (ed : e < d) (zero : F 0 = 0)
    (blank1 : F (-(1 : ZMod d)) = 0) (blank2 : F (-(2 : ZMod d)) = 0)
    (blank3 : F (-(3 : ZMod d)) = 0)
    (end2 : Y (2 * d + 2) (n + a - (d - 1)) = 0)
    (end3 : Y (2 * d + 3) (n + a - d) = 0)
    {x q : ℕ} (sum : x + q = n + (d + (a + 3))) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have prior := third_zero_prior D post norm norm_next norm_second three ed zero blank1 blank2
  have end1 := third_first_endpoint_zero D post three ed prior zero blank1 blank2
  exact third_zero_support_of_endpoints D post norm norm_next norm_second norm_third three ed
    zero blank1 blank2 blank3 end1 end2 end3 sum ne

 
/-- Conditional induction through `d+e`: each grade consumes only its
actual short regular sites and fresh normalization, never its own cap
support as an input. -/
theorem zero_high_through [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 = 0)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (norms : ∀ b, a ≤ b → b ≤ e → Y (n - d) (d + (d + b)) = 0)
    (short : ∀ b, a < b → b ≤ e → ∀ i : ℕ,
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
    have prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
        x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
      intro g lo hi x q sum ne
      have sub : g - d < b := by omega
      have goal := ih (g - d) sub (by omega) (by omega) x q
      apply goal
      · convert sum using 1
        omega
      · exact ne
    have small := zero_high_base D post strict be ed (short b strict be)
    apply zero_high_support D post strict be ed zero ?_ prior small
      (norms b (by omega) be) sum ne
    intro r r0 rb
    exact blank r r0 (by omega)

 
/-- Zero-phase cap support at every higher grade through `d+e`, derived by
strong induction on actual arrays. The real post rows, negative blank
interval, and each fresh normalization remain explicit physical inputs. -/
theorem zero_high_complete [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 = 0)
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
      intro g lo hi x q sum ne
      have sub : g - d < b := by omega
      have goal := ih (g - d) sub (by omega) (by omega) x q
      apply goal
      · convert sum using 1
        omega
      · exact ne
    have base := zero_high_base_derived D post strict be ed zero blank prior
    apply zero_high_support D post strict be ed zero ?_ prior base
      (norms b (by omega) be) sum ne
    intro r r0 rb
    exact blank r r0 (by omega)

 
/-- The regular `d`-step is available at every grade in the same
zero-phase induction, with the same normalization family. -/
theorem zero_high_complete_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ed : e < d) (zero : F 0 = 0)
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
  have all := zero_high_complete D post ed zero blank norms
  have prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
    intro g lo hi x q sum ne
    have use := all (g - d) (by omega) (by omega) x q
    apply use
    · convert sum using 1
      omega
    · exact ne
  have base := zero_high_base_derived D post strict be ed zero blank prior
  exact zero_high_step D post strict be ed prior base (norms b ab be) oj partner room

 
end SkewExistenceAyb.FirstGrid
