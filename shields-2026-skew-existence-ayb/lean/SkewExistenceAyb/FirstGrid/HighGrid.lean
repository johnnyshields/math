/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.Upper
import SkewExistenceAyb.FirstGrid.Drives
import SkewExistenceAyb.OneShort.WiderItem

/-!
# Higher tied grades (`subsec:tied-first`)

The regular induction on actual arrays remains valid at and beyond `d + a` if its
small-site base and the lower-grade cancellation data are supplied. The small-site
base is not obtained from the post rows at these grades. In particular, the first
grade `d + a` is not covered by `UpperData.upper`.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset
open PowerSeries (coeff)

variable {K : Type*} [Field K]
variable {d n a e N M P s : ℕ} {X Y : ℕ → ℕ → K}
variable {F : ZMod d → K} {B : ℤ → K}

/-- The settled lower grades furnish the cancellation data for the first
higher grade. The singular transfer is only used when `h+a ≠ d`. -/
theorem first_high_lower [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) :
    LowerGrades d n a N (d + a) X Y := by
  have := D.a_lt
  have := D.a_pos
  have := D.M4
  have st : ∀ g, 0 < g → g < d → Settled d n a M X Y g := fun g g0 gd =>
    D.toTiedData.settled g0 gd
  refine ⟨D.toSiteArrays, D.lead, fun g v g0 gs off ne => ?_, fun h h0 hs u du uA ow => ?_⟩
  · unfold lift zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast] at ne
    have sum : ((n : ℤ) + g - v).toNat + v = n + g := by omega
    rcases lt_trichotomy g d with gd | rfl | gd
    · obtain ⟨ag, c' | c'⟩ := (st g g0 gd).support _ v sum ne
      · exact ⟨ag, by omega⟩
      · exact absurd (c' ▸ dvd_rfl) off
    · exact absurd (D.grid_at_d sum ne).2 off
    · rcases (D.upper gd gs).1 _ v sum ne with c' | c'
      · exact ⟨by omega, by omega⟩
      · exact absurd (c' ▸ dvd_rfl) off
  have hd : h < d := by omega
  by_cases du' : d ∣ u
  swap
  · have r := (st h h0 hd).regular (n + a - u)
      (by rwa [show n + a - (n + a - u) = u by omega])
      (by
        intro c
        refine ow ?_
        rw [show n + a + d + h - u = (n + a - u + h) + d by omega]
        exact dvd_add c dvd_rfl)
      (by omega)
    rw [show n + a - (n + a - u) = u by omega,
      show n + a - (n + a - u + d) = u - d by omega] at r
    rw [show n + a + h - (u - d) = n + a - u + d + h by omega,
      show n + a + h - u = n + a - u + h by omega]
    exact r.symm
  have un : u ≤ n := by
    by_contra c
    have q := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub du' D.d_n) (by omega : u - n < d)
    omega
  obtain ⟨i, hi⟩ : d ∣ n - u := Nat.dvd_sub D.d_n du'
  rw [Nat.mul_comm] at hi
  have iM : i + 1 < M := by
    by_contra c
    have := Nat.mul_le_mul_right d (show M ≤ i + 1 by omega)
    have := D.grid
    rw [Nat.add_mul, Nat.one_mul] at *
    omega
  have sing : ∀ k < M, X (n - k * d) (a + k * d + h) = X n (a + h) := by
    intro k kM
    rcases lt_trichotomy (h + a) d with c | c | c
    · exact (st (h + a) (by omega) c).singular h h0 rfl k kM
    · refine absurd ?_ ow
      have h2 : d ∣ n + a + d + h := by
        rw [show n + a + d + h = n + d + d by omega]
        exact dvd_add (dvd_add D.d_n dvd_rfl) dvd_rfl
      exact Nat.dvd_sub h2 du'
    · have T : SiteArrays.TiedArrays d n a h N X Y := by
        refine ⟨D.toSiteArrays, hd, fun q => ?_, D.X_below, D.lead,
          fun x y g g0 gv sum ne => (st g g0 (by omega)).support x y sum ne,
          fun x y sum ne => (D.upper c hs).1 x y (by omega) ne⟩
        have m := Nat.dvd_sub q (dvd_rfl : d ∣ d)
        have := Nat.eq_zero_of_dvd_of_lt m (by omega : a + h - d < d)
        omega
      exact SiteArrays.tied_singular T D.grid D.three D.P_M D.P_lt D.sample D.odd D.periodic
        D.first D.active kM
  have e1 := sing i (by omega)
  have e2 := sing (i + 1) iM
  rw [show n - i * d = u by omega, show a + i * d + h = n + a + h - u by omega] at e1
  rw [Nat.add_mul, Nat.one_mul, show n - (i * d + d) = u - d by omega,
    show a + (i * d + d) + h = n + a + h - (u - d) by omega] at e2
  rw [e1, e2]

/-- Lower-grade information with the transfer required only when the
comparison multiplier at the actual private leg is nonzero. -/
structure ActiveLowerGrades (d n a N s : ℕ) (X Y : ℕ → ℕ → K) : Prop
    extends SiteArrays d n a N X Y where
  lead : ∀ x y, x + y = n → Y x y ≠ 0 → d ∣ x
  caps : ∀ g v, 0 < g → g < s → ¬d ∣ v → lift Y n g v ≠ 0 → a < g ∧ v + d = n + g
  step_active : ∀ g v, 0 < g → g < s → ¬d ∣ v → lift Y n g v ≠ 0 →
    ∀ u, d + (s - g) ≤ u → u ≤ n + a → ¬d ∣ n + a + d + (s - g) - u →
      X (u - d) (n + a + (s - g) - (u - d)) =
        X u (n + a + (s - g) - u)

/-- The old unconditional transfer package is a special case. -/
theorem LowerGrades.toActive (L : LowerGrades d n a N s X Y) :
    ActiveLowerGrades d n a N s X Y := by
  refine ⟨L.toSiteArrays, L.lead, L.caps, ?_⟩
  intro g v g0 gs ov ne u du uA ow
  have ag := (L.caps g v g0 gs ov ne).1
  exact L.step (s - g) (by omega) (by omega) u du uA ow

namespace ActiveLowerGrades

/-- Each earlier private leg cancels, with no transfer asked of a zero
comparison coefficient. -/
theorem leg_off (L : ActiveLowerGrades d n a N s X Y) {g u v w : ℕ} (gs : g < s)
    (ov : ¬d ∣ v) (ow : ¬d ∣ w) (uA : u ≤ n + a) (wA : w ≤ n + a)
    (sum : u + v + w = n + (n + a) + s) :
    lift Y n g v * (X u (n + a + s - g - u) + X w (n + a + s - g - w)) = 0 := by
  by_cases zero : lift Y n g v = 0
  · rw [zero, zero_mul]
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · unfold lift zEntry at zero
    split_ifs at zero with c
    swap
    · exact absurd rfl zero
    have vn : v ≤ n := by omega
    rw [show ((n : ℤ) + (0 : ℕ) - v).toNat = n - v by omega, Int.toNat_natCast] at zero
    have dv := Nat.dvd_sub L.d_n (L.lead _ _ (by omega) zero)
    rw [show n - (n - v) = v by omega] at dv
    exact absurd dv ov
  obtain ⟨ag, cap⟩ := L.caps g v g0 gs ov zero
  have du : d + (s - g) ≤ u := by omega
  have st := L.step_active g v g0 gs ov zero u du uA
    (by rwa [show n + a + d + (s - g) - u = w by omega])
  rw [show n + a + s - g - u = n + a + (s - g) - u by omega,
    show n + a + s - g - w = u - d by omega, L.X_skew w,
    show w = n + a + (s - g) - (u - d) by omega, st, add_neg_cancel, mul_zero]

private theorem off_iff (L : ActiveLowerGrades d n a N s X Y) {i : ℕ} (iA : i ≤ n + a) :
    ¬d ∣ n + a - i ↔ (i : ZMod d) ≠ a := by
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.d_n
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub iA, Nat.cast_add, n0, zero_add, sub_eq_zero,
    ne_comm]

private theorem private_sites (L : ActiveLowerGrades d n a N s X Y) {u v w : ℕ}
    (ou : ¬d ∣ u) (ov : ¬d ∣ v) (ow : ¬d ∣ w) (uA : u ≤ n + a) (vA : v ≤ n + a)
    (wA : w ≤ n + a) (sum : u + v + w = n + (n + a) + s) :
    lift Y n s u * (X v (n + a - v) + X w (n + a - w))
      + lift Y n s v * (X u (n + a - u) + X w (n + a - w))
      + lift Y n s w * (X u (n + a - u) + X v (n + a - v)) = 0 := by
  have eq := L.toSiteArrays.sites uA vA wA sum
  have old : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    L.toSiteArrays.old_off ox _
  rw [old u v w ou, old v w u ov, old w u v ow, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero fun g hg => ?_, zero_add] at eq
  · rwa [show n + a + s - s - u = n + a - u by omega,
      show n + a + s - s - v = n + a - v by omega,
      show n + a + s - s - w = n + a - w by omega] at eq
  · have gs := mem_range.1 hg
    rw [L.leg_off gs ou ow vA wA (by omega), L.leg_off gs ov ow uA wA sum,
      L.leg_off gs ow ov uA vA (by omega), add_zero, add_zero]

private theorem flip (L : ActiveLowerGrades d n a N s X Y) {v w : ℕ} (sum : v + w = n + s) :
    lift Y n s v = -lift Y n s w := by
  unfold lift
  rw [zEntry_skew L.Y_skew]
  congr 2 <;> omega

/-- The regular private-split induction with only active lower transfers.
The remaining small-site base is still explicit. -/
theorem regular_vanish [NeZero d] [NeZero (2 : K)] (L : ActiveLowerGrades d n a N s X Y)
    (s0 : 0 < s) {F : ZMod d → K} (cyc : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0)
    {i : ℕ} (i0 : 0 < i) (room : i + s < n + 2 * a) (iA : i ≤ n + a)
    (r1 : (i : ZMod d) ≠ a) (r2 : (i : ZMod d) ≠ a - s) :
    lift Y n s (n + a - i) = 0 := by
  have := L.a_lt
  have := L.a_pos
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases le_or_gt i d with c | c
  · exact base i i0 c r1 r2
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.d_n
  obtain ⟨x, x1, x2, nz⟩ := split_exists cyc r1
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
  have o1 : ¬d ∣ u1 := (L.off_iff (by omega)).2 (by rw [c1]; exact x1)
  have o2 : ¬d ∣ u2 := (L.off_iff (by omega)).2 (by rw [c2]; exact x2)
  have o3 : ¬d ∣ u3 := (L.off_iff (by omega)).2 nk
  have eq := L.private_sites (u := u1) (v := u2) (w := u3) o1 o2 o3 (by omega) (by omega)
    (by omega) (by omega)
  have F1 : X u1 (n + a - u1) = F x := by
    rw [show n + a - u1 = i1 by omega, hu1, sample i1 p1.1 (by omega), c1]
  have F2 : X u2 (n + a - u2) = F (i - x) := by
    rw [show n + a - u2 = i2 by omega, hu2, sample i2 (by omega) (by omega), c2]
  have F3 : X u3 (n + a - u3) = F (2 * a - s - i) := by
    rw [show n + a - u3 = k by omega, hu3, sample k k0 kA, ck]
  rw [F1, F2, F3] at eq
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
  rw [L.flip (show n + a - i + u3 = n + s by omega), u30, neg_zero]

/-- Anchor step with only active lower transfers; the endpoint and the
remaining current regular vanishing are inputs to `offoff`, not hidden
hypotheses on earlier list coefficients. -/
theorem step_off [NeZero d] [NeZero (2 : K)] (D : TiedData d n a e N M P X Y F B)
    (s0 : 0 < s) (L : ActiveLowerGrades d n a N s X Y)
    (offoff : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + s) = 0)
    (anchorTerm : ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + s →
      lift Y n g (n - d) * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + s) (room : j + d + s ≤ n + a) :
    X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := by
  have := D.a_lt
  have := D.a_pos
  have := D.M4
  have := D.fit
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  set k := n + a - d - s - j with hk
  set u := n - d with hu
  set v := n + a - j with hv
  set w := n + a - k with hw
  have wval : w = d + s + j := by omega
  have ow : ¬d ∣ w := by
    rw [wval, Nat.add_assoc, Nat.dvd_add_right dvd_rfl, Nat.add_comm]
    exact partner
  have du : d ∣ u := Nat.dvd_sub D.d_n dvd_rfl
  have sum : u + v + w = n + (n + a) + s := by omega
  have uA : u ≤ n + a := by omega
  have vA : v ≤ n + a := by omega
  have wA : w ≤ n + a := by omega
  have eq := D.toSiteArrays.sites (u := u) (v := v) (w := w) uA vA wA sum
  have oldu : SiteArrays.oldLeg X Y n a u v w = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X u p = 0
    · rw [c, zero_mul]
    exfalso
    obtain ⟨q, rfl⟩ := (D.X_old u p (by omega) c).2
    have q2 : q < 2 := by
      by_contra b
      have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
      omega
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact c (by rw [Nat.mul_zero]; exact D.toSiteArrays.X_axis u)
    · exact c (by rw [Nat.mul_one]; exact D.anchor)
  have oldp : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    D.toSiteArrays.old_off ox _
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have top : lift Y n s u = 0 := by
    rw [entry s u (by omega), show n + s - u = d + s by omega, D.Y_skew, hu, norm, neg_zero]
  have lead_v : lift Y n 0 v = 0 := by
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [show ((n : ℤ) + (0 : ℕ) - v).toNat = n - v by omega, Int.toNat_natCast]
    by_contra ne
    have := Nat.dvd_sub D.d_n (D.lead _ _ (by omega) ne)
    rw [show n - (n - v) = v by omega] at this
    exact oj this
  have lead_w : lift Y n 0 w = 0 := by
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [show ((n : ℤ) + (0 : ℕ) - w).toNat = n - w by omega, Int.toNat_natCast]
    by_contra ne
    have := Nat.dvd_sub D.d_n (D.lead _ _ (by omega) ne)
    rw [show n - (n - w) = w by omega] at this
    exact ow this
  have Xu : X u (n + a - u) = F a := by
    have e1 := D.values (a + d) (by omega) (by omega)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero] at e1
    rwa [show n + a - (a + d) = u by omega, show a + d = n + a - u by omega] at e1
  have current : ∀ i i' : ℕ, i + i' + d + s = n + a → ¬d ∣ n + a - i → ¬d ∣ n + a - i' →
      lift Y n s (n + a - i) * (X u (n + a - u) + X (n + a - i') (n + a - (n + a - i'))) = 0 := by
    intro i i' e2 oi oi'
    have := D.M4
    set y := n + a - i with hy
    rcases Nat.lt_or_ge (n + s) y with c | ys
    · have : lift Y n s y = 0 := by
        unfold lift zEntry
        rw [ite_eq_right (by omega)]
      rw [this, zero_mul]
    by_cases mix : d ∣ n + s - y
    swap
    · rw [entry s y ys, offoff _ _ (by omega) mix oi, zero_mul]
    rcases Nat.eq_zero_or_pos i' with c | c
    · have yv : y = d + s := by omega
      rw [entry s y (by omega), show n + s - y = n - d by omega, yv, norm, zero_mul]
    have Xi : X (n + a - i') (n + a - (n + a - i')) = F i' := by
      rw [show n + a - (n + a - i') = i' by omega, D.values i' c (by omega)]
    have i0 : (i' : ZMod d) = 0 := by
      have m := (ZMod.natCast_eq_zero_iff _ _).2 mix
      have c2 := congrArg (Nat.cast : ℕ → ZMod d) (show i' + d + (n + s - y) = n by omega)
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero, m, add_zero, n0] at c2
      exact c2
    have o := D.cycle.odd 0
    rw [sub_zero] at o
    rw [Xu, Xi, i0, o, neg_add_cancel, mul_zero]
  have vj : n + a - j = v := rfl
  have wk : n + a - k = w := rfl
  have cv := current j k (by omega) oj (by rwa [wk])
  have cw := current k j (by omega) (by rwa [wk]) oj
  rw [vj, wk] at cv
  rw [wk, vj] at cw
  rw [oldu, oldp v w u oj, oldp w u v ow, add_zero, add_zero, add_zero, sum_range_succ',
    sum_eq_zero fun g hg => ?_, zero_add] at eq
  swap
  · have := mem_range.1 hg
    rcases (show g + 1 ≤ s by omega).lt_or_eq with c | c
    · rw [anchorTerm (g + 1) (by omega) c v w oj ow vA wA sum, zero_add,
        L.leg_off c oj ow uA wA sum, L.leg_off c ow oj uA vA (by omega), add_zero]
    · rw [c, top, zero_mul, zero_add, show n + a + s - s - u = n + a - u by omega,
        show n + a + s - s - v = n + a - v by omega,
        show n + a + s - s - w = n + a - w by omega, cv, cw, add_zero]
  have piv : lift Y n 0 u = Y d (n - d) := by
    rw [entry 0 u (by omega), show n + 0 - u = d by omega]
  have Zv : X v (n + a + s - 0 - v) = X (n + a - j) (j + s) := by
    rw [show n + a + s - 0 - v = j + s by omega]
  have Zw : X w (n + a + s - 0 - w) = -X (n + a - (j + d)) (j + d + s) := by
    rw [D.X_skew, show n + a + s - 0 - w = n + a - (j + d) by omega,
      show w = j + d + s by omega]
  rw [lead_v, lead_w, zero_mul, zero_mul, add_zero, add_zero, piv, Zv, Zw,
    ← sub_eq_add_neg] at eq
  exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_left D.pivot)

/-- Inactive grid test using only active private-leg transfers. The
last-window and moving-class hypotheses are explicit. -/
theorem grid_vanish [NeZero d] [NeZero (2 : K)] (L : ActiveLowerGrades d n a N s X Y) (s0 : 0 < s)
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
  have := L.a_lt
  have := L.a_pos
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.d_n
  have I0 : (I : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dI
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro c
    have := Nat.le_of_dvd L.a_pos c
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
  have oj : ¬d ∣ uj := (L.off_iff (by omega)).2 (by rw [cj]; exact x1)
  have ok : ¬d ∣ uk := (L.off_iff (by omega)).2 nk
  have sum : I + uj + uk = n + (n + a) + s := by omega
  have IA : I ≤ n + a := by omega
  have eq := L.toSiteArrays.sites (u := I) (v := uj) (w := uk) IA (by omega) (by omega) sum
  have oldI : SiteArrays.oldLeg X Y n a I uj uk = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X I p = 0
    · rw [c, zero_mul]
    exfalso
    have dp := (L.X_old I p (by omega) c).2
    have np : n ≤ I + p := by
      by_contra b
      exact c (X_below _ _ (by omega))
    have dq : d ∣ p - (n - I) := Nat.dvd_sub dp (Nat.dvd_sub L.d_n dI)
    have q := Nat.eq_zero_of_dvd_of_lt dq (by omega : p - (n - I) < d)
    exact c (by rw [show p = n - I by omega]; exact old)
  have oldp : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    L.toSiteArrays.old_off ox _
  rw [oldI, oldp uj uk I oj, oldp uk I uj ok, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero fun g hg => ?_, zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [L.leg_off gs oj ok IA (by omega) sum, L.leg_off gs ok oj IA (by omega) (by omega),
      add_zero, add_zero]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    swap
    · exact below g g0 gs uj uk oj ok (by omega) (by omega) sum
    have e1 : X uj (n + a + s - 0 - uj) = X (n + a - j) (j + s) := by
      rw [show n + a + s - 0 - uj = j + s by omega]
    have e2 : X uk (n + a + s - 0 - uk) = -X (I + a - j) (n + s + j - I) := by
      rw [L.X_skew, show n + a + s - 0 - uk = I + a - j by omega,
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

end ActiveLowerGrades

/-- At the first higher grade `d+a`, the whole physical post rows alone supply
the small-site base: a regular small site `i` lies in `1,…,d-1`, and its
actual first exponent is `d+i`. -/
theorem first_high_base [NeZero d] (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + a : ℕ) : ZMod d) → lift Y n (d + a) (n + a - i) = 0 := by
  intro i i0 id _ ri
  have := D.a_lt
  have := D.M4
  have ine : i ≠ d := by
    intro eq
    apply ri
    rw [eq, Nat.cast_add, ZMod.natCast_self]
    simp
  have ix : i < d := by omega
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + ((d + a : ℕ) : ℤ) - (n + a - i : ℕ)).toNat = d + i by omega]
  exact post (d + i) (n + a - i) (by omega) (by omega)

/-- At `s=d+a`, the first lower-grade term at the anchor is paid by two
individual `d`-shifts of the already settled list of grade `a`. This is the
grade-`d` term in the anchor calculation of `subsec:tied-first`. -/
theorem first_high_anchor_grade_d [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    {v w : ℕ} (ov : ¬d ∣ v) (ow : ¬d ∣ w)
    (vA : v ≤ n + a) (wA : w ≤ n + a)
    (sum : n - d + v + w = n + (n + a) + (d + a)) :
    lift Y n d (n - d) *
      (X v (n + a + (d + a) - d - v) +
       X w (n + a + (d + a) - d - w)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set j := n + a - v with hj
  have oj : ¬d ∣ n + a - j := by rwa [show n + a - j = v by omega]
  have opart : ¬d ∣ j + a := fun c => by
    refine ow ?_
    rw [show w = j + a + d + d by omega]
    exact dvd_add (dvd_add c dvd_rfl) dvd_rfl
  have shifts := iterate_step (h := a) (D.toTiedData.settled D.a_pos D.a_lt).regular
    2 j oj opart (by omega)
  have e1 : X v (n + a + (d + a) - d - v) = X (n + a - j) (j + a) := by
    rw [show n + a - j = v by omega, show n + a + (d + a) - d - v = j + a by omega]
  have e2 : X w (n + a + (d + a) - d - w) =
      -X (n + a - (j + 2 * d)) (j + 2 * d + a) := by
    rw [D.X_skew, show n + a + (d + a) - d - w = n + a - (j + 2 * d) by omega,
      show w = j + 2 * d + a by omega]
  rw [e1, e2, shifts, add_neg_cancel, mul_zero]

/-- All lower-grade anchor terms at the first higher grade cancel. Caps below
and above `d` vanish on this leg; the remaining grade is paid by individual
shifts in `first_high_anchor_grade_d`. -/
theorem first_high_anchor [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) :
    ∀ g, 0 < g → g < d + a → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + (d + a) →
      lift Y n g (n - d) * (X v (n + a + (d + a) - g - v) +
        X w (n + a + (d + a) - g - w)) = 0 := by
  intro g g0 gs v w ov ow vA wA sum
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have val : lift Y n g (n - d) = Y (d + g) (n - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - (n - d : ℕ)).toNat = d + g by omega]
  rcases lt_trichotomy g d with gd | rfl | gd
  · have zero : Y (d + g) (n - d) = 0 := by
      by_contra ne
      obtain ⟨_, h | h⟩ := (D.toTiedData.settled g0 gd).support (d + g) (n - d) (by omega) ne
      all_goals omega
    rw [val, zero, zero_mul]
  · exact first_high_anchor_grade_d D ov ow vA wA sum
  · have zero : Y (d + g) (n - d) = 0 := by
      by_contra ne
      rcases (D.upper gd gs).1 (d + g) (n - d) (by omega) ne with h | h <;> omega
    rw [val, zero, zero_mul]

/-- At a fitted interior old grid site, the two pulse values multiplying the
grade-`d` entry in the active triple `(I,n,n+d+a-I)` cancel individually.
The site need not be active for this identity; an application to an active
site additionally needs `X I (n-I) ≠ 0`. -/
theorem first_high_active_pulse [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    {I : ℕ} (dI : d ∣ I) (dI' : d < I) (In : I < n) :
    X n a + X (n + d + a - I) (I - d) = 0 ∧
      X I (n + a - I) + X (n + d + a - I) (I - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have InA : I ≤ n + a := by omega
  have cI : (I : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dI
  have cd : ((I - d : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_sub (by omega), cI, ZMod.natCast_self, sub_zero]
  have va := D.values a (by omega) (by omega)
  rw [show n + a - a = n by omega] at va
  have vi := D.values (n + a - I) (by omega) (by omega)
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  rw [show n + a - (n + a - I) = I by omega,
    Nat.cast_sub InA, Nat.cast_add, n0, cI, zero_add, sub_zero] at vi
  have vz := D.values (I - d) (by omega) (by omega)
  rw [show n + a - (I - d) = n + d + a - I by omega, cd] at vz
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  rw [va, vi, vz, odd, neg_add_cancel]
  exact ⟨rfl, rfl⟩

/-- The old-active triple at the first higher grade. The fitted active site is
strictly past `2d`; the positive grade-`d` pulse terms cancel by the actual
leading odd cycle, and the lower grades use the previously settled caps. -/
theorem first_high_old_active [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {I : ℕ} (dI : d ∣ I) (Ibig : 2 * d < I) (In : I < n)
    (act : X I (n - I) ≠ 0) : Y I (n + (d + a) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have := D.fit
  set s := d + a with hs
  set z := n + s - I with hz
  have oz : ¬d ∣ z := by
    intro dz
    have v : d ∣ n + d + a := by
      have v := dvd_add dz dI
      rwa [show z + I = n + d + a by omega] at v
    have da : d ∣ a := (Nat.dvd_add_right (dvd_add D.d_n dvd_rfl)).1 v
    have := Nat.le_of_dvd D.a_pos da
    omega
  have zA : z ≤ n + a := by omega
  have sum : I + n + z = n + (n + a) + d := by omega
  have eq := D.toSiteArrays.sites (s := d) (u := I) (v := n) (w := z)
    (by omega) (by omega) zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have gI : ∀ g < d, lift Y n g I = 0 := by
    intro g gd
    rw [entry g I (by omega)]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · rw [Nat.add_zero, D.Y_skew, D.disjoint I (n - I) (by omega) act, neg_zero]
    by_contra nz
    obtain ⟨_, q | q⟩ := (D.toTiedData.settled g0 gd).support (n + g - I) I (by omega) nz
    · have gdiv : d ∣ g := by
        have v : d ∣ n + g := by
          rw [show n + g = I + d by omega]
          exact dvd_add dI dvd_rfl
        exact (Nat.dvd_add_right D.d_n).1 v
      have := Nat.eq_zero_of_dvd_of_lt gdiv gd
      omega
    · omega
  have gn : ∀ g < d, lift Y n g n = 0 := by
    intro g gd
    rw [entry g n (by omega), show n + g - n = g by omega]
    exact D.below g n gd
  have gz : ∀ g ≤ d, lift Y n g z = 0 := by
    intro g gd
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
    rcases lt_or_eq_of_le gd with gd | rfl
    · obtain ⟨_, cap | cap⟩ := (D.toTiedData.settled g0 gd).support (n + g - z) z (by omega) nz
      · have div : d ∣ I - 2 * d := Nat.dvd_sub dI (dvd_mul_left d 2)
        have iz : I - 2 * d = 0 := Nat.eq_zero_of_dvd_of_lt div (by omega)
        omega
      · exact oz (cap ▸ dvd_rfl)
    · exact oz (D.grid_at_d (by omega) nz).2
  have pulse := first_high_active_pulse D dI (by omega) In
  rw [show n + d + a - I = z by omega] at pulse
  have gradeD :
      lift Y n d I * (X n (n + a + d - d - n) + X z (n + a + d - d - z))
      + lift Y n d n * (X I (n + a + d - d - I) + X z (n + a + d - d - z))
      + lift Y n d z * (X I (n + a + d - d - I) + X n (n + a + d - d - n)) = 0 := by
    rw [gz d le_rfl, zero_mul, add_zero,
      show n + a + d - d - n = a by omega,
      show n + a + d - d - z = I - d by omega,
      show n + a + d - d - I = n + a - I by omega,
      pulse.1, pulse.2, mul_zero, mul_zero, add_zero]
  rw [sum_range_succ, sum_eq_zero (fun g hg => ?_), zero_add, gradeD, zero_add] at eq
  swap
  · have gd := mem_range.1 hg
    rw [gI g gd, gn g gd, gz g (by omega), zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  have oldz : SiteArrays.oldLeg X Y n a z I n = 0 := D.toSiteArrays.old_off oz _
  have oldn : SiteArrays.oldLeg X Y n a n z I = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X n p = 0
    · rw [c, zero_mul]
    exfalso
    have p0 := Nat.eq_zero_of_dvd_of_lt (D.X_old n p (by omega) c).2 (by omega : p < d)
    exact c (by rw [p0]; exact D.toSiteArrays.X_axis n)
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

/-- Old activity forces the fitted site beyond `2d`: the reflected old entry
can occur only at an age divisible by the old period `P ≥ 3`. -/
theorem first_high_active_fit [NeZero d] (D : UpperData d n a e N M P X Y F B)
    {I : ℕ} (dI : d ∣ I) (In : I < n) (act : X I (n - I) ≠ 0) :
    2 * d < I := by
  have := D.three
  have := D.grid
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨i, hi⟩ := dI
  have id : I = i * d := by simpa [Nat.mul_comm] using hi
  have i0 : 0 < i := by
    by_contra c
    have iz : i = 0 := by omega
    have I0 : I = 0 := by simp [id, iz]
    exact act (by rw [I0]; exact D.X_row _)
  have iM : i ≤ M := by
    by_contra c
    have hmul := Nat.mul_le_mul_right d (show M ≤ i by omega)
    have : M * d ≤ i * d := by simpa [Nat.mul_comm] using hmul
    omega
  have active : X (n - i * d) (i * d) ≠ 0 := by
    rw [← id, D.X_skew]
    exact neg_ne_zero.2 act
  have pi := D.active i iM active
  have p_le := Nat.le_of_dvd i0 pi
  have big := Nat.mul_le_mul_right d (show 3 ≤ i by omega)
  have : 3 * d ≤ i * d := by simpa [Nat.mul_comm] using big
  omega

/-- The active triple applies to every active old grid site, without a fitted
inequality as an extra premise. -/
theorem first_high_old_active_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {I : ℕ} (dI : d ∣ I) (In : I < n) (act : X I (n - I) ≠ 0) :
    Y I (n + (d + a) - I) = 0 :=
  first_high_old_active D post dI (first_high_active_fit D dI In act) In act

/-- If the zero phase is blank, the first higher shift has a moving
representative strictly inside the short interval `0<j<d`: the omitted
zero residue in `moving_exists` is exactly what makes both legs positive. -/
theorem first_high_short_mover [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B) (blank : F 0 = 0) :
    ∃ j : ℕ, 0 < j ∧ j < d ∧ (j : ZMod d) ≠ a ∧
      (j : ZMod d) ≠ -(a : ZMod d) ∧ F j ≠ F (j + a) := by
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    have := D.a_lt
    omega
  obtain ⟨x, xa, xn, x0, move⟩ := moving_exists D.cycle a0 a0 (Or.inr blank)
  have xne : x ≠ 0 := by simpa using x0
  have vp : 0 < x.val := by
    by_contra c
    exact xne ((ZMod.val_eq_zero x).1 (by omega))
  refine ⟨x.val, vp, ZMod.val_lt x, ?_, ?_, ?_⟩
  · simpa using xa
  · simpa using xn
  · simpa using move

/-- At the first short inactive site `I=2d`, the literal zero and its reflected
partner combine rather than requiring a private moving representative. This
covers the case `F 0 ≠ 0`; the explicitly stated history is the cancellation
on the grid leg at all earlier grades, including the grade-zero slide. -/
theorem first_high_short_inactive [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (old : X (2 * d) (n - 2 * d) = 0) (F0 : F 0 ≠ 0)
    (history : ∀ g, g < d + a →
      lift Y n g (2 * d) *
        (X (n + a) (n + a + (d + a) - g - (n + a)) +
         X (n + a - d) (n + a + (d + a) - g - (n + a - d))) = 0) :
    Y (2 * d) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have L := first_high_lower D
  have dn0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have da : ¬d ∣ a := fun h => by
    have := Nat.le_of_dvd D.a_pos h
    omega
  have ov : ¬d ∣ n + a := fun h => da ((Nat.dvd_add_right D.d_n).1 h)
  have ow : ¬d ∣ n + a - d := fun h => by
    apply ov
    have := dvd_add h (dvd_rfl : d ∣ d)
    rwa [show n + a - d + d = n + a by omega] at this
  have sum : 2 * d + (n + a) + (n + a - d) = n + (n + a) + (d + a) := by omega
  have eq := D.toSiteArrays.sites (s := d + a) (u := 2 * d) (v := n + a) (w := n + a - d)
    (by omega) (by omega) (by omega) sum
  have oldv : SiteArrays.oldLeg X Y n a (n + a) (n + a - d) (2 * d) = 0 :=
    D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a (n + a - d) (2 * d) (n + a) = 0 :=
    D.toSiteArrays.old_off ow _
  have oldu : SiteArrays.oldLeg X Y n a (2 * d) (n + a) (n + a - d) = 0 := by
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X (2 * d) p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old (2 * d) p (by omega) z).2
    have np : n ≤ 2 * d + p := by
      by_contra b
      exact z (D.X_below _ _ (by omega))
    have div : d ∣ p - (n - 2 * d) :=
      Nat.dvd_sub dp (Nat.dvd_sub D.d_n (dvd_mul_left d 2))
    have diff := Nat.eq_zero_of_dvd_of_lt div (by omega : p - (n - 2 * d) < d)
    exact z (by rw [show p = n - 2 * d by omega]; exact old)
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [history g gs, L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
  have fa : X (2 * d) (n + a - 2 * d) = F a := by
    have vv := D.values (n + a - 2 * d) (by omega) (by omega)
    have z : ((n + a - 2 * d : ℕ) : ZMod d) = a := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, dn0, zero_add,
        Nat.cast_mul, ZMod.natCast_self, mul_zero, sub_zero]
    rw [show n + a - (n + a - 2 * d) = 2 * d by omega, z] at vv
    exact vv
  have fz : X (n + a - d) d = F 0 := by
    have vv := D.values d (by omega) (by omega)
    rwa [ZMod.natCast_self] at vv
  have ax : X (n + a) (n + a - (n + a)) = 0 := by simp [D.toSiteArrays.X_axis]
  have l1 : lift Y n (d + a) (2 * d) = Y (n + a - d) (2 * d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a : ℕ) - (2 * d : ℕ)).toNat = n + a - d by omega]
  have l3 : lift Y n (d + a) (n + a - d) = Y (2 * d) (n + a - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a : ℕ) - (n + a - d : ℕ)).toNat = 2 * d by omega]
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  rw [show n + a + (d + a) - (d + a) - (2 * d) = n + a - 2 * d by omega,
    show n + a + (d + a) - (d + a) - (n + a) = n + a - (n + a) by omega,
    show n + a + (d + a) - (d + a) - (n + a - d) = d by omega,
    fa, ax, fz, odd, l1, l3, D.Y_skew (n + a - d) (2 * d)] at eq
  have two : (2 : K) ≠ 0 := NeZero.ne _
  have target : Y (2 * d) (n + a - d) * (2 * F 0) = 0 := by linear_combination -eq
  exact (mul_eq_zero.1 target).resolve_right (mul_ne_zero two F0)

/-- The short moving probe when `F 0 = 0`. The only outstanding input is
the lower-grade cancellation at its grid leg; the two private current legs
vanish by the real post rows. -/
theorem first_high_short_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (old : X (2 * d) (n - 2 * d) = 0) (blank : F 0 = 0)
    (history : ∀ j, 0 < j → j < d → (j : ZMod d) ≠ a → (j : ZMod d) ≠ -(a : ZMod d) →
      ∀ g, g < d + a →
      lift Y n g (2 * d) *
        (X (n + a - j) (n + a + (d + a) - g - (n + a - j)) +
         X (n + a - (d - j)) (n + a + (d + a) - g - (n + a - (d - j)))) = 0) :
    Y (2 * d) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have L := first_high_lower D
  obtain ⟨j, j0, jd, ja, jna, move⟩ := first_high_short_mover D blank
  set k := d - j with hk
  set v := n + a - j with hv
  set w := n + a - k with hw
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have ck : (k : ZMod d) = -(j : ZMod d) := by
    rw [hk, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have ov : ¬d ∣ v := by
    rw [← ZMod.natCast_eq_zero_iff, hv, Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add]
    exact fun h => ja (by linear_combination -h)
  have ow : ¬d ∣ w := by
    rw [← ZMod.natCast_eq_zero_iff, hw, Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add, ck]
    exact fun h => jna (by linear_combination h)
  have sum : 2 * d + v + w = n + (n + a) + (d + a) := by omega
  have eq := D.toSiteArrays.sites (s := d + a) (u := 2 * d) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldv : SiteArrays.oldLeg X Y n a v w (2 * d) = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w (2 * d) v = 0 := D.toSiteArrays.old_off ow _
  have oldu : SiteArrays.oldLeg X Y n a (2 * d) v w = 0 := by
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X (2 * d) p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old (2 * d) p (by omega) z).2
    have np : n ≤ 2 * d + p := by
      by_contra b
      exact z (D.X_below _ _ (by omega))
    have div : d ∣ p - (n - 2 * d) :=
      Nat.dvd_sub dp (Nat.dvd_sub D.d_n (dvd_mul_left d 2))
    have diff := Nat.eq_zero_of_dvd_of_lt div (by omega : p - (n - 2 * d) < d)
    exact z (by rw [show p = n - 2 * d by omega]; exact old)
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [history j j0 jd ja jna g gs, L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
  have fv : X v (n + a - v) = F j := by
    rw [hv, show n + a - (n + a - j) = j by omega, D.values j j0 (by omega)]
  have fw : X w (n + a - w) = -F (j + a) := by
    rw [hw, show n + a - (n + a - k) = k by omega, D.values k (by omega) (by omega), ck]
    have odd := D.cycle.odd (j + a)
    rw [show (a : ZMod d) - (j + a) = -j by ring] at odd
    exact odd
  have lv : lift Y n (d + a) v = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a : ℕ) - v).toNat = d + j by omega]
    exact post (d + j) v (by omega) (by omega)
  have lw : lift Y n (d + a) w = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a : ℕ) - w).toNat = d + k by omega]
    exact post (d + k) w (by omega) (by omega)
  rw [show n + a + (d + a) - (d + a) - v = n + a - v by omega,
    show n + a + (d + a) - (d + a) - w = n + a - w by omega,
    lv, lw, zero_mul, zero_mul, add_zero, add_zero, fv, fw, ← sub_eq_add_neg] at eq
  have lu := (mul_eq_zero.1 eq).resolve_right (sub_ne_zero.2 move)
  unfold lift zEntry at lu
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + a : ℕ) - (2 * d : ℕ)).toNat = n + a - d by omega] at lu
  rw [D.Y_skew, lu, neg_zero]

/-- At a later grade `d+b`, the physically available post rows pay the
small-site base until the final `b-a` positions of the step. -/
theorem later_high_base_post [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {b i : ℕ} (ab : a < b) (be : b ≤ e) (ed : e < d)
    (i0 : 0 < i) (id : i ≤ d) (fit : i + b < d + a) :
    lift Y n (d + b) (n + a - i) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have h : a < i + b := by omega
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + b : ℕ) - (n + a - i : ℕ)).toNat = d + i + b - a by omega]
  exact post (d + i + b - a) (n + a - i) (by omega) (by omega)

/-- Lower products with list grade at least `d` vanish at every actual leg:
their comparison grade is at most `b≤e`. No grade-`d` transfer is needed for
such a term. This is the grade-aware replacement for the unnecessary part of
the `LowerGrades.step` contract. -/
theorem later_high_low_history
    (D : UpperData d n a e N M P X Y F B)
    {b g v : ℕ} (be : b ≤ e) (g0 : 0 < g) (gs : g ≤ d + b)
    (long : d ≤ d + b - g) : lift Y n g v = 0 := by
  have ge : g ≤ e := by omega
  unfold lift zEntry
  split_ifs with h
  swap
  · rfl
  rw [Int.toNat_natCast]
  apply D.grades
  · omega
  · omega

/-- The two actual blank phases for a short proper representative omitted by
the later-grade post-row fit. The blank input is exactly the negative portion
of `eq:common-small`; oddness supplies its paired positive phase. The endpoint
`i=d` is deliberately excluded, since it is the zero phase. -/
theorem later_high_short_blanks [NeZero d]
    (D : UpperData d n a e N M P X Y F B)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    {b i : ℕ} (_ab : a < b) (be : b ≤ e) (_ed : e < d)
    (id : i < d) (short : d + a ≤ i + b) :
    F i = 0 ∧ F ((a : ZMod d) - i) = 0 := by
  have := D.a_lt
  have r0 : 0 < d - i := by omega
  have re : d - i ≤ e - a := by omega
  have eq : (i : ZMod d) = -((d - i : ℕ) : ZMod d) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg]
  have v := blank (d - i) r0 re
  rw [← eq] at v
  have odd := D.cycle.odd i
  rw [v, neg_zero] at odd
  exact ⟨v, odd⟩

/-- The first higher grade and all subsequent grades through `d + e`: the regular
vanishing on actual entries, conditional on the small-site base and lower-grade
cancellations. No post rows at the current grade are assumed. -/
theorem high_regular [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (L : LowerGrades d n a N s X Y) (lo : d + a ≤ s) (_hi : s ≤ d + e)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    {x q : ℕ} (sum : x + q = n + s) (ox : ¬d ∣ x) (oq : ¬d ∣ q)
    (fit : s < x + a) (proper : s < q) : Y x q = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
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

/-- The regular vanishing on the whole box once the small boundary triangle is
separately controlled. This boundary hypothesis is distinct from post-row
vanishing and is only used where a proper lift would not fit. -/
theorem high_off_off [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (L : LowerGrades d n a N s X Y) (lo : d + a ≤ s) (hi : s ≤ d + e) (ed : e < d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    (boundary : ∀ x q, x + q = n + s → x + a ≤ s → Y x q = 0)
    {x q : ℕ} (sum : x + q = n + s) (ox : ¬d ∣ x) (oq : ¬d ∣ q) : Y x q = 0 := by
  have := D.a_lt
  have := D.M4
  by_cases h : s < x + a
  swap
  · exact boundary x q sum (by omega)
  by_cases hq : s < q
  · exact high_regular D L lo hi base sum ox oq h hq
  by_cases hqfit : s < q + a
  · rw [D.Y_skew, high_regular D L lo hi base (x := q) (q := x)
      (by omega) oq ox hqfit (by omega), neg_zero]
  · rw [D.Y_skew, boundary q x (by omega) (by omega), neg_zero]

/-- At the first higher grade, true low rows, the physical post rows and the
previously settled grades imply the complete off-off vanishing. -/
theorem first_high_off_off [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    {x q : ℕ} (sum : x + q = n + (d + a)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  have := D.a_lt
  have := D.a_le
  have := D.M4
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
  by_cases qs : d + a < q
  · exact high_regular D (first_high_lower D) (by omega) (by omega) (first_high_base D post)
      sum ox oq (by omega) qs
  · rw [D.Y_skew, high_regular D (first_high_lower D) (by omega) (by omega)
      (first_high_base D post) (x := q) (q := x) (by omega) oq ox (by omega) (by omega), neg_zero]

/-- The first new instance of `eq:tied-regular`, from the real post rows and
the normalization, with no assumed regular vanishing or anchor cancellation. -/
theorem first_high_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (d + a))
    (room : j + d + (d + a) ≤ n + a) :
    X (n + a - j) (j + (d + a)) =
      X (n + a - (j + d)) (j + d + (d + a)) := by
  exact D.toTiedData.step_off (by have := D.a_pos; omega) (first_high_lower D)
    (fun _ _ sum ox oq => first_high_off_off D post sum ox oq) norm (first_high_anchor D)
    oj partner room

/-- The literal-zero test at `I=2d`, with its history paid by the settled
individual shifts and the just-proved first higher shift. -/
theorem first_high_short_inactive_of_steps [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (old : X (2 * d) (n - 2 * d) = 0) (F0 : F 0 ≠ 0) :
    Y (2 * d) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have ov : ¬d ∣ n + a := fun h => by
    have da := (Nat.dvd_add_right D.d_n).1 h
    have := Nat.le_of_dvd D.a_pos da
    omega
  have da : ¬d ∣ a := fun h => by
    have := Nat.le_of_dvd D.a_pos h
    omega
  have history : ∀ g, g < d + a →
      lift Y n g (2 * d) *
        (X (n + a) (n + a + (d + a) - g - (n + a)) +
         X (n + a - d) (n + a + (d + a) - g - (n + a - d))) = 0 := by
    intro g gs
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · obtain ⟨m, hm⟩ : d ∣ n - 2 * d := Nat.dvd_sub D.d_n (dvd_mul_left d 2)
      rw [Nat.mul_comm d m] at hm
      have part : ¬d ∣ 0 + (d + a) := by simpa [Nat.dvd_add_right dvd_rfl] using da
      have it := iterate_step (h := d + a) (fun j => first_high_step D post norm (j := j)) m 0
        (by simpa using ov) part (by omega)
      have c1 : X (n + a) (n + a + (d + a) - 0 - (n + a)) =
          X (n + a) (d + a) := by congr 1; omega
      have c2 : X (n + a - d) (n + a + (d + a) - 0 - (n + a - d)) =
          -X (n + a - (0 + m * d)) (0 + m * d + (d + a)) := by
        rw [D.X_skew]
        congr 2 <;> omega
      rw [c1, c2]
      simp only [zero_add, Nat.sub_zero] at it ⊢
      rw [it, add_neg_cancel, mul_zero]
    rcases lt_trichotomy g d with gd | ge | gd
    · have v : lift Y n g (2 * d) = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + g - (2 * d : ℕ)).toNat = n + g - 2 * d by omega]
        by_contra nz
        obtain ⟨_, c | c⟩ := (D.toTiedData.settled g0 gd).support _ _ (by omega) nz <;> omega
      rw [v, zero_mul]
    · subst g
      obtain ⟨m, hm⟩ : d ∣ n - d := Nat.dvd_sub D.d_n dvd_rfl
      rw [Nat.mul_comm] at hm
      have it := iterate_step (h := a) (D.toTiedData.settled D.a_pos D.a_lt).regular m 0
        (by simpa using ov) (by simpa using da) (by omega)
      have c1 : X (n + a) (n + a + (d + a) - d - (n + a)) = X (n + a) a := by
        congr 1; omega
      have c2 : X (n + a - d) (n + a + (d + a) - d - (n + a - d)) =
          -X (n + a - (0 + m * d)) (0 + m * d + a) := by
        rw [D.X_skew]
        congr 2 <;> omega
      rw [c1, c2]
      simp only [zero_add, Nat.sub_zero] at it ⊢
      rw [it, add_neg_cancel, mul_zero]
    · have v : lift Y n g (2 * d) = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + g - (2 * d : ℕ)).toNat = n + g - 2 * d by omega]
        by_contra nz
        rcases (D.upper gd gs).1 _ _ (by omega) nz with c | c <;> omega
      rw [v, zero_mul]
  exact first_high_short_inactive D old F0 history

/-- All regular histories for the proper short probes at `I=2d`. -/
theorem first_high_short_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0) :
    ∀ j, 0 < j → j < d → (j : ZMod d) ≠ a → (j : ZMod d) ≠ -(a : ZMod d) →
      ∀ g, g < d + a →
      lift Y n g (2 * d) *
        (X (n + a - j) (n + a + (d + a) - g - (n + a - j)) +
         X (n + a - (d - j)) (n + a + (d + a) - g - (n + a - (d - j)))) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  intro j j0 jd ja jna g gs
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have oj : ¬d ∣ n + a - j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add]
    exact fun h => ja (by linear_combination -h)
  have part : ¬d ∣ j + a := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    exact fun h => jna (by linear_combination h)
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · obtain ⟨m, hm⟩ : d ∣ n - 2 * d := Nat.dvd_sub D.d_n (dvd_mul_left d 2)
    rw [Nat.mul_comm d m] at hm
    have op : ¬d ∣ j + (d + a) := by
      intro h
      apply part
      rw [show j + (d + a) = (j + a) + d by omega] at h
      exact (Nat.dvd_add_left dvd_rfl).1 h
    have it := iterate_step (h := d + a) (fun i => first_high_step D post norm (j := i))
      m j oj op (by omega)
    have c1 : X (n + a - j) (n + a + (d + a) - 0 - (n + a - j)) =
        X (n + a - j) (j + (d + a)) := by congr 1; omega
    have c2 : X (n + a - (d - j)) (n + a + (d + a) - 0 - (n + a - (d - j))) =
        -X (n + a - (j + m * d)) (j + m * d + (d + a)) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [c1, c2, it, add_neg_cancel, mul_zero]
  rcases lt_trichotomy g d with gd | ge | gd
  · have v : lift Y n g (2 * d) = 0 := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - (2 * d : ℕ)).toNat = n + g - 2 * d by omega]
      by_contra nz
      obtain ⟨_, c | c⟩ := (D.toTiedData.settled g0 gd).support _ _ (by omega) nz <;> omega
    rw [v, zero_mul]
  · subst g
    obtain ⟨m, hm⟩ : d ∣ n - d := Nat.dvd_sub D.d_n dvd_rfl
    rw [Nat.mul_comm d m] at hm
    have it := iterate_step (h := a) (D.toTiedData.settled D.a_pos D.a_lt).regular
      m j oj part (by omega)
    have c1 : X (n + a - j) (n + a + (d + a) - d - (n + a - j)) =
        X (n + a - j) (j + a) := by congr 1; omega
    have c2 : X (n + a - (d - j)) (n + a + (d + a) - d - (n + a - (d - j))) =
        -X (n + a - (j + m * d)) (j + m * d + a) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [c1, c2, it, add_neg_cancel, mul_zero]
  · have v : lift Y n g (2 * d) = 0 := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - (2 * d : ℕ)).toNat = n + g - 2 * d by omega]
      by_contra nz
      rcases (D.upper gd gs).1 _ _ (by omega) nz with c | c <;> omega
    rw [v, zero_mul]

/-- The entire first short inactive site, with no blank-phase assumption. -/
theorem first_high_short_inactive_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (old : X (2 * d) (n - 2 * d) = 0) :
    Y (2 * d) (n + a - d) = 0 := by
  by_cases blank : F 0 = 0
  · exact first_high_short_blank D post old blank (first_high_short_history D post norm)
  · exact first_high_short_inactive_of_steps D post norm old blank

/-- `eq:tied-regular` at a higher grade, once the small-site base, boundary,
normalization and anchor cancellation have been supplied. -/
theorem high_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (L : LowerGrades d n a N s X Y) (lo : d + a ≤ s) (hi : s ≤ d + e) (ed : e < d)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    (boundary : ∀ x q, x + q = n + s → x + a ≤ s → Y x q = 0)
    (norm : Y (n - d) (d + s) = 0)
    (anchor : ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + s →
      lift Y n g (n - d) * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + s)
    (room : j + d + s ≤ n + a) :
    X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := by
  exact D.toTiedData.step_off (by have := D.a_pos; omega) L
    (fun _ _ sum ox oq => high_off_off D L lo hi ed base boundary sum ox oq)
    norm anchor oj partner room

/-- Inactive grid sites strictly beyond the first obstruction. The `wide`
condition is essential to this producer: at `s = d + a` it already fails at
`I = 2d`. At that grade the moving-class argument also requires the explicit
blank `F 0 = 0`. -/
theorem high_inactive_wide [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (L : LowerGrades d n a N s X Y) (_lo : d + a ≤ s) (_hi : s ≤ d + e)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    (off_s : (s : ZMod d) ≠ 0) (blank : (s : ZMod d) ≠ a ∨ F 0 = 0)
    {I : ℕ} (dI : d ∣ I) (In : I ≤ n) (wide : d + s < I + a)
    (old : X I (n - I) = 0)
    (below : ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      I + v + w = n + (n + a) + s →
      lift Y n g I * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0)
    (slide : ∀ j : ℕ, 0 < j → j ≤ d → (j : ZMod d) ≠ a → (j : ZMod d) ≠ -(s : ZMod d) →
      X (n + a - j) (j + s) = X (I + a - j) (n + s + j - I)) :
    Y I (n + s - I) = 0 := by
  have reg : ∀ i : ℕ, 0 < i → i + s < n + 2 * a → i ≤ n + a → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0 :=
    fun i i0 room iA r1 r2 => L.regular_vanish (by have := D.a_pos; omega)
      D.cycle D.values base i0 room iA r1 r2
  have v := L.grid_vanish (by have := D.a_pos; omega) D.X_below D.cycle D.values
    off_s blank reg dI In wide old below slide
  unfold lift zEntry at v
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - I).toNat = n + s - I by omega] at v
  rw [D.Y_skew, v, neg_zero]

/-- Literal-zero and reflected proper lift at any interior inactive grid
site. The grid-leg history is displayed separately. -/
theorem first_high_inactive_literal [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    {I : ℕ} (dI : d ∣ I) (Id : d < I) (In : I < n)
    (old : X I (n - I) = 0) (F0 : F 0 ≠ 0)
    (history : ∀ g, g < d + a →
      lift Y n g I *
        (X (n + a) (n + a + (d + a) - g - (n + a)) +
         X (n + a - (I - d)) (n + a + (d + a) - g - (n + a - (I - d)))) = 0) :
    Y I (n + (d + a) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have L := first_high_lower D
  set k := I - d with hk
  set v := n + a with hv
  set w := n + a - k with hw
  have dn0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have ki : d ∣ k := Nat.dvd_sub dI dvd_rfl
  have k0 : (k : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ki
  have da : ¬d ∣ a := fun h => by
    have := Nat.le_of_dvd D.a_pos h
    omega
  have ov : ¬d ∣ v := fun h => da ((Nat.dvd_add_right D.d_n).1 h)
  have ow : ¬d ∣ w := by
    rw [← ZMod.natCast_eq_zero_iff, hw, Nat.cast_sub (by omega), Nat.cast_add, dn0, zero_add, k0,
      sub_zero, ZMod.natCast_eq_zero_iff]
    exact da
  have sum : I + v + w = n + (n + a) + (d + a) := by omega
  have eq := D.toSiteArrays.sites (s := d + a) (u := I) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldv : SiteArrays.oldLeg X Y n a v w I = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w I v = 0 := D.toSiteArrays.old_off ow _
  have oldu : SiteArrays.oldLeg X Y n a I v w = 0 := by
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X I p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old I p (by omega) z).2
    have np : n ≤ I + p := by
      by_contra b
      exact z (D.X_below _ _ (by omega))
    have div : d ∣ p - (n - I) := Nat.dvd_sub dp (Nat.dvd_sub D.d_n dI)
    have diff := Nat.eq_zero_of_dvd_of_lt div (by omega : p - (n - I) < d)
    exact z (by rw [show p = n - I by omega]; exact old)
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [history g gs, L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
  have fa : X I (n + a - I) = F a := by
    have vv := D.values (n + a - I) (by omega) (by omega)
    have ci : (I : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dI
    rw [show n + a - (n + a - I) = I by omega, Nat.cast_sub (by omega),
      Nat.cast_add, dn0, zero_add, ci, sub_zero] at vv
    exact vv
  have fz : X w (n + a - w) = F 0 := by
    rw [hw, show n + a - (n + a - k) = k by omega, D.values k (by omega) (by omega), k0]
  have ax : X v (n + a - v) = 0 := by rw [hv, Nat.sub_self, D.toSiteArrays.X_axis]
  have l1 : lift Y n (d + a) I = Y (n + (d + a) - I) I := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a : ℕ) - I).toNat = n + (d + a) - I by omega]
  have l3 : lift Y n (d + a) w = Y I (n + (d + a) - I) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a : ℕ) - w).toNat = I by omega,
      show w = n + (d + a) - I by omega]
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  rw [show n + a + (d + a) - (d + a) - I = n + a - I by omega,
    show n + a + (d + a) - (d + a) - v = n + a - v by omega,
    show n + a + (d + a) - (d + a) - w = n + a - w by omega,
    fa, ax, fz, odd, l1, l3, D.Y_skew (n + (d + a) - I) I] at eq
  have target : Y I (n + (d + a) - I) * (2 * F 0) = 0 := by linear_combination -eq
  exact (mul_eq_zero.1 target).resolve_right (mul_ne_zero (NeZero.ne (2 : K)) F0)

/-- The literal-zero probe's grid-leg history, obtained from the individual
regular steps at the current grade and at grade `a`. -/
theorem first_high_literal_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    {I : ℕ} (dI : d ∣ I) (I3 : 3 * d ≤ I) (In : I < n) :
    ∀ g, g < d + a →
      lift Y n g I *
        (X (n + a) (n + a + (d + a) - g - (n + a)) +
         X (n + a - (I - d)) (n + a + (d + a) - g - (n + a - (I - d)))) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have ov : ¬d ∣ n + a := fun h => by
    have da := (Nat.dvd_add_right D.d_n).1 h
    have := Nat.le_of_dvd D.a_pos da
    omega
  have da : ¬d ∣ a := fun h => by
    have := Nat.le_of_dvd D.a_pos h
    omega
  intro g gs
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub D.d_n dI
    rw [Nat.mul_comm d m] at hm
    have part : ¬d ∣ 0 + (d + a) := by simpa [Nat.dvd_add_right dvd_rfl] using da
    have it := iterate_step (h := d + a) (fun j => first_high_step D post norm (j := j)) m 0
      (by simpa using ov) part (by omega)
    have c1 : X (n + a) (n + a + (d + a) - 0 - (n + a)) = X (n + a) (d + a) := by
      congr 1; omega
    have c2 : X (n + a - (I - d)) (n + a + (d + a) - 0 - (n + a - (I - d))) =
        -X (n + a - (0 + m * d)) (0 + m * d + (d + a)) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [c1, c2]
    simp only [zero_add, Nat.sub_zero] at it ⊢
    rw [it, add_neg_cancel, mul_zero]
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
    obtain ⟨m, hm⟩ : d ∣ n - I + d := dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl
    rw [Nat.mul_comm d m] at hm
    have it := iterate_step (h := a) (D.toTiedData.settled D.a_pos D.a_lt).regular m 0
      (by simpa using ov) (by simpa using da) (by omega)
    have c1 : X (n + a) (n + a + (d + a) - d - (n + a)) = X (n + a) a := by
      congr 1; omega
    have c2 : X (n + a - (I - d)) (n + a + (d + a) - d - (n + a - (I - d))) =
        -X (n + a - (0 + m * d)) (0 + m * d + a) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [c1, c2]
    simp only [zero_add, Nat.sub_zero] at it ⊢
    rw [it, add_neg_cancel, mul_zero]
  · refine mul_eq_zero_of_left ?_ _
    rw [val]
    by_contra nz
    exact cap (by omega) ((D.upper gd gs).1 _ _ (by omega) nz)

/-- The nonblank branch at every sufficiently wide inactive grid site. -/
theorem first_high_inactive_wide_nonblank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (F0 : F 0 ≠ 0) {I : ℕ} (dI : d ∣ I) (I3 : 3 * d ≤ I) (In : I < n)
    (old : X I (n - I) = 0) : Y I (n + (d + a) - I) = 0 :=
  first_high_inactive_literal D dI (by have := D.a_pos; have := D.a_lt; omega) In old F0
    (first_high_literal_history D post norm dI I3 In)

/-- At the first higher grade, inactive sites from `3d` onward in the
zero-phase blank case. The grid-leg history and the current slides are built
from the already settled individual shifts. -/
theorem first_high_inactive_wide_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (blank : F 0 = 0) {I : ℕ} (dI : d ∣ I) (I3 : 3 * d ≤ I) (In : I < n)
    (old : X I (n - I) = 0) : Y I (n + (d + a) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.a_le
  have := D.M4
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have off : ((d + a : ℕ) : ZMod d) ≠ 0 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Ne, ZMod.natCast_eq_zero_iff]
    intro c
    have := Nat.le_of_dvd D.a_pos c
    omega
  have reg := fun j => first_high_step D post norm (j := j)
  apply high_inactive_wide D (first_high_lower D) (by omega) (by omega)
    (first_high_base D post) off (Or.inr blank) dI (by omega) (by omega) old
  · intro g g0 gs v w ov ow vA wA sum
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
      have opart : ¬d ∣ j + a := fun c => by
        refine ow ?_
        rw [show w = (j + a) + (n - I + d) by omega]
        exact dvd_add c (dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl)
      have it := iterate_step (h := a) (D.toTiedData.settled D.a_pos D.a_lt).regular
        m j oj opart (by omega)
      have e1 : X v (n + a + (d + a) - d - v) = X (n + a - j) (j + a) := by
        rw [show n + a - j = v by omega, show n + a + (d + a) - d - v = j + a by omega]
      have e2 : X w (n + a + (d + a) - d - w) =
          -X (n + a - (j + m * d)) (j + m * d + a) := by
        rw [D.X_skew, show n + a + (d + a) - d - w = n + a - (j + m * d) by omega,
          show w = j + m * d + a by omega]
      rw [e1, e2, it, add_neg_cancel]
    · refine mul_eq_zero_of_left ?_ _
      rw [val]
      by_contra nz
      exact cap (by omega) ((D.upper gd gs).1 _ _ (by omega) nz)
  · intro j j0 jd r1 r2
    have jA : j ≤ n + a := by omega
    have oj : ¬d ∣ n + a - j := fun c => by
      have := (ZMod.natCast_eq_zero_iff _ _).2 c
      rw [Nat.cast_sub jA, Nat.cast_add, n0, zero_add, sub_eq_zero] at this
      exact r1 this.symm
    have opart : ¬d ∣ j + (d + a) := fun c => by
      have := (ZMod.natCast_eq_zero_iff _ _).2 c
      rw [Nat.cast_add] at this
      exact r2 (by linear_combination this)
    obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub D.d_n dI
    rw [Nat.mul_comm d m] at hm
    have it := iterate_step (h := d + a) reg m j oj opart (by omega)
    rwa [show n + a - (j + m * d) = I + a - j by omega,
      show j + m * d + (d + a) = n + (d + a) + j - I by omega] at it

/-- The first higher grade is supported only at the two caps. All current
regular, active and inactive grid sites are paid from the same actual arrays. -/
theorem first_high_support [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have d0 : 0 < d := by omega
  have gridzero : ∀ I, d ∣ I → I ≠ d → I ≤ n + (d + a) →
      Y I (n + (d + a) - I) = 0 := by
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
      rw [show n + (d + a) - n = d + a by omega, D.Y_skew,
        post (d + a) n (by omega) (by omega), neg_zero]
    by_cases active : X I (n - I) = 0
    swap
    · exact first_high_old_active_all D post dI Il active
    have I2 : 2 * d ≤ I := by
      obtain ⟨m, hm⟩ := dI
      have m2 : 2 ≤ m := by
        by_contra h
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · simp at hm
          omega
        · simp at hm
          omega
      have v := Nat.mul_le_mul_left d m2
      rw [← hm] at v
      omega
    by_cases i2 : I = 2 * d
    · subst I
      rw [show n + (d + a) - 2 * d = n + a - d by omega]
      exact first_high_short_inactive_all D post norm active
    have I3 : 3 * d ≤ I := by
      obtain ⟨m, hm⟩ := dI
      have m3 : 3 ≤ m := by
        by_contra h
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp at hm
          omega
        · simp at hm
          omega
        · have : I = 2 * d := by simpa [Nat.mul_comm] using hm
          exact i2 this
      have v := Nat.mul_le_mul_left d m3
      rw [← hm] at v
      omega
    by_cases blank : F 0 = 0
    · exact first_high_inactive_wide_blank D post norm blank dI I3 Il active
    · exact first_high_inactive_wide_nonblank D post norm blank dI I3 Il active
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · apply ne
    have := gridzero x dx none.1 (by omega)
    rwa [show n + (d + a) - x = q by omega] at this
  by_cases dq : d ∣ q
  · apply ne
    have h := gridzero q dq none.2 (by omega)
    rw [show n + (d + a) - q = x by omega] at h
    rw [D.Y_skew, h, neg_zero]
  exact ne (first_high_off_off D post sum dx dq)

/-- The lower-grade package at the *next* grade. The newly settled cap at
`d+a` is supplied by `first_high_support`. The sole additional transfer
needed to extend `LowerGrades.step` is the individual step of `X` at the
distinguished grade `d`; it is not inferred from cap support. -/
theorem next_high_lower [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (step_d : ∀ u, d + d ≤ u → u ≤ n + a → ¬d ∣ n + a + d + d - u →
      X (u - d) (n + a + d - (u - d)) = X u (n + a + d - u)) :
    LowerGrades d n a N (d + a + 1) X Y := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have L := first_high_lower D
  refine ⟨D.toSiteArrays, D.lead, ?_, ?_⟩
  · intro g v g0 gs off ne
    by_cases h : g < d + a
    · exact L.caps g v g0 h off ne
    have eq : g = d + a := by omega
    subst g
    unfold lift zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast] at ne
    have sum : ((n : ℤ) + (d + a : ℕ) - v).toNat + v = n + (d + a) := by omega
    rcases first_high_support D post norm sum ne with h | h
    · exact ⟨by omega, by omega⟩
    · exact absurd (h ▸ dvd_rfl) off
  · intro h h0 hs u du uA ow
    by_cases hh : h < d
    · exact L.step h h0 (by omega) u du uA ow
    have eq : h = d := by omega
    subst h
    exact step_d u du uA ow

/-- The actual lower-grade package at `d+a+1`, with no grade-`d` transfer
premise. A hypothetical active multiplier requiring such a transfer belongs
to a grade through `e` and is zero. -/
theorem next_high_active_lower [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) :
    ActiveLowerGrades d n a N (d + a + 1) X Y := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have L := first_high_lower D
  refine ⟨D.toSiteArrays, D.lead, ?_, ?_⟩
  · intro g v g0 gs off ne
    by_cases h : g < d + a
    · exact L.caps g v g0 h off ne
    have eq : g = d + a := by omega
    subst g
    unfold lift zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast] at ne
    have sum : ((n : ℤ) + (d + a : ℕ) - v).toNat + v = n + (d + a) := by omega
    rcases first_high_support D post norm sum ne with h | h
    · exact ⟨by omega, by omega⟩
    · exact absurd (h ▸ dvd_rfl) off
  · intro g v g0 gs ov ne u du uA ow
    by_cases small : d + a + 1 - g < d
    · exact L.step (d + a + 1 - g) (by omega) (by omega) u du uA ow
    · have zero := later_high_low_history D (b := a + 1) (g := g) (v := v)
        (by omega) g0 (by omega) (by omega)
      exact absurd zero ne

/-- The active-only lower-grade package for any later `d+b≤d+e`, from
support of prior higher grades. All shifts of grade at least `d` are
automatically omitted because their comparison multipliers vanish. -/
theorem later_high_active_lower [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    {b : ℕ} (_ab : a < b) (be : b ≤ e)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ActiveLowerGrades d n a N (d + b) X Y := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have L := first_high_lower D
  refine ⟨D.toSiteArrays, D.lead, ?_, ?_⟩
  · intro g v g0 gs off ne
    by_cases h : g < d + a
    · exact L.caps g v g0 h off ne
    unfold lift zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast] at ne
    have sum : ((n : ℤ) + g - v).toNat + v = n + g := by omega
    rcases prior g (by omega) gs _ _ sum ne with h | h
    · exact ⟨by omega, by omega⟩
    · exact absurd (h ▸ dvd_rfl) off
  · intro g v g0 gs ov ne u du uA ow
    by_cases small : d + b - g < d
    · exact L.step (d + b - g) (by omega) (by omega) u du uA ow
    · have zero := later_high_low_history D (b := b) (g := g) (v := v)
        be g0 (by omega) (by omega)
      exact absurd zero ne

/-- The isolated next-grade endpoint in literal array coordinates. -/
theorem next_high_endpoint_iff (D : UpperData d n a e N M P X Y F B) :
    lift Y n (d + a + 1) (n + a - d) = Y (2 * d + 1) (n + a - d) := by
  have := D.a_lt
  have := D.M4
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + a + 1 : ℕ) - (n + a - d : ℕ)).toNat = 2 * d + 1 by omega]

/-- The next-grade endpoint from a fitted two-private split. Both small legs
are proper; their current terms vanish by the post rows, or at the singular
neighbor cancel by skewness. No next-grade support is assumed. -/
theorem next_high_endpoint_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d)
    {j : ℕ} (j0 : 0 < j) (jd : j < d)
    (ja : (j : ZMod d) ≠ a) (jna : (j : ZMod d) ≠ -(a : ZMod d))
    (active : F j + F (-(j : ZMod d)) ≠ 0) :
    Y (2 * d + 1) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have d2 : 2 ≤ d := by omega
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have L := next_high_active_lower D post norm ae
  set k := d - j with hk
  set r := n + a - 2 * d - 1 with hr
  set u := n + a - j with hu
  set v := n + a - k with hv
  set w := n + a - r with hw
  have ck : (k : ZMod d) = -(j : ZMod d) := by
    rw [hk, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have cr : (r : ZMod d) = a - 1 := by
    rw [hr, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
      n0, ZMod.natCast_self, mul_zero]
    push_cast
    ring
  have ou : ¬d ∣ u := (L.off_iff (by omega)).2 ja
  have ov : ¬d ∣ v := (L.off_iff (by omega)).2 (by
    rw [ck]
    intro h
    exact jna (by linear_combination -h))
  have ow : ¬d ∣ w := (L.off_iff (by omega)).2 (by
    rw [cr]
    intro h
    have z : ((1 : ℕ) : ZMod d) = 0 := by linear_combination -h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < 1) div
    omega)
  have sum : u + v + w = n + (n + a) + (d + a + 1) := by omega
  have eq := L.private_sites (u := u) (v := v) (w := w) ou ov ow
    (by omega) (by omega) (by omega) sum
  have Fu : X u (n + a - u) = F j := by
    rw [hu, show n + a - (n + a - j) = j by omega, D.values j j0 (by omega)]
  have Fv : X v (n + a - v) = F (-(j : ZMod d)) := by
    rw [hv, show n + a - (n + a - k) = k by omega, D.values k (by omega) (by omega), ck]
  have Fw : X w (n + a - w) = F ((a : ZMod d) - 1) := by
    rw [hw, show n + a - (n + a - r) = r by omega, D.values r (by omega) (by omega), cr]
  rw [Fu, Fv, Fw] at eq
  have odd := D.cycle.odd (1 : ZMod d)
  have zu : lift Y n (d + a + 1) u * (F (-(j : ZMod d)) + F ((a : ZMod d) - 1)) = 0 := by
    by_cases endpt : j = d - 1
    · have jcast : (j : ZMod d) = -1 := by
        rw [endpt, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        simp
      rw [jcast, neg_neg, odd, add_neg_cancel, mul_zero]
    · have jlt : j < d - 1 := by omega
      have z : lift Y n (d + a + 1) u = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + a + 1 : ℕ) - u).toNat = d + j + 1 by omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  have zv : lift Y n (d + a + 1) v * (F j + F ((a : ZMod d) - 1)) = 0 := by
    by_cases endpt : k = d - 1
    · have j1 : j = 1 := by omega
      rw [j1, Nat.cast_one, odd, add_neg_cancel, mul_zero]
    · have klt : k < d - 1 := by omega
      have z : lift Y n (d + a + 1) v = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + a + 1 : ℕ) - v).toNat = d + k + 1 by omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  rw [zu, zv, zero_add, zero_add] at eq
  have zw := (mul_eq_zero.1 eq).resolve_right active
  have wl : lift Y n (d + a + 1) w = Y (n + a - d) (2 * d + 1) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a + 1 : ℕ) - w).toNat = n + a - d by omega,
      show w = 2 * d + 1 by omega]
  rw [wl, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

/-- The next endpoint from the actual grid leg at site `a`. The other small
leg is assumed private and its leading multiplier is explicitly nonzero.
The grade-`d` grid-leg response is paid by the individual grade-`a+1` step,
including any singular grid input allowed by the earlier package. -/
theorem next_high_endpoint_grid_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d)
    (second_private : ¬d ∣ n + a - (d - a))
    (active : F a + F (-(a : ZMod d)) ≠ 0) :
    Y (2 * d + 1) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have d2 : 2 ≤ d := by omega
  set u := n with hu
  set v := n + a - (d - a) with hv
  set w := 2 * d + 1 with hw
  have ov : ¬d ∣ v := second_private
  have ow : ¬d ∣ w := by
    intro h
    have dd : d ∣ 2 * d := dvd_mul_left d 2
    have div : d ∣ 1 := by
      have := Nat.dvd_sub h dd
      rwa [show w - 2 * d = 1 by omega] at this
    have := Nat.le_of_dvd (by omega : 0 < 1) div
    omega
  have sum : u + v + w = n + (n + a) + (d + a + 1) := by omega
  have eq := D.toSiteArrays.sites (s := d + a + 1) (u := u) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldu : SiteArrays.oldLeg X Y n a u v w = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X u p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old u p (by omega) z).2
    have p0 := Nat.eq_zero_of_dvd_of_lt dp (by omega)
    exact z (by rw [p0]; exact D.toSiteArrays.X_axis u)
  have oldv : SiteArrays.oldLeg X Y n a v w u = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w u v = 0 := D.toSiteArrays.old_off ow _
  have L := next_high_active_lower D post norm ae
  have grid_history : ∀ g, g < d + a + 1 →
      lift Y n g u * (X v (n + a + (d + a + 1) - g - v) +
        X w (n + a + (d + a + 1) - g - w)) = 0 := by
    intro g gs
    have val : lift Y n g u = Y g n := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - u).toNat = g by omega, hu]
    rcases lt_trichotomy g d with gd | ge | gd
    · rw [val, D.below g n gd, zero_mul]
    · subst g
      refine mul_eq_zero_of_right _ ?_
      have step := (first_high_lower D).step (a + 1) (by omega) (by omega) v
        (by omega) (by omega) (by
          rw [show n + a + d + (a + 1) - v = w by omega]
          exact ow)
      rw [show n + a + (d + a + 1) - d - v = n + a + (a + 1) - v by omega,
        D.X_skew w,
        show n + a + (d + a + 1) - d - w = v - d by omega,
        show w = n + a + (a + 1) - (v - d) by omega,
        step, add_neg_cancel]
    · have z : Y g n = 0 := by
        by_contra nz
        by_cases before : g < d + a
        · rcases (D.upper gd before).1 g n (by omega) nz with h | h <;> omega
        · have eqg : g = d + a := by omega
          subst g
          rcases first_high_support D post norm (x := d + a) (q := n) (by omega) nz with h | h <;> omega
      rw [val, z, zero_mul]
  rw [oldu, oldv, oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [grid_history g gs, L.leg_off gs ov ow (by omega) (by omega) sum,
      L.leg_off gs ow ov (by omega) (by omega) (by omega), add_zero, add_zero]
  have fu : X u (n + a - u) = F a := by
    have vv := D.values a (by omega) (by omega)
    rw [show n + a - a = u by omega] at vv
    rwa [show n + a - u = a by omega]
  have fv : X v (n + a - v) = F (-(a : ZMod d)) := by
    have vv := D.values (d - a) (by omega) (by omega)
    have ca : ((d - a : ℕ) : ZMod d) = -(a : ZMod d) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [show n + a - (d - a) = v by omega, ca] at vv
    rwa [show n + a - v = d - a by omega]
  have lu : lift Y n (d + a + 1) u = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a + 1 : ℕ) - u).toNat = d + a + 1 by omega, hu]
    exact post _ _ (by omega) (by omega)
  have lv : lift Y n (d + a + 1) v * (F a + X w (n + a - w)) = 0 := by
    by_cases a1 : a = 1
    · have zw : X w (n + a - w) = F 0 := by
        have vv := D.values (n + a - w) (by omega) (by omega)
        have cw : ((n + a - w : ℕ) : ZMod d) = a - 1 := by
          have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
          rw [hw, Nat.cast_sub (by omega), Nat.cast_add, n0, zero_add,
            Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
          push_cast
          ring
        rw [show n + a - (n + a - w) = w by omega, cw] at vv
        simpa [a1] using vv
      have odd := D.cycle.odd 0
      rw [sub_zero] at odd
      rw [zw, odd, neg_add_cancel, mul_zero]
    · have z : lift Y n (d + a + 1) v = 0 := by
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + (d + a + 1 : ℕ) - v).toNat = 2 * d + 1 - a by omega]
        exact post _ _ (by omega) (by omega)
      rw [z, zero_mul]
  rw [show n + a + (d + a + 1) - (d + a + 1) - u = n + a - u by omega,
    show n + a + (d + a + 1) - (d + a + 1) - v = n + a - v by omega,
    show n + a + (d + a + 1) - (d + a + 1) - w = n + a - w by omega,
    fu, fv, lu, zero_mul, zero_add, lv, zero_add] at eq
  have zw := (mul_eq_zero.1 eq).resolve_right active
  unfold lift zEntry at zw
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + a + 1 : ℕ) - w).toNat = n + a - d by omega, hw, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

/-- Collision `2a=d`: both small legs are the same actual grid station `n`.
The lower response at grade `d` uses the singular grid transfer already
proved below the new grade; no blank at `-a` is assumed. -/
theorem next_high_endpoint_grid_collision [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a = d)
    (F0 : F 0 ≠ 0) : Y (2 * d + 1) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set w := 2 * d + 1 with hw
  have ow : ¬d ∣ w := by
    intro h
    have div : d ∣ 1 := by
      have := Nat.dvd_sub h (dvd_mul_left d 2)
      rwa [show w - 2 * d = 1 by omega] at this
    have := Nat.le_of_dvd (by omega : 0 < 1) div
    omega
  have sum : n + n + w = n + (n + a) + (d + a + 1) := by omega
  have eq := D.toSiteArrays.sites (s := d + a + 1) (u := n) (v := n) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldn : SiteArrays.oldLeg X Y n a n n w = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X n p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old n p (by omega) z).2
    have p0 := Nat.eq_zero_of_dvd_of_lt dp (by omega)
    exact z (by rw [p0]; exact D.toSiteArrays.X_axis n)
  have oldn' : SiteArrays.oldLeg X Y n a n w n = 0 := by
    unfold SiteArrays.oldLeg at oldn ⊢
    simpa [add_comm] using oldn
  have oldw : SiteArrays.oldLeg X Y n a w n n = 0 := D.toSiteArrays.old_off ow _
  have lower_w : ∀ g, g < d + a + 1 → lift Y n g w = 0 := by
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
        have h := Nat.dvd_sub D.d_n dv
        rwa [show n - (n + 0 - w) = w by omega] at h
      exact ow dw
    rcases lt_trichotomy g d with gd | ge | gd
    · obtain ⟨_, c | c⟩ := (D.toTiedData.settled g0 gd).support _ _ (by omega) nz <;> omega
    · subst g
      exact ow (D.grid_at_d (by omega) nz).2
    · by_cases before : g < d + a
      · rcases (D.upper gd before).1 _ _ (by omega) nz with c | c <;> omega
      · have ge : g = d + a := by omega
        subst g
        rcases first_high_support D post norm (by omega) nz with c | c <;> omega
  have lower_n : ∀ g, g < d + a + 1 →
      lift Y n g n * (X n (n + a + (d + a + 1) - g - n) +
        X w (n + a + (d + a + 1) - g - w)) = 0 := by
    intro g gs
    have val : lift Y n g n = Y g n := by
      unfold lift zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) + g - n).toNat = g by omega]
    rcases lt_trichotomy g d with gd | ge | gd
    · rw [val, D.below g n gd, zero_mul]
    · subst g
      refine mul_eq_zero_of_right _ ?_
      have step := (first_high_lower D).step (a + 1) (by omega) (by omega) n
        (by omega) (by omega) (by
          rw [show n + a + d + (a + 1) - n = w by omega]
          exact ow)
      rw [show n + a + (d + a + 1) - d - n = n + a + (a + 1) - n by omega,
        D.X_skew w,
        show n + a + (d + a + 1) - d - w = n - d by omega,
        show w = n + a + (a + 1) - (n - d) by omega,
        step, add_neg_cancel]
    · have z : Y g n = 0 := by
        by_contra nz
        by_cases before : g < d + a
        · rcases (D.upper gd before).1 g n (by omega) nz with c | c <;> omega
        · have eqg : g = d + a := by omega
          subst g
          rcases first_high_support D post norm (x := d + a) (q := n) (by omega) nz with c | c <;> omega
      rw [val, z, zero_mul]
  rw [oldn, oldn', oldw, add_zero, add_zero, add_zero, sum_range_succ,
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have gs := mem_range.1 hg
    rw [lower_n g gs, lower_w g gs, zero_mul, add_zero, zero_add]
  have fn : X n (n + a - n) = F a := by
    rw [show n + a - n = a by omega]
    have v := D.values a (by omega) (by omega)
    rwa [show n + a - a = n by omega] at v
  have top : lift Y n (d + a + 1) n = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (d + a + 1 : ℕ) - n).toNat = d + a + 1 by omega]
    exact post _ _ (by omega) (by omega)
  rw [show n + a + (d + a + 1) - (d + a + 1) - n = n + a - n by omega,
    top, zero_mul, zero_add, fn, zero_add] at eq
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have coeff_ne : F a + F a ≠ 0 := by
    rw [odd, ← two_mul]
    exact mul_ne_zero (NeZero.ne (2 : K)) (neg_ne_zero.2 F0)
  have zw := (mul_eq_zero.1 eq).resolve_right coeff_ne
  unfold lift zEntry at zw
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + a + 1 : ℕ) - w).toNat = n + a - d by omega, hw, D.Y_skew] at zw
  exact neg_eq_zero.mp zw

/-- If no proper two-private split moves a cycle and `a` does not collide
with `-a`, summing its actual increments shows that the phase `-a` is blank.
No word-level exclusion is used. -/
theorem no_private_forces_blank [NeZero d] [NeZero (2 : K)]
    {A : ZMod d} (cyc : OddCycle F A) (a0 : A ≠ 0) (distinct : A ≠ -A)
    (none : ∀ x : ZMod d, x ≠ 0 → x ≠ A → x ≠ -A → F x + F (-x) = 0) :
    F (-A) = 0 := by
  classical
  have rest : ∀ x : ZMod d, x ≠ 0 → x ≠ A → x ≠ -A → F (x + A) - F x = 0 := by
    intro x x0 xa xn
    have e := none x x0 xa xn
    have o := cyc.odd (x + A)
    rw [show A - (x + A) = -x by ring] at o
    linear_combination o - e
  have total : ∑ x : ZMod d, (F (x + A) - F x) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    refine sum_equiv (Equiv.addRight A) (fun _ => by simp) fun _ _ => rfl
  have sub : ({0, A, -A} : Finset (ZMod d)) ⊆ univ := by simp
  rw [← sum_subset sub (fun x _ out => ?_)] at total
  swap
  · simp only [mem_insert, mem_singleton, not_or] at out
    exact rest x out.1 out.2.1 out.2.2
  have neg0 : -A ≠ 0 := neg_ne_zero.2 a0
  simp [Ne.symm a0, Ne.symm neg0, distinct] at total
  have on := cyc.odd (-A)
  rw [sub_neg_eq_add] at on
  have twice : (2 : K) * F (-A) = 0 := by linear_combination on - total
  exact (mul_eq_zero.1 twice).resolve_left (NeZero.ne (2 : K))

/-- In the nonblank branch, if the actual blank interval reaches `-a`, the
grid-leg probe closes the endpoint; in particular this covers `a=1`. -/
theorem next_high_endpoint_grid_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (wide : 2 * a ≤ e)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    (F0 : F 0 ≠ 0) : Y (2 * d + 1) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have second : ¬d ∣ n + a - (d - a) := by
    intro div
    have e1 : n + a - (d - a) + d = n + 2 * a := by omega
    have dn : d ∣ n + 2 * a := by
      rw [← e1]
      exact dvd_add div dvd_rfl
    have da : d ∣ 2 * a := (Nat.dvd_add_right D.d_n).1 dn
    have := Nat.le_of_dvd (by omega : 0 < 2 * a) da
    omega
  have za : F (-(a : ZMod d)) = 0 := blank a D.a_pos (by omega)
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have active : F a + F (-(a : ZMod d)) ≠ 0 := by
    rw [za, add_zero, odd]
    exact neg_ne_zero.2 F0
  exact next_high_endpoint_grid_private D post norm ae ed second active

/-- If the zero phase is blank, a proper two-private split exists and the
next-grade endpoint follows without any next-grade assumption. -/
theorem next_high_endpoint_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (blank : F 0 = 0) :
    Y (2 * d + 1) (n + a - d) = 0 := by
  have a0 : (0 : ZMod d) ≠ a := by
    intro h
    have da : d ∣ a := (ZMod.natCast_eq_zero_iff _ _).1 h.symm
    have := Nat.le_of_dvd D.a_pos da
    have := D.a_lt
    omega
  obtain ⟨x, xa, xna, act⟩ := split_exists D.cycle a0
  have x0 : x ≠ 0 := by
    intro h
    apply act
    simp [h, blank]
  have xpos : 0 < x.val := by
    by_contra c
    exact x0 ((ZMod.val_eq_zero x).1 (by omega))
  apply next_high_endpoint_private D post norm ae ed xpos (ZMod.val_lt x)
  · simpa using xa
  · intro h
    apply xna
    have e : (x.val : ZMod d) = x := ZMod.natCast_zmod_val x
    rw [e] at h
    simpa using congrArg Neg.neg h
  · simpa using act

/-- The next-grade endpoint in full: a proper private split, a double grid
station, or the actual single-grid probe. In the last case the cycle
increment identity proves the needed leading multiplier rather than assuming
a blank at `-a`. -/
theorem next_high_endpoint_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) :
    Y (2 * d + 1) (n + a - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  by_cases zero : F 0 = 0
  · exact next_high_endpoint_blank D post norm ae ed zero
  by_cases collision : 2 * a = d
  · exact next_high_endpoint_grid_collision D post norm ae ed collision zero
  by_cases split : ∃ j : ℕ, 0 < j ∧ j < d ∧ (j : ZMod d) ≠ a ∧
      (j : ZMod d) ≠ -(a : ZMod d) ∧ F j + F (-(j : ZMod d)) ≠ 0
  · obtain ⟨j, j0, jd, ja, jna, active⟩ := split
    exact next_high_endpoint_private D post norm ae ed j0 jd ja jna active
  have a0 : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd D.a_pos h
    omega
  have double_not : ¬d ∣ 2 * a := by
    intro h
    have low : d ≤ 2 * a := Nat.le_of_dvd (by omega) h
    have rem : d ∣ 2 * a - d := Nat.dvd_sub h dvd_rfl
    have z := Nat.eq_zero_of_dvd_of_lt rem (by omega)
    exact collision (by omega)
  have distinct : (a : ZMod d) ≠ -(a : ZMod d) := by
    intro h
    apply double_not
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination h
  have none : ∀ x : ZMod d, x ≠ 0 → x ≠ a → x ≠ -(a : ZMod d) → F x + F (-x) = 0 := by
    intro x x0 xa xn
    by_contra active
    have xpos : 0 < x.val := by
      by_contra h
      exact x0 ((ZMod.val_eq_zero x).1 (by omega))
    apply split
    refine ⟨x.val, xpos, ZMod.val_lt x, ?_, ?_, ?_⟩
    · simpa using xa
    · simpa using xn
    · simpa using active
  have blank := no_private_forces_blank D.cycle a0 distinct none
  have odd := D.cycle.odd 0
  rw [sub_zero] at odd
  have active : F a + F (-(a : ZMod d)) ≠ 0 := by
    rw [blank, add_zero, odd]
    exact neg_ne_zero.2 zero
  have second : ¬d ∣ n + a - (d - a) := by
    intro div
    have e1 : n + a - (d - a) + d = n + 2 * a := by omega
    have dn : d ∣ n + 2 * a := by
      rw [← e1]
      exact dvd_add div dvd_rfl
    exact double_not ((Nat.dvd_add_right D.d_n).1 dn)
  exact next_high_endpoint_grid_private D post norm ae ed second active

/-- The collision endpoint in both zero-phase cases, without a blank at
`-a`. -/
theorem next_high_endpoint_collision [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a = d) :
    Y (2 * d + 1) (n + a - d) = 0 := by
  by_cases zero : F 0 = 0
  · exact next_high_endpoint_blank D post norm ae ed zero
  · exact next_high_endpoint_grid_collision D post norm ae ed collision zero

/-- Both zero-phase cases of the next endpoint when the paper's actual blank
interval reaches `-a`. -/
theorem next_high_endpoint_both [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (wide : 2 * a ≤ e)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0) :
    Y (2 * d + 1) (n + a - d) = 0 := by
  by_cases zero : F 0 = 0
  · exact next_high_endpoint_blank D post norm ae ed zero
  · exact next_high_endpoint_grid_blank D post norm ae ed wide blank zero

/-- At `d+a+1` all private-split base sites follow from the real post rows
except the single zero-residue endpoint `i=d`. The adjacent residue `i=d-1`
is singular, not an additional missing base site. -/
theorem next_high_base [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (ae : a < e) (ed : e < d)
    (endpoint : lift Y n (d + a + 1) (n + a - d) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((d + a + 1 : ℕ) : ZMod d) →
      lift Y n (d + a + 1) (n + a - i) = 0 := by
  intro i i0 id ia ir
  by_cases endpt : i = d
  · simpa [endpt] using endpoint
  have lt : i < d := by omega
  have fit : i + (a + 1) < d + a := by
    by_contra fail
    have il : i = d - 1 := by omega
    have di : 1 ≤ d := by omega
    have cast : (i : ZMod d) = -1 := by
      rw [il, Nat.cast_sub di, ZMod.natCast_self, zero_sub]
      simp
    apply ir
    rw [cast, Nat.cast_add, Nat.cast_add, ZMod.natCast_self]
    ring
  have v := later_high_base_post D post (b := a + 1) (i := i) (by omega) (by omega) ed i0 id fit
  simpa [Nat.add_assoc] using v

/-- Off-off vanishing at the next grade, conditional only on the one
unresolved small endpoint (plus the earlier-grade physical inputs). -/
theorem next_high_off_off [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d)
    (endpoint : lift Y n (d + a + 1) (n + a - d) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  let s := d + a + 1
  have L := next_high_active_lower D post norm ae
  have base := next_high_base D post ae ed endpoint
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
  -- At the one extra grade, a row at `d+1` is still a post row.
  by_cases xf : s < x + a
  swap
  · exact post x q xgt (by dsimp [s] at *; omega)
  by_cases qs : s < q
  · exact direct x q sum ox oq xf qs
  by_cases qf : s < q + a
  · rw [D.Y_skew, direct q x (by omega) oq ox qf (by dsimp [s] at *; omega), neg_zero]
  · rw [D.Y_skew, post q x qgt (by dsimp [s] at *; omega), neg_zero]

/-- The actual next-grade off-off vanishing when the leading zero phase is
blank. The endpoint is proved, not supplied as an assumption. -/
theorem next_high_off_off_blank [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (blank : F 0 = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  apply next_high_off_off D post norm ae ed
  · rw [next_high_endpoint_iff D]
    exact next_high_endpoint_blank D post norm ae ed blank
  · exact sum
  · exact ox
  · exact oq

/-- Complete off-off vanishing at the next grade, with no endpoint or blank
assumption. -/
theorem next_high_off_off_all [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  apply next_high_off_off D post norm ae ed
  · rw [next_high_endpoint_iff D]
    exact next_high_endpoint_all D post norm ae ed
  · exact sum
  · exact ox
  · exact oq

/-- Next-grade off-off vanishing at the collision, with no zero-phase or
extra blank hypothesis. -/
theorem next_high_off_off_collision [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (collision : 2 * a = d)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  apply next_high_off_off D post norm ae ed
  · rw [next_high_endpoint_iff D]
    exact next_high_endpoint_collision D post norm ae ed collision
  · exact sum
  · exact ox
  · exact oq

/-- Next-grade off-off vanishing in both zero-phase cases when the actual
blank interval reaches `-a`. -/
theorem next_high_off_off_both [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) (wide : 2 * a ≤ e)
    (blank : ∀ r : ℕ, 0 < r → r ≤ e - a → F (-(r : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  apply next_high_off_off D post norm ae ed
  · rw [next_high_endpoint_iff D]
    exact next_high_endpoint_both D post norm ae ed wide blank
  · exact sum
  · exact ox
  · exact oq

/-- At the next grade, every earlier anchor term cancels. In particular the
new `d+a` cap is treated by `first_high_support`, while the distinguished
grade-`d` term uses two shifts of the already settled grade `a+1`. -/
theorem next_high_anchor [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d) :
    ∀ g, 0 < g → g < d + a + 1 → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + (d + a + 1) →
      lift Y n g (n - d) * (X v (n + a + (d + a + 1) - g - v) +
        X w (n + a + (d + a + 1) - g - w)) = 0 := by
  intro g g0 gs v w ov ow vA wA sum
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have val : lift Y n g (n - d) = Y (d + g) (n - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - (n - d : ℕ)).toNat = d + g by omega]
  rcases lt_trichotomy g d with gd | ge | gd
  · have zero : Y (d + g) (n - d) = 0 := by
      by_contra nz
      obtain ⟨_, c | c⟩ := (D.toTiedData.settled g0 gd).support _ _ (by omega) nz <;> omega
    rw [val, zero, zero_mul]
  · subst g
    refine mul_eq_zero_of_right _ ?_
    set j := n + a - v with hj
    have oj : ¬d ∣ n + a - j := by rwa [show n + a - j = v by omega]
    have op : ¬d ∣ j + (a + 1) := fun c => by
      refine ow ?_
      rw [show w = j + (a + 1) + d + d by omega]
      exact dvd_add (dvd_add c dvd_rfl) dvd_rfl
    have it := iterate_step (h := a + 1) (D.toTiedData.settled (h := a + 1)
      (by omega) (by omega)).regular 2 j oj op (by omega)
    have e1 : X v (n + a + (d + a + 1) - d - v) = X (n + a - j) (j + (a + 1)) := by
      congr 1 <;> omega
    have e2 : X w (n + a + (d + a + 1) - d - w) =
        -X (n + a - (j + 2 * d)) (j + 2 * d + (a + 1)) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [e1, e2, it, add_neg_cancel]
  · have zero : Y (d + g) (n - d) = 0 := by
      by_contra nz
      by_cases before : g < d + a
      · rcases (D.upper gd before).1 _ _ (by omega) nz with c | c <;> omega
      · have eq : g = d + a := by omega
        subst g
        rcases first_high_support D post norm (x := d + (d + a)) (q := n - d)
          (by omega) nz with c | c <;> omega
    rw [val, zero, zero_mul]

/-- The grade-one grid list needed by the active triple at `d+a+1`.
This is the previously settled singular step at comparison grade `a+1`,
not the unrelated next-grade regular step. -/
theorem next_high_one_grid [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (ed : e < d)
    {u : ℕ} (du : d ∣ u) (d_u : d ≤ u) (un : u ≤ n) :
    X u (n + a + 1 - u) = X n (a + 1) := by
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
  have h := (D.toTiedData.settled (h := a + 1) (by omega) (by omega)).singular 1
    (by omega) (by omega) i iM
  rw [show n - i * d = u by omega, show a + i * d + 1 = n + a + 1 - u by omega] at h
  exact h

/-- Both actual grade-one factors at the active triple cancel against the
same grid value. This is the complete grade-`d` predecessor response. -/
theorem next_high_active_grade_d [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (ed : e < d)
    {I : ℕ} (dI : d ∣ I) (I2 : 2 * d ≤ I) (In : I < n) :
    X n (n + a + 1 - n) + X (n + (d + a + 1) - I)
        (n + a + 1 - (n + (d + a + 1) - I)) = 0 ∧
      X I (n + a + 1 - I) + X (n + (d + a + 1) - I)
        (n + a + 1 - (n + (d + a + 1) - I)) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have lower : d ∣ I - d := Nat.dvd_sub dI dvd_rfl
  have g1 := next_high_one_grid D ae ed dI (by omega) (by omega)
  have g2 := next_high_one_grid D ae ed lower (by omega) (by omega)
  have other : X (n + (d + a + 1) - I) (n + a + 1 - (n + (d + a + 1) - I)) =
      -X n (a + 1) := by
    rw [D.X_skew, show n + a + 1 - (n + (d + a + 1) - I) = I - d by omega,
      show n + (d + a + 1) - I = n + a + 1 - (I - d) by omega, g2]
  rw [show n + a + 1 - n = a + 1 by omega, g1, other, add_neg_cancel]
  exact ⟨rfl, rfl⟩

/-- The actual old-active triple at `d+a+1`. The predecessor grade `d`
reads the singular grade-one grid list, not a leading pulse and not a
hypothetical grade-`d` transfer. -/
theorem next_high_old_active [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d)
    {I : ℕ} (dI : d ∣ I) (In : I < n) (act : X I (n - I) ≠ 0) :
    Y I (n + (d + a + 1) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have := D.fit
  have Ibig := first_high_active_fit D dI In act
  set s := d + a + 1 with hs
  set z := n + s - I with hz
  have oz : ¬d ∣ z := by
    intro dz
    have v : d ∣ n + d + (a + 1) := by
      have v := dvd_add dz dI
      rwa [show z + I = n + d + (a + 1) by omega] at v
    have da : d ∣ a + 1 := (Nat.dvd_add_right (dvd_add D.d_n dvd_rfl)).1 v
    have := Nat.le_of_dvd (by omega : 0 < a + 1) da
    omega
  have zA : z ≤ n + a := by omega
  have sum : I + n + z = n + (n + a) + (d + 1) := by omega
  have eq := D.toSiteArrays.sites (s := d + 1) (u := I) (v := n) (w := z)
    (by omega) (by omega) zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have supp : ∀ g, 0 < g → g < d + 2 → g ≠ d → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d := by
    intro g g0 gs gd x q sum nz
    rcases lt_or_gt_of_ne gd with lt | gt
    · exact ((D.toTiedData.settled g0 lt).support x q sum nz).2
    · by_cases small : g < d + a
      · exact (D.upper gt small).1 x q sum nz
      · have eqg : g = d + a := by omega
        subst g
        exact first_high_support D post norm sum nz
  have gI : ∀ g ≤ d + 1, g ≠ d → lift Y n g I = 0 := by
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
  have gn : ∀ g ≤ d + 1, g ≠ d → lift Y n g n = 0 := by
    intro g gs gd
    rw [entry g n (by omega), show n + g - n = g by omega]
    by_cases below : g < d
    · exact D.below g n below
    by_contra nz
    rcases supp g (by omega) (by omega) gd g n (by omega) nz with h | h <;> omega
  have gz : ∀ g ≤ d + 1, lift Y n g z = 0 := by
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
  have gdterm := next_high_active_grade_d D ae ed dI (by omega) In
  have history : ∀ g, g ≤ d + 1 →
      lift Y n g I * (X n (n + a + (d + 1) - g - n) + X z (n + a + (d + 1) - g - z)) +
      lift Y n g n * (X I (n + a + (d + 1) - g - I) + X z (n + a + (d + 1) - g - z)) +
      lift Y n g z * (X I (n + a + (d + 1) - g - I) + X n (n + a + (d + 1) - g - n)) = 0 := by
    intro g gs
    by_cases gd : g = d
    · subst g
      rw [gz d (by omega), zero_mul, add_zero,
        show n + a + (d + 1) - d - n = n + a + 1 - n by omega,
        show n + a + (d + 1) - d - I = n + a + 1 - I by omega,
        show n + a + (d + 1) - d - z = n + a + 1 - z by omega,
        gdterm.1, gdterm.2, mul_zero, mul_zero, add_zero]
    · rw [gI g gs gd, gn g gs gd, gz g gs, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  rw [sum_eq_zero (fun g hg => history g (by have := mem_range.1 hg; omega)), zero_add] at eq
  have oldz : SiteArrays.oldLeg X Y n a z I n = 0 := D.toSiteArrays.old_off oz _
  have oldn : SiteArrays.oldLeg X Y n a n z I = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X n p = 0
    · rw [c, zero_mul]
    exfalso
    have p0 := Nat.eq_zero_of_dvd_of_lt (D.X_old n p (by omega) c).2 (by omega : p < d)
    exact c (by rw [p0]; exact D.toSiteArrays.X_axis n)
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

/-- The actual `eq:tied-regular` step at `d+a+1`, with the fresh
normalization at that grade. No transfer at grade `d` is assumed. -/
theorem next_high_step [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (d + a + 1))
    (room : j + d + (d + a + 1) ≤ n + a) :
    X (n + a - j) (j + (d + a + 1)) =
      X (n + a - (j + d)) (j + d + (d + a + 1)) := by
  apply ActiveLowerGrades.step_off D.toTiedData (by have := D.a_pos; omega)
    (next_high_active_lower D post norm ae)
    (fun _ _ sum ox oq => next_high_off_off_all D post norm ae ed sum ox oq)
    norm_next (next_high_anchor D post norm ae ed) oj partner room

/-- The inactive-grid test at the next grade when `I≥3d`. The moving
representative and its mate both fit in the actual interval; the predecessor
at grade `d` uses grade `a+1`, not grade `a` or the new grade. -/
theorem next_high_inactive_wide [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    {I : ℕ} (dI : d ∣ I) (I3 : 3 * d ≤ I) (In : I < n)
    (old : X I (n - I) = 0) : Y I (n + (d + a + 1) - I) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have off : ((d + a + 1 : ℕ) : ZMod d) ≠ 0 := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, ← Nat.cast_one,
      ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
    intro c
    have := Nat.le_of_dvd (by omega : 0 < a + 1) c
    omega
  have nontriv : ((d + a + 1 : ℕ) : ZMod d) ≠ a := by
    intro h
    have z : ((1 : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add] at h
      linear_combination h
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < 1) div
    omega
  have L := next_high_active_lower D post norm ae
  have base := next_high_base D post ae ed (by
    rw [next_high_endpoint_iff D]
    exact next_high_endpoint_all D post norm ae ed)
  have regular : ∀ i : ℕ, 0 < i → i + (d + a + 1) < n + 2 * a → i ≤ n + a →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - ((d + a + 1 : ℕ) : ZMod d) →
      lift Y n (d + a + 1) (n + a - i) = 0 := by
    intro i i0 room iA r1 r2
    exact L.regular_vanish (by omega) D.cycle D.values base i0 room iA r1 r2
  have out := L.grid_vanish (by omega) D.X_below D.cycle D.values off (Or.inl nontriv)
    regular dI (by omega) (by omega) old (by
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
        have opart : ¬d ∣ j + (a + 1) := fun c => by
          refine ow ?_
          rw [show w = (j + (a + 1)) + (n - I + d) by omega]
          exact dvd_add c (dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl)
        have it := iterate_step (h := a + 1)
          (D.toTiedData.settled (h := a + 1) (by omega) (by omega)).regular
          m j oj opart (by omega)
        have e1 : X v (n + a + (d + a + 1) - d - v) = X (n + a - j) (j + (a + 1)) := by
          congr 1 <;> omega
        have e2 : X w (n + a + (d + a + 1) - d - w) =
            -X (n + a - (j + m * d)) (j + m * d + (a + 1)) := by
          rw [D.X_skew]
          congr 2 <;> omega
        rw [e1, e2, it, add_neg_cancel]
      · refine mul_eq_zero_of_left ?_ _
        rw [val]
        by_contra nz
        by_cases before : g < d + a
        · exact cap (by omega) ((D.upper gd before).1 _ _ (by omega) nz)
        · have eqg : g = d + a := by omega
          subst g
          exact cap (by omega) (first_high_support D post norm (by omega) nz)) (by
      intro j j0 jd r1 r2
      have jA : j ≤ n + a := by omega
      have oj : ¬d ∣ n + a - j := fun c => by
        have := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_sub jA, Nat.cast_add, n0, zero_add, sub_eq_zero] at this
        exact r1 this.symm
      have opart : ¬d ∣ j + (d + a + 1) := fun c => by
        have := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_add] at this
        exact r2 (by linear_combination this)
      obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub D.d_n dI
      rw [Nat.mul_comm d m] at hm
      have it := iterate_step (h := d + a + 1)
        (fun j => next_high_step D post norm norm_next ae ed (j := j)) m j oj opart (by omega)
      rwa [show n + a - (j + m * d) = I + a - j by omega,
        show j + m * d + (d + a + 1) = n + (d + a + 1) + j - I by omega] at it)
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (d + a + 1 : ℕ) - I).toNat = n + (d + a + 1) - I by omega] at out
  rw [D.Y_skew, out, neg_zero]

/-- Actual lower-grid history for the next grade, valid from `2d` onward.
The grade-`d` response uses the already settled grade-`a+1` list. -/
theorem next_high_grid_history [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (ae : a < e) (ed : e < d)
    {I : ℕ} (dI : d ∣ I) (_I2 : 2 * d ≤ I) (In : I < n) :
    ∀ g, 0 < g → g < d + a + 1 → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      I + v + w = n + (n + a) + (d + a + 1) →
      lift Y n g I * (X v (n + a + (d + a + 1) - g - v) +
        X w (n + a + (d + a + 1) - g - w)) = 0 := by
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
    have opart : ¬d ∣ j + (a + 1) := fun c => by
      refine ow ?_
      rw [show w = (j + (a + 1)) + (n - I + d) by omega]
      exact dvd_add c (dvd_add (Nat.dvd_sub D.d_n dI) dvd_rfl)
    have it := iterate_step (h := a + 1)
      (D.toTiedData.settled (h := a + 1) (by omega) (by omega)).regular m j oj opart (by omega)
    have e1 : X v (n + a + (d + a + 1) - d - v) = X (n + a - j) (j + (a + 1)) := by
      congr 1 <;> omega
    have e2 : X w (n + a + (d + a + 1) - d - w) =
        -X (n + a - (j + m * d)) (j + m * d + (a + 1)) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [e1, e2, it, add_neg_cancel]
  · refine mul_eq_zero_of_left ?_ _
    rw [val]
    by_contra nz
    by_cases before : g < d + a
    · exact cap (by omega) ((D.upper gd before).1 _ _ (by omega) nz)
    · have eqg : g = d + a := by omega
      subst g
      exact cap (by omega) (first_high_support D post norm (by omega) nz)

/-- The actual short-grid aperture at the next grade. If a moving class has
a positive proper representative strictly before `d-1`, the two real probes
fit; their predecessor history is paid individually. -/
theorem next_high_short_private [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (old : X (2 * d) (n - 2 * d) = 0)
    {j : ℕ} (j0 : 0 < j) (fit : j + 1 < d)
    (ja : (j : ZMod d) ≠ a)
    (jpartner : (j : ZMod d) ≠ -((d + a + 1 : ℕ) : ZMod d))
    (move : F j ≠ F ((j : ZMod d) + ((d + a + 1 : ℕ) : ZMod d))) :
    Y (2 * d) (n + a + 1 - d) = 0 := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  set s := d + a + 1 with hs
  set k := d - 1 - j with hk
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
  have L := next_high_active_lower D post norm ae
  have ov : ¬d ∣ v := (L.off_iff (by omega)).2 ja
  have ow : ¬d ∣ w := (L.off_iff (by omega)).2 nk
  have sum : 2 * d + v + w = n + (n + a) + s := by dsimp [s]; omega
  have eq := D.toSiteArrays.sites (s := s) (u := 2 * d) (v := v) (w := w)
    (by omega) (by omega) (by omega) sum
  have oldv : SiteArrays.oldLeg X Y n a v w (2 * d) = 0 := D.toSiteArrays.old_off ov _
  have oldw : SiteArrays.oldLeg X Y n a w (2 * d) v = 0 := D.toSiteArrays.old_off ow _
  have oldu : SiteArrays.oldLeg X Y n a (2 * d) v w = 0 := by
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases z : X (2 * d) p = 0
    · rw [z, zero_mul]
    exfalso
    have dp := (D.X_old (2 * d) p (by omega) z).2
    have np : n ≤ 2 * d + p := by
      by_contra b
      exact z (D.X_below _ _ (by omega))
    have div : d ∣ p - (n - 2 * d) :=
      Nat.dvd_sub dp (Nat.dvd_sub D.d_n Idiv)
    have diff := Nat.eq_zero_of_dvd_of_lt div (by omega : p - (n - 2 * d) < d)
    exact z (by rw [show p = n - 2 * d by omega]; exact old)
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
    have op : ¬d ∣ j + s := by
      intro div
      have h := (ZMod.natCast_eq_zero_iff _ _).2 div
      rw [Nat.cast_add] at h
      exact jpartner (by linear_combination h)
    have slide := iterate_step (h := s)
      (fun i => next_high_step D post norm norm_next ae ed (j := i)) m j ov op (by omega)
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
    have div : d ∣ j + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
      dsimp [s] at h
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have zero := Nat.eq_zero_of_dvd_of_lt div (by omega : j + 1 < d)
    omega
  have rk : (k : ZMod d) ≠ a - s := by
    intro h
    have z : (j : ZMod d) = 0 := by linear_combination ck - h
    exact (Nat.not_dvd_of_pos_of_lt j0 (by omega)) ((ZMod.natCast_eq_zero_iff _ _).1 z)
  have base := next_high_base D post ae ed (by
    rw [next_high_endpoint_iff D]
    exact next_high_endpoint_all D post norm ae ed)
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
    show ((n : ℤ) + s - (2 * d : ℕ)).toNat = n + a + 1 - d by dsimp [s]; omega] at out
  rw [D.Y_skew, out, neg_zero]

/-- The wide grid input needed by the next short grid-leg probe, outside the
double-grid collision `2a+1=d`. Its list grade is `a+1`; each individual
step is supplied by the already settled earlier-grade package. -/
theorem next_short_grid_constant [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (ae : a < e) (ed : e < d) (collision : 2 * a + 1 ≠ d)
    {i : ℕ} (iM : i < M) :
    X (n - i * d) (a + i * d + (a + 1)) = X n (a + (a + 1)) := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have nM := D.grid
  have off : ¬d ∣ a + (a + 1) := by
    intro div
    have low : d ≤ a + (a + 1) := Nat.le_of_dvd (by omega) div
    have rem := Nat.dvd_sub div (dvd_rfl : d ∣ d)
    have z := Nat.eq_zero_of_dvd_of_lt rem (by omega : a + (a + 1) - d < d)
    exact collision (by omega)
  have L := first_high_lower D
  induction i with
  | zero => simp
  | succ i ih =>
    have im : i < M := by omega
    have iu : (i + 2) * d ≤ n := by
      have mul := Nat.mul_le_mul_right d (show i + 2 ≤ M by omega)
      have : (i + 2) * d ≤ M * d := by simpa [Nat.mul_comm] using mul
      omega
    have iu' : i * d + 2 * d ≤ n := by simpa [Nat.add_mul] using iu
    have succmul : (i + 1) * d = i * d + d := by simp [Nat.add_mul]
    have du : d ∣ n - i * d := Nat.dvd_sub D.d_n (dvd_mul_left d i)
    have ou : ¬d ∣ n + a + d + (a + 1) - (n - i * d) := by
      intro div
      have p : d ∣ n - (n - i * d) + d :=
        dvd_add (Nat.dvd_sub D.d_n du) dvd_rfl
      have div' : d ∣ (n - (n - i * d) + d) + (a + (a + 1)) := by
        convert div using 1; omega
      exact off ((Nat.dvd_add_right p).1 div')
    have step := L.step (a + 1) (by omega) (by omega) (n - i * d) (by omega)
      (by omega) ou
    rw [show n - i * d - d = n - (i + 1) * d by
        rw [Nat.add_mul, Nat.one_mul]; omega,
      show n + a + (a + 1) - (n - (i + 1) * d) = a + (i + 1) * d + (a + 1) by omega,
      show n + a + (a + 1) - (n - i * d) = a + i * d + (a + 1) by omega] at step
    exact step.trans (ih im)

/-- The first short site when the zero phase is blank: the real blank at
`a+1` excludes zero from the moving class, and the other excluded phase
excludes the last, non-fitting representative `d-1`. -/
theorem next_high_short_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    (old : X (2 * d) (n - 2 * d) = 0)
    (zero : F 0 = 0) (posblank : F ((a : ZMod d) + 1) = 0) :
    Y (2 * d) (n + a + 1 - d) = 0 := by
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
  apply next_high_short_private D post norm norm_next ae ed old xpos xfit
  · simpa using xa
  · simpa using xn
  · simpa using move

/-- At the next grade, all actual sites except the two orientations of the
short grid site `2d` are supported only at the caps. -/
theorem next_high_support_except_short [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d)
    {x q : ℕ} (sum : x + q = n + (d + a + 1))
    (xshort : x ≠ 2 * d) (qshort : q ≠ 2 * d) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have gridzero : ∀ I, d ∣ I → I ≠ d → I ≠ 2 * d → I ≤ n + (d + a + 1) →
      Y I (n + (d + a + 1) - I) = 0 := by
    intro I dI Id I2 Is
    rcases Nat.lt_or_ge n I with nI | In
    · have h : d ≤ I - n := Nat.le_of_dvd (by omega) (Nat.dvd_sub dI D.d_n)
      rw [D.Y_skew, D.below _ I (by omega), neg_zero]
    rcases Nat.eq_zero_or_pos I with iz | ip
    · rw [iz]
      exact D.below 0 _ (by omega)
    rcases In.lt_or_eq with Il | eq
    swap
    · subst I
      rw [show n + (d + a + 1) - n = d + a + 1 by omega, D.Y_skew,
        post (d + a + 1) n (by omega) (by omega), neg_zero]
    by_cases active : X I (n - I) = 0
    swap
    · exact next_high_old_active D post norm ae ed dI Il active
    have I3 : 3 * d ≤ I := by
      obtain ⟨m, hm⟩ := dI
      have m3 : 3 ≤ m := by
        by_contra h
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · simp at hm
          omega
        · simp at hm
          omega
        · have : I = 2 * d := by simpa [Nat.mul_comm] using hm
          exact I2 this
      have v := Nat.mul_le_mul_left d m3
      rw [← hm] at v
      omega
    exact next_high_inactive_wide D post norm norm_next ae ed dI I3 Il active
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · apply ne
    have h := gridzero x dx none.1 xshort (by omega)
    rwa [show n + (d + a + 1) - x = q by omega] at h
  by_cases dq : d ∣ q
  · apply ne
    have h := gridzero q dq none.2 qshort (by omega)
    rw [show n + (d + a + 1) - q = x by omega] at h
    rw [D.Y_skew, h, neg_zero]
  exact ne (next_high_off_off_all D post norm ae ed sum dx dq)

/-- Full next-grade cap support in the zero-phase-blank case. The actual
negative blank at `-1` gives the paired blank at `a+1`. -/
theorem next_high_support_zero [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (norm : Y (n - d) (d + (d + a)) = 0)
    (norm_next : Y (n - d) (d + (d + a + 1)) = 0)
    (ae : a < e) (ed : e < d) (zero : F 0 = 0)
    (blank : F (-(1 : ZMod d)) = 0)
    {x q : ℕ} (sum : x + q = n + (d + a + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := D.a_pos
  have := D.M4
  have old : X (2 * d) (n - 2 * d) = 0 := by
    by_contra nz
    have fit := first_high_active_fit D (dvd_mul_left d 2) (by omega) nz
    omega
  have posblank : F ((a : ZMod d) + 1) = 0 := by
    have o := D.cycle.odd (-1)
    rw [sub_neg_eq_add, blank, neg_zero] at o
    exact o
  have short := next_high_short_zero D post norm norm_next ae ed old zero posblank
  by_cases xs : x = 2 * d
  · subst x
    have qval : q = n + a + 1 - d := by omega
    exact absurd (by rw [qval]; exact short) ne
  by_cases qs : q = 2 * d
  · subst q
    have xval : x = n + a + 1 - d := by omega
    exact absurd (by rw [xval, D.Y_skew, short, neg_zero]) ne
  exact next_high_support_except_short D post norm norm_next ae ed sum xs qs ne

/-- Anchor cancellation through `d+e`, conditional only on support of the
earlier higher grades. The grade `d` contribution is paid by the individual
regular shifts at grade `b<d`; no shift at grade `d` is used here. -/
theorem later_high_anchor [NeZero d] [NeZero (2 : K)]
    (D : UpperData d n a e N M P X Y F B)
    {b : ℕ} (ab : a < b) (be : b ≤ e) (ed : e < d)
    (prior : ∀ g, d + a ≤ g → g < d + b → ∀ x q,
      x + q = n + g → Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ g, 0 < g → g < d + b → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + (d + b) →
      lift Y n g (n - d) * (X v (n + a + (d + b) - g - v) +
        X w (n + a + (d + b) - g - w)) = 0 := by
  intro g g0 gs v w ov ow vA wA sum
  have := D.a_pos
  have := D.a_lt
  have := D.M4
  have val : lift Y n g (n - d) = Y (d + g) (n - d) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - (n - d : ℕ)).toNat = d + g by omega]
  rcases lt_trichotomy g d with gd | ge | gd
  · have zero : Y (d + g) (n - d) = 0 := by
      by_contra nz
      obtain ⟨_, c | c⟩ := (D.toTiedData.settled g0 gd).support _ _ (by omega) nz <;> omega
    rw [val, zero, zero_mul]
  · subst g
    refine mul_eq_zero_of_right _ ?_
    set j := n + a - v with hj
    have oj : ¬d ∣ n + a - j := by rwa [show n + a - j = v by omega]
    have op : ¬d ∣ j + b := fun c => by
      refine ow ?_
      rw [show w = j + b + d + d by omega]
      exact dvd_add (dvd_add c dvd_rfl) dvd_rfl
    have it := iterate_step (h := b) (D.toTiedData.settled (h := b)
      (by omega) (by omega)).regular 2 j oj op (by omega)
    have e1 : X v (n + a + (d + b) - d - v) = X (n + a - j) (j + b) := by
      congr 1 <;> omega
    have e2 : X w (n + a + (d + b) - d - w) =
        -X (n + a - (j + 2 * d)) (j + 2 * d + b) := by
      rw [D.X_skew]
      congr 2 <;> omega
    rw [e1, e2, it, add_neg_cancel]
  · have zero : Y (d + g) (n - d) = 0 := by
      by_contra nz
      by_cases before : g < d + a
      · rcases (D.upper gd before).1 _ _ (by omega) nz with c | c <;> omega
      · rcases prior g (by omega) gs _ _ (by omega) nz with c | c <;> omega
    rw [val, zero, zero_mul]

/-- The matched-item construction of the two powers gives actual post rows
and transports them through the normalizing substitution. The square excludes
the two cap positions; no whole positive grade is required to vanish. -/
theorem natural_post_rows {F₀ G₀ : Diagram} {N n d e c A : ℕ}
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (span_eq : N = n + e) (e0 : 0 < e) (ed : e < d) (dn : d ∣ n)
    (double : 2 * d + 1 ≤ n)
    (below : VanishesBelow (ent h.xM) N n)
    (lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j =
      if i + j = n then ent h.xM i j else 0)
    (active : ent h.xM d (n - d) ≠ 0)
    (least : ∀ i < d, ent h.xM i (n - i) = 0)
    (period : ∀ i ≤ n, ent h.xM i (n - i) ≠ 0 → d ∣ i)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d) (cd : c < d)
    (square : ∀ i j, i + d ≤ n → j + d ≤ n → n < i + j → i + j ≤ n + c →
      substXY Ψ (ent h.xM) i j = 0)
    (dA : d < A) (An : A < n - d) (activeA : ent h.xM A (n - A) ≠ 0)
    (norm : ∀ u, 0 < u → u ≤ c → substXY Ψ (ent h.xM) (n - d) (d + u) = 0) :
    (∀ l, 0 < l → l ≤ c → ∀ j, ent h.xM (d + l) j = 0) ∧
    ∀ x j, d < x → x ≤ d + c → substXY Ψ (ent h.xM) x j = 0 := by
  have d0 : 0 < d := by omega
  have ratio := OneShort.ratio_of_interior (h := h) (H := e) zero one span_eq e0 ed dn double
    below lead active least period agree ne cd square dA An activeA
  have phys : ∀ l, 0 < l → l ≤ c → ∀ j, ent h.xM (d + l) j = 0 := by
    intro l l0 lc j
    by_cases jN : j ≤ N
    · exact OneShort.rows_of_ratio h d0 cd agree ratio l0 lc (by omega) j jN
    · exact dite_eq_right (by omega)
  have act : ent h.xM (n - d) d ≠ 0 := by
    rw [h.ent_skew]
    exact neg_ne_zero.2 active
  have bz : ∀ i j, i + j < n → ent h.xM i j = 0 := fun i j ij =>
    below i j (by omega) (by omega) ij
  have grid : ∀ u, 0 < u → u ≤ c → ent h.xM (n - d - u) (d + u) = 0 := by
    intro u u0 uc
    by_contra nz
    have pn := period (n - d - u) (by omega) (by
      rw [show n - (n - d - u) = d + u by omega]
      exact nz)
    have div := Nat.dvd_sub (Nat.dvd_sub dn dvd_rfl) pn
    have : d ∣ u := by
      rwa [show n - d - (n - d - u) = u by omega] at div
    have := Nat.le_of_dvd u0 this
    omega
  have triv := trivial_of_normalized zero one cd (by omega) bz act grid
    (fun u u0 uc => by rw [h.ent_skew, phys u u0 uc (n - d), neg_zero]) norm
  refine ⟨phys, ?_⟩
  intro x j dx xc
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have px := mem_range.1 hp
  rcases lt_trichotomy p d with pd | rfl | dp
  · rw [OneShort.rows_below_lag h (by omega) agree pd q, mul_zero]
  · rw [powC_near zero triv (show x ≤ p + c by omega), ite_eq_right (by omega), zero_mul, zero_mul]
  · rw [show p = d + (p - d) by omega, phys (p - d) (by omega) (by omega) q, mul_zero]

/-- At the first higher grade, the principal square follows from the settled
caps, and the matched interior item supplies the real post rows. The two
arrays are identified literally by `Y = substXY Ψ (ent h.xM)`. -/
theorem first_high_of_natural {F₀ G₀ : Diagram} {N n d a e M P A : ℕ}
    {X : ℕ → ℕ → HField} {F : ZMod d → HField} {B : ℤ → HField}
    [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (D : UpperData d n a e N M P X (substXY Ψ (ent h.xM)) F B)
    (span_eq : N = n + e) (ed : e < d)
    (below : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (dA : d < A) (An : A < n - d) (activeA : ent h.xM A (n - A) ≠ 0)
    (norm_high : substXY Ψ (ent h.xM) (n - d) (d + (d + a)) = 0) :
    (∀ x j, d < x → x < 2 * d → substXY Ψ (ent h.xM) x j = 0) ∧
    (∀ x q, x + q = n + (d + a) → ¬d ∣ x → ¬d ∣ q →
      substXY Ψ (ent h.xM) x q = 0) ∧
    (∀ x q, x + q = n + (d + a) → substXY Ψ (ent h.xM) x q ≠ 0 → x = d ∨ q = d) ∧
    ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + (d + a) → j + d + (d + a) ≤ n + a →
      X (n + a - j) (j + (d + a)) = X (n + a - (j + d)) (j + d + (d + a)) := by
  have := D.a_pos
  have := D.a_le
  have := D.M4
  have d0 : 0 < d := by omega
  have bz : ∀ i j, i + j < n → ent h.xM i j = 0 := fun i j ij =>
    below i j (by omega) (by omega) ij
  have diag : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j = ent h.xM i j :=
    fun i j ij => substXY_diag zero one bz ij
  have lead : ∀ i j, i + j ≤ N → substXY Ψ (ent h.xM) i j =
      if i + j = n then ent h.xM i j else 0 := by
    intro i j ij
    split_ifs with eq
    · exact diag i j eq
    · rcases lt_or_gt_of_ne eq with lt | gt
      · exact D.Y_below i j lt
      · exact D.grades i j gt (by omega)
  have active : ent h.xM d (n - d) ≠ 0 := by
    rw [← diag d (n - d) (by omega)]
    exact D.toTiedData.pivot
  have least : ∀ i < d, ent h.xM i (n - i) = 0 := by
    intro i id
    rw [← diag i (n - i) (by omega)]
    exact D.below i _ id
  have period : ∀ i ≤ n, ent h.xM i (n - i) ≠ 0 → d ∣ i := by
    intro i in' nz
    exact D.lead i (n - i) (by omega) (by rwa [diag i (n - i) (by omega)])
  have cd : d - 1 < d := by omega
  have square : ∀ i j, i + d ≤ n → j + d ≤ n → n < i + j → i + j ≤ n + (d - 1) →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j id jd lo hi
    by_contra nz
    have sup := (D.toTiedData.settled (h := i + j - n) (by omega) (by omega)).support i j (by omega) nz
    rcases sup.2 with cap | cap <;> omega
  have result := natural_post_rows h zero one span_eq (by omega) ed D.d_n (by omega) below lead
    active least period agree ne cd square dA An activeA
    (fun u u0 uc => D.norm u u0 (by omega))
  have post : ∀ x j, d < x → x < 2 * d → substXY Ψ (ent h.xM) x j = 0 :=
    fun x j dx x2 => result.2 x j dx (by omega)
  exact ⟨post, (fun x q sum ox oq => first_high_off_off D post sum ox oq),
    (fun x q sum nz => first_high_support D post norm_high sum nz),
    fun j oj op room => first_high_step D post norm_high oj op room⟩

/-- The two physical stopped powers give real post rows, provided the physical
coefficient difference has been identified with the current array. This is a
whole-row statement and is not a consequence of normalized cap support alone. -/
theorem high_post_rows_of_drives {F₀ G₀ : Diagram}
    (hF : IsConnectedSkew F₀) (hG : IsConnectedSkew G₀)
    {D a w w' r e e' q : ℕ} {T : PowerSeries HField}
    {Y : ℕ → ℕ → HField}
    (hrD : r < D) (hrF : r < span F₀) (hq : 2 ≤ q)
    (lag : ∀ k < D, uA hG k = uA hF k) (first : uA hG D ≠ uA hF D)
    (one : Drive hF hG D D w r e T) (two : Drive hF hG D a w' r e' (T ^ q))
    (axis : ∀ i, 0 < i → i ≤ r → Y (D + i) 0 = 0)
    (physical : ∀ i, 0 < i → i ≤ r → ∀ m : ℕ+,
      Y (D + i) m = coeff (D + i) (qS hG m - qS hF m)) :
    (∀ i, 0 < i → i ≤ r → coeff i T = 0) ∧
      ∀ i, 0 < i → i ≤ r → ∀ j, Y (D + i) j = 0 := by
  obtain ⟨triv, rows⟩ := rows_of_two_drives hF hG hrD hrF hq lag first one two
  refine ⟨triv, ?_⟩
  intro i i0 ir j
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · exact axis i i0 ir
  · have h := (physical i i0 ir ⟨j, jp⟩).trans ((rows i i0 ir).2 ⟨j, jp⟩)
    simpa using h

end SkewExistenceAyb.FirstGrid
