/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.TiedLowerFirstMixed

/-!
# The next tied lower mixed grade (`subsec:first-grid`)

The actual common change, earlier caps, and fitted anchor are kept distinct
from the current mixed support they produce.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

variable {d n a e N s : ℕ} {X Y : ℕ → ℕ → HField}
variable {F : ZMod d → HField}

/-- The actual anchor cubic at a symbolic lower cost, using only its
active lower package and the explicit earlier anchor cancellation. -/
theorem lower_raw_regular_step [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N s X Y) (four : 4 * d ≤ n) (s0 : 0 < s)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (offoff : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + s) = 0)
    (history : ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + s →
      lift Y n g (n - d) * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + s)
    (room : j + d + s ≤ n + a) :
    X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := by
  have := L.a_pos
  have := L.a_lt
  have := L.fit
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.d_n
  set k := n + a - d - s - j with hk
  set u := n - d with hu
  set v := n + a - j with hv
  set w := n + a - k with hw
  have wval : w = d + s + j := by omega
  have ow : ¬d ∣ w := by
    rw [wval, Nat.add_assoc, Nat.dvd_add_right dvd_rfl, Nat.add_comm]
    exact partner
  have sum : u + v + w = n + (n + a) + s := by omega
  have uA : u ≤ n + a := by omega
  have vA : v ≤ n + a := by omega
  have wA : w ≤ n + a := by omega
  have eq := L.toSiteArrays.sites (u := u) (v := v) (w := w) uA vA wA sum
  have anchor : X (n - d) d = 0 := by
    by_contra nz
    have y := disjoint (n - d) d (by omega) nz
    have p : Y (n - d) d ≠ 0 := by
      rw [L.Y_skew]
      exact neg_ne_zero.2 pivot
    exact p y
  have oldu : SiteArrays.oldLeg X Y n a u v w = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X u p = 0
    · rw [c, zero_mul]
    exfalso
    obtain ⟨q, rfl⟩ := (L.X_old u p (by omega) c).2
    have q2 : q < 2 := by
      by_contra b
      have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
      omega
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact c (by rw [Nat.mul_zero]; exact L.toSiteArrays.X_axis u)
    · exact c (by rw [Nat.mul_one, hu]; exact anchor)
  have oldp : ∀ x y z : ℕ, ¬d ∣ x → SiteArrays.oldLeg X Y n a x y z = 0 := fun x y z ox =>
    L.toSiteArrays.old_off ox _
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have top : lift Y n s u = 0 := by
    rw [entry s u (by omega), show n + s - u = d + s by omega, L.Y_skew, hu, norm, neg_zero]
  have lead_v : lift Y n 0 v = 0 := by
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [show ((n : ℤ) + (0 : ℕ) - v).toNat = n - v by omega, Int.toNat_natCast]
    by_contra ne
    have h := Nat.dvd_sub L.d_n (L.lead _ _ (by omega) ne)
    rw [show n - (n - v) = v by omega] at h
    exact oj h
  have lead_w : lift Y n 0 w = 0 := by
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [show ((n : ℤ) + (0 : ℕ) - w).toNat = n - w by omega, Int.toNat_natCast]
    by_contra ne
    have h := Nat.dvd_sub L.d_n (L.lead _ _ (by omega) ne)
    rw [show n - (n - w) = w by omega] at h
    exact ow h
  have Xu : X u (n + a - u) = F a := by
    have e1 := sample (a + d) (by omega) (by omega)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero] at e1
    rwa [show n + a - (a + d) = u by omega, show a + d = n + a - u by omega] at e1
  have current : ∀ i i' : ℕ, i + i' + d + s = n + a → ¬d ∣ n + a - i → ¬d ∣ n + a - i' →
      lift Y n s (n + a - i) * (X u (n + a - u) + X (n + a - i') (n + a - (n + a - i'))) = 0 := by
    intro i i' e2 oi oi'
    set y := n + a - i with hy
    rcases Nat.lt_or_ge (n + s) y with c | ys
    · have z : lift Y n s y = 0 := by
        unfold lift zEntry
        rw [ite_eq_right (by omega)]
      rw [z, zero_mul]
    by_cases mix : d ∣ n + s - y
    swap
    · rw [entry s y ys, offoff _ _ (by omega) mix oi, zero_mul]
    rcases Nat.eq_zero_or_pos i' with c | c
    · have yv : y = d + s := by omega
      rw [entry s y (by omega), show n + s - y = n - d by omega, yv, norm, zero_mul]
    have Xi : X (n + a - i') (n + a - (n + a - i')) = F i' := by
      rw [show n + a - (n + a - i') = i' by omega, sample i' c (by omega)]
    have i0 : (i' : ZMod d) = 0 := by
      have m := (ZMod.natCast_eq_zero_iff _ _).2 mix
      have c2 := congrArg (Nat.cast : ℕ → ZMod d) (show i' + d + (n + s - y) = n by omega)
      rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero, m, add_zero, n0] at c2
      exact c2
    have o := cycle.odd 0
    rw [sub_zero] at o
    rw [Xu, Xi, i0, o, neg_add_cancel, mul_zero]
  have cv := current j k (by omega) oj (by rwa [← hw])
  have cw := current k j (by omega) (by rwa [← hw]) oj
  rw [show n + a - j = v by rfl, show n + a - k = w by rfl] at cv cw
  rw [oldu, oldp v w u oj, oldp w u v ow, add_zero, add_zero, add_zero, sum_range_succ',
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have := mem_range.1 hg
    rcases (show g + 1 ≤ s by omega).lt_or_eq with c | c
    · rw [history (g + 1) (by omega) c v w oj ow vA wA sum, zero_add,
        L.leg_off c oj ow uA wA sum, L.leg_off c ow oj uA vA (by omega), add_zero]
    · rw [c, top, zero_mul, zero_add, show n + a + s - s - u = n + a - u by omega,
        show n + a + s - s - v = n + a - v by omega,
        show n + a + s - s - w = n + a - w by omega, cv, cw, add_zero]
  have piv : lift Y n 0 u = Y d (n - d) := by
    rw [entry 0 u (by omega), show n + 0 - u = d by omega]
  have Zv : X v (n + a + s - 0 - v) = X (n + a - j) (j + s) := by
    rw [show n + a + s - 0 - v = j + s by omega]
  have Zw : X w (n + a + s - 0 - w) = -X (n + a - (j + d)) (j + d + s) := by
    rw [L.X_skew, show n + a + s - 0 - w = n + a - (j + d) by omega,
      show w = j + d + s by omega]
  rw [lead_v, lead_w, zero_mul, zero_mul, add_zero, add_zero, piv, Zv, Zw,
    ← sub_eq_add_neg] at eq
  exact sub_eq_zero.1 ((mul_eq_zero.1 eq).resolve_left pivot)

/-- Earlier cap support kills every positive anchor-leg response at a
lower cost; no future row or normalization is used. -/
theorem lower_prior_anchor_history [NeZero d]
    (_S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (sd : s < d)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d) :
    ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      n - d + v + w = n + (n + a) + s →
      lift Y n g (n - d) * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0 := by
  intro g g0 gs v w ov ow vA wA sum
  have z : lift Y n g (n - d) = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - (n - d : ℕ)).toNat = d + g by omega]
    by_contra nz
    rcases prior g g0 gs _ _ (by omega) nz with cap | cap <;> omega
  rw [z, zero_mul]

/-- No positive earlier cap can sit on an interior grid leg other than
`d`, because the current lower cost is strictly less than `d`. -/
theorem lower_prior_grid_history [NeZero d]
    (S : SiteArrays d n a N X Y) (sd : s < d)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d)
    {I : ℕ} (dI : d ∣ I) (Id : I ≠ d) (In : I < n) :
    ∀ g, 0 < g → g < s → ∀ v w, ¬d ∣ v → ¬d ∣ w → v ≤ n + a → w ≤ n + a →
      I + v + w = n + (n + a) + s →
      lift Y n g I * (X v (n + a + s - g - v) + X w (n + a + s - g - w)) = 0 := by
  intro g g0 gs v w ov ow vA wA sum
  have z : lift Y n g I = 0 := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - I).toNat = n + g - I by omega]
    by_contra nz
    rcases prior g g0 gs _ _ (by omega) nz with cap | cap
    · have div : d ∣ g := by
        have q : d ∣ n + g := by
          rw [show n + g = I + d by omega]
          exact dvd_add dI dvd_rfl
        exact (Nat.dvd_add_right S.d_n).1 q
      have zero := Nat.eq_zero_of_dvd_of_lt div (by omega : g < d)
      omega
    · exact Id cap
  rw [z, zero_mul]

 
/-- The actual inactive grid test works at any lower cost `a<s<d`;
only the earlier cap family and the genuine current base are used. -/
theorem lower_raw_inactive_grid [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N s X Y) (four : 4 * d ≤ n)
    (as : a < s) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    (offoff : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + s) = 0)
    {I : ℕ} (dI : d ∣ I) (Id : d < I) (In : I < n)
    (old : X I (n - I) = 0) : Y I (n + s - I) = 0 := by
  have := L.a_pos
  have := L.a_lt
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.d_n
  have I2 : 2 * d ≤ I := by
    obtain ⟨m, hm⟩ := dI
    have two : 2 ≤ m := by
      by_contra h
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simp at hm
        omega
      · simp at hm
        omega
    have h := Nat.mul_le_mul_left d two
    rw [← hm] at h
    omega
  have off_s : (s : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) sd
  have nontriv : (s : ZMod d) ≠ a := by
    intro h
    have z : ((s - a : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_sub (by omega), h, sub_self]
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < s - a) div
    omega
  have regular : ∀ i : ℕ, 0 < i → i + s < n + 2 * a → i ≤ n + a →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - s →
      lift Y n s (n + a - i) = 0 := by
    intro i i0 room iA r1 r2
    exact L.regular_vanish (by omega) cycle sample base i0 room iA r1 r2
  have anchor := lower_prior_anchor_history L.toSiteArrays four sd prior
  have out := L.grid_vanish (by omega) Xbelow cycle sample off_s (Or.inl nontriv)
    regular dI (by omega) (by omega) old
    (lower_prior_grid_history L.toSiteArrays sd prior dI (by omega) In) (by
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
      obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub L.d_n dI
      rw [Nat.mul_comm d m] at hm
      have it := iterate_step (h := s)
        (fun j => lower_raw_regular_step L four (by omega) pivot disjoint cycle sample
          offoff norm anchor (j := j)) m j oj opart (by omega)
      rwa [show n + a - (j + m * d) = I + a - j by omega,
        show j + m * d + s = n + s + j - I by omega] at it)
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - I).toNat = n + s - I by omega] at out
  rw [L.Y_skew, out, neg_zero]

 
/-- The actual old-active triple at any lower cost `a<s<d`, from only
previous cap support. -/
theorem lower_raw_old_active [NeZero d]
    (S : SiteArrays d n a N X Y) (_four : 4 * d ≤ n) (as : a < s) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d)
    {I : ℕ} (dI : d ∣ I) (Id : d < I) (In : I < n)
    (act : X I (n - I) ≠ 0) : Y I (n + s - I) = 0 := by
  have := S.a_pos
  have := S.a_lt
  have := S.fit
  have ns : ¬d ∣ s := Nat.not_dvd_of_pos_of_lt (by omega) sd
  have off : ∀ t : ℕ, 0 < t → t < d → ¬d ∣ t := fun t t0 td c => by
    have := Nat.eq_zero_of_dvd_of_lt c td
    omega
  set z := n + s - I with hz
  have oz : ¬d ∣ z := fun c => by
    have h1 : d ∣ z + I := dvd_add c dI
    rw [show z + I = n + s by omega, Nat.dvd_add_right S.d_n] at h1
    exact ns h1
  have sum : I + n + z = n + (n + a) + (s - a) := by omega
  have zA : z ≤ n + a := by omega
  have eq := S.sites (s := s - a) (u := I) (v := n) (w := z) (by omega) (by omega) zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have gI : ∀ g ≤ s - a, lift Y n g I = 0 := by
    intro g gs
    rw [entry g I (by omega)]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · rw [Nat.add_zero, S.Y_skew, disjoint I (n - I) (by omega) act, neg_zero]
    by_contra ne
    rcases prior g g0 (by omega) _ _ (by omega) ne with cap | cap
    · have h1 : d ∣ n + g - I + I := by rw [cap]; exact dvd_add dvd_rfl dI
      rw [show n + g - I + I = n + g by omega, Nat.dvd_add_right S.d_n] at h1
      exact off g g0 (by omega) h1
    · omega
  have gn : ∀ g ≤ s - a, lift Y n g n = 0 := by
    intro g gs
    rw [entry g n (by omega), show n + g - n = g by omega]
    exact rowbelow g n (by omega)
  have gz : ∀ g ≤ s - a, lift Y n g z = 0 := by
    intro g gs
    rcases Nat.lt_or_ge (n + g) z with c | c
    · unfold lift zEntry
      rw [ite_eq_right (by omega)]
    rw [entry g z c]
    by_contra ne
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · have h1 : d ∣ n + 0 - z := lead _ _ (by omega) ne
      have h2 := Nat.dvd_sub dI h1
      rw [show I - (n + 0 - z) = s by omega] at h2
      exact ns h2
    rcases prior g g0 (by omega) _ _ (by omega) ne with cap | cap
    · have h1 : d ∣ s - g := by
        have t := Nat.dvd_sub dI (dvd_rfl : d ∣ d)
        rwa [show I - d = s - g by omega] at t
      have z := Nat.eq_zero_of_dvd_of_lt h1 (by omega : s - g < d)
      omega
    · exact oz (by rw [cap])
  rw [sum_eq_zero fun g hg => ?_, zero_add] at eq
  swap
  · have := mem_range.1 hg
    rw [gI g (by omega), gn g (by omega), gz g (by omega), zero_mul, zero_mul, zero_mul,
      add_zero, add_zero]
  have oldz : SiteArrays.oldLeg X Y n a z I n = 0 := S.old_off oz _
  have oldn : SiteArrays.oldLeg X Y n a n z I = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X n p = 0
    · rw [c, zero_mul]
    exfalso
    have p0 := Nat.eq_zero_of_dvd_of_lt (S.X_old n p (by omega) c).2 (by omega : p < d)
    exact c (by rw [p0]; exact S.X_axis n)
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
        exact rowbelow s n sd
      rw [z1, z2, add_zero]
    · intro p hp pne
      have := mem_range.1 hp
      by_cases c : X I p = 0
      · rw [c, zero_mul]
      exfalso
      have dp := (S.X_old I p (by omega) c).2
      have np : n ≤ I + p := by
        by_contra bb
        exact c (Xbelow _ _ (by omega))
      have q := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub dp (Nat.dvd_sub S.d_n dI))
        (by omega : p - (n - I) < d)
      omega
    · exact fun c => absurd (mem_range.2 (by omega)) c
  rw [oldI, oldn, oldz, add_zero, add_zero] at eq
  exact (mul_eq_zero.1 eq).resolve_left act

 
/-- The reusable lower-grade mixed step: current cap support follows from
the earlier cap family, the actual regular base and fresh anchor. -/
theorem lower_raw_support [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N s X Y) (four : 4 * d ≤ n)
    (as : a < s) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0)
    (offoff : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + s) = 0)
    {x q : ℕ} (sum : x + q = n + s) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := L.a_pos
  have := L.a_lt
  have gridzero : ∀ I, d ∣ I → I ≠ d → I ≤ n + s → Y I (n + s - I) = 0 := by
    intro I dI Id Is
    by_cases iz : I = 0
    · subst I
      exact rowbelow 0 _ (by omega)
    have ip : 0 < I := by omega
    have dI' : d ≤ I := Nat.le_of_dvd ip dI
    by_cases beyond : n < I
    · have diff : d ∣ I - n := Nat.dvd_sub dI L.d_n
      have sz := Nat.le_of_dvd (by omega : 0 < I - n) diff
      omega
    have In : I ≤ n := by omega
    by_cases same : I = n
    · subst I
      rw [show n + s - n = s by omega, L.Y_skew, rowbelow s n sd, neg_zero]
    have Il : I < n := by omega
    by_cases active : X I (n - I) = 0
    · exact lower_raw_inactive_grid L four as sd Xbelow prior pivot disjoint cycle sample base
        offoff norm dI (by omega) Il active
    · exact lower_raw_old_active L.toSiteArrays four as sd Xbelow L.lead rowbelow disjoint prior
        dI (by omega) Il active
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · apply ne
    have h := gridzero x dx none.1 (by omega)
    rwa [show n + s - x = q by omega] at h
  by_cases dq : d ∣ q
  · apply ne
    have h := gridzero q dq none.2 (by omega)
    rw [show n + s - q = x by omega] at h
    rw [L.Y_skew, h, neg_zero]
  exact ne (offoff x q sum dx dq)

 
/-- A fresh change at the current cost preserves the whole active-lower
contract. Every list read by an actual earlier cap has total strictly below
the changed cost. -/
theorem lower_active_transport [NeZero d]
    (L : ActiveLowerGrades d n a N s X Y) (_four : 4 * d ≤ n) (as : a < s)
    (Xbelow : ∀ x q, x + q < n → X x q = 0) (θ : HField) :
    ActiveLowerGrades d n a N s (substXY (shift θ s) X) (substXY (shift θ s) Y) := by
  have := L.a_pos
  have := L.a_lt
  have s0 : 0 < s := by omega
  have site : SiteArrays d n a N (substXY (shift θ s) X) (substXY (shift θ s) Y) := by
    have h := lower_first_site_arrays (e := s - 1) L.toSiteArrays (by omega) Xbelow θ
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using h
  have keepX : ∀ i j, i + j < n + s → substXY (shift θ s) X i j = X i j :=
    fun _ _ total => substXY_eq_of_lt θ s0 Xbelow total
  have keepY : ∀ i j, i + j < n + s → substXY (shift θ s) Y i j = Y i j :=
    fun _ _ total => substXY_eq_of_lt θ s0 L.Y_below total
  have keepLift : ∀ g v, g < s →
      lift (substXY (shift θ s) Y) n g v = lift Y n g v := by
    intro g v gs
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [keepY _ _ (by omega)]
  refine ⟨site, ?_, ?_, ?_⟩
  · intro x q total nz
    apply L.lead x q total
    rwa [keepY x q (by omega)] at nz
  · intro g v g0 gs off nz
    apply L.caps g v g0 gs off
    rwa [← keepLift g v gs]
  · intro g v g0 gs off nz u du uA ow
    have oldnz : lift Y n g v ≠ 0 := by rwa [keepLift g v gs] at nz
    have ag := (L.caps g v g0 gs off oldnz).1
    rw [keepX (u - d) (n + a + (s - g) - (u - d)) (by omega),
      keepX u (n + a + (s - g) - u) (by omega)]
    exact L.step_active g v g0 gs off oldnz u du uA ow

 
/-- Real rows through `d+s-1` provide the regular base at a lower cost
`s<d`; the singular residue is excluded. -/
theorem lower_raw_base [NeZero d]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (as : a < s) (_sd : s < d)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + s - 1 → Y x q = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - s → lift Y n s (n + a - i) = 0 := by
  have := S.a_pos
  have := S.a_lt
  intro i i0 id ia ir
  have value : lift Y n s (n + a - i) = Y (s + i - a) (n + a - i) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - (n + a - i : ℕ)).toNat = s + i - a by omega]
  rw [value]
  by_cases low : s + i - a < d
  · exact rowbelow _ _ low
  have neq : s + i - a ≠ d := by
    intro h
    apply ir
    have eq : d + a = s + i := by omega
    have z := congrArg (Nat.cast : ℕ → ZMod d) eq
    push_cast at z
    rw [ZMod.natCast_self] at z
    linear_combination -z
  exact post _ _ (by omega) (by omega)

/-- The regular/off-off part of the symbolic lower grade follows from
the actual base and active lower package, without a fresh normalization. -/
theorem lower_raw_off_off [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N s X Y) (four : 4 * d ≤ n)
    (as : a < s) (sd : s < d)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + s - 1 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    {x q : ℕ} (sum : x + q = n + s) (ox : ¬d ∣ x) (oq : ¬d ∣ q) : Y x q = 0 := by
  have := L.a_pos
  have := L.a_lt
  have base := lower_raw_base L.toSiteArrays four as sd rowbelow post
  by_cases xd : x < d
  · exact rowbelow x q xd
  have xgt : d < x := by
    have : x ≠ d := fun h => ox (h ▸ dvd_rfl)
    omega
  by_cases qd : q < d
  · rw [L.Y_skew, rowbelow q x qd, neg_zero]
  have qgt : d < q := by
    have : q ≠ d := fun h => oq (h ▸ dvd_rfl)
    omega
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.d_n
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
  have out := L.regular_vanish (by omega) cycle sample base
    (i := n + a - q) (by omega) (by omega) (by omega) r1 r2
  unfold lift zEntry at out
  rwa [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - (n + a - (n + a - q) : ℕ)).toNat = x by omega,
    show n + a - (n + a - q) = q by omega] at out

 
/-- One symbolic lower-grade step on the actual current pair: choose a fresh
common postcomposition, retain the earlier physical rows and pulse, and
prove the current cap support and regular step. -/
theorem lower_raw_normalized_support [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N s X Y) (four : 4 * d ≤ n)
    (as : a < s) (sd : s < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + s - 1 → Y x q = 0)
    (prior : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    ∃ θ : HField,
      substXY (shift θ s) Y (n - d) (d + s) = 0 ∧
      (∀ x q, x + q = n + s → substXY (shift θ s) Y x q ≠ 0 → x = d ∨ q = d) ∧
      (∀ j, ¬d ∣ n + a - j → ¬d ∣ j + s → j + d + s ≤ n + a →
        substXY (shift θ s) X (n + a - j) (j + s) =
          substXY (shift θ s) X (n + a - (j + d)) (j + d + s)) ∧
      (∀ x q, x < d → substXY (shift θ s) Y x q = 0) ∧
      (∀ x q, d < x → x ≤ d + s - 1 → substXY (shift θ s) Y x q = 0) ∧
      (∀ i j, i + j < n + s →
        substXY (shift θ s) X i j = X i j ∧ substXY (shift θ s) Y i j = Y i j) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ s) X u v = profile (-(u : ℤ)) := by
  have := L.a_pos
  have := L.a_lt
  have s0 : 0 < s := by omega
  have p0 : Y (n - d) d ≠ 0 := by
    rw [L.Y_skew]
    exact neg_ne_zero.2 pivot
  obtain ⟨θ, anchor⟩ := lower_first_anchor (e := s - 1) four L.d_n (by omega)
    L.Y_below L.lead p0
  have hshift : s - 1 + 1 = s := by omega
  rw [hshift] at anchor
  have transport := lower_preserve_pulse Xbelow L.Y_below s0 as θ profile slice
  have low' := lower_preserve_low_rows rowbelow θ s
  have post0 : ∀ x q, d < x → x ≤ d + (s - 1) → Y x q = 0 :=
    fun x q dx bound => post x q dx (by omega)
  have post' := lower_preserve_post_prefix rowbelow (c := s - 1) (s := s)
    (by omega) post0 θ
  have L' := lower_active_transport L four as Xbelow θ
  have xlow : ∀ x q, x + q < n → substXY (shift θ s) X x q = 0 :=
    fun _ _ total => substXY_eq_zero Xbelow total
  have prior' : ∀ g, 0 < g → g < s → ∀ x q, x + q = n + g →
      substXY (shift θ s) Y x q ≠ 0 → x = d ∨ q = d := by
    intro g g0 gs x q total nz
    rw [(transport.1 x q (by omega)).2] at nz
    exact prior g g0 gs x q total nz
  have pivot' : substXY (shift θ s) Y d (n - d) ≠ 0 := by
    rwa [(transport.1 d (n - d) (by omega)).2]
  have disjoint' : ∀ x q, x + q = n → substXY (shift θ s) X x q ≠ 0 →
      substXY (shift θ s) Y x q = 0 := by
    intro x q total nz
    rw [(transport.1 x q (by omega)).1] at nz
    rw [(transport.1 x q (by omega)).2]
    exact disjoint x q total nz
  have sample' : ∀ i, 0 < i → i < n + a →
      substXY (shift θ s) X (n + a - i) i = F i := by
    intro i i0 iA
    rw [(transport.1 (n + a - i) i (by omega)).1]
    exact sample i i0 iA
  have post'' : ∀ x q, d < x → x ≤ d + s - 1 → substXY (shift θ s) Y x q = 0 := by
    intro x q dx bound
    exact post' x q dx (by omega)
  have base' := lower_raw_base L'.toSiteArrays four as sd low' post''
  have off' : ∀ x q, x + q = n + s → ¬d ∣ x → ¬d ∣ q →
      substXY (shift θ s) Y x q = 0 := fun _ _ total ox oq =>
    lower_raw_off_off L' four as sd low' post'' cycle sample' total ox oq
  have ah := lower_prior_anchor_history L'.toSiteArrays four sd prior'
  refine ⟨θ, anchor, ?_, ?_, low', post'', transport.1, transport.2⟩
  · intro x q total nz
    exact lower_raw_support L' four as sd xlow low' prior' pivot' disjoint' cycle sample'
      base' off' anchor total nz
  · intro j oj partner room
    exact lower_raw_regular_step L' four s0 pivot' disjoint' cycle sample' off' anchor ah
      oj partner room

 
/-- The actual `e+2` stage is normalized and has full cap support, using
only the proved `e+1` caps, promoted physical rows and leading grade-one
data. No support at `e+2` is assumed. -/
theorem lower_second_normalized_support [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n)
    (ae : a ≤ e) (ed : e + 2 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + (e + 1) → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (firstcap : ∀ x q, x + q = n + (e + 1) → Y x q ≠ 0 → x = d ∨ q = d)
    {M P : ℕ} {B : ℤ → HField} (grid : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (sampleB : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z)
    (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    ∃ θ : HField,
      substXY (shift θ (e + 2)) Y (n - d) (d + (e + 2)) = 0 ∧
      (∀ x q, x + q = n + (e + 2) →
        substXY (shift θ (e + 2)) Y x q ≠ 0 → x = d ∨ q = d) ∧
      (∀ j, ¬d ∣ n + a - j → ¬d ∣ j + (e + 2) → j + d + (e + 2) ≤ n + a →
        substXY (shift θ (e + 2)) X (n + a - j) (j + (e + 2)) =
          substXY (shift θ (e + 2)) X (n + a - (j + d)) (j + d + (e + 2))) ∧
      (∀ x q, x < d → substXY (shift θ (e + 2)) Y x q = 0) ∧
      (∀ x q, d < x → x ≤ d + (e + 1) → substXY (shift θ (e + 2)) Y x q = 0) ∧
      (∀ i j, i + j < n + (e + 2) →
        substXY (shift θ (e + 2)) X i j = X i j ∧
          substXY (shift θ (e + 2)) Y i j = Y i j) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ (e + 2)) X u v = profile (-(u : ℤ)) := by
  have := S.a_pos
  have L := lower_second_active_from_first S four ae (by omega) Xbelow lead band rowbelow
    pivot disjoint firstcap grid three pdiv pM sampleB odd periodB firstB active
  have prior : ∀ g, 0 < g → g < e + 2 → ∀ x q, x + q = n + g →
      Y x q ≠ 0 → x = d ∨ q = d := by
    intro g g0 gs x q total nz
    by_cases old : g ≤ e
    · exact absurd (band x q (by omega) (by omega)) nz
    · have eq : g = e + 1 := by omega
      subst g
      exact firstcap x q total nz
  have post0 : ∀ x q, d < x → x ≤ d + (e + 2) - 1 → Y x q = 0 := by
    intro x q dx bound
    exact post x q dx (by omega)
  obtain ⟨θ, norm, caps, step, low, rows, keep, pulse⟩ :=
    lower_raw_normalized_support L four (by omega) ed Xbelow rowbelow post0 prior pivot disjoint
      cycle sample profile slice
  refine ⟨θ, norm, caps, step, low, ?_, keep, pulse⟩
  intro x q dx bound
  exact rows x q dx (by omega)

 
/-- Actual two-matrix `e+2` stage: the second common change gives full
cap support and the regular step, then the physical two powers promote the
whole post rows through `d+e+2`. -/
theorem physical_second_lower_mixed {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (span_eq : N = n + e) (ae : a ≤ e) (ed : e + 2 < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (rowbelow : ∀ x q, x < d → substXY Ψ (ent h.xM) x q = 0)
    (post : ∀ x q, d < x → x ≤ d + (e + 1) → substXY Ψ (ent h.xM) x q = 0)
    (firstnorm : substXY Ψ (ent h.xM) (n - d) (d + (e + 1)) = 0)
    (firstcap : ∀ x q, x + q = n + (e + 1) → substXY Ψ (ent h.xM) x q ≠ 0 →
      x = d ∨ q = d)
    (sampleB : ∀ i ≤ M, B i = zEntry (substXY Ψ (ent h.xM)) (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z)
    (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, substXY Ψ (ent h.turn.xM) (n - i * d) (i * d) ≠ 0 → P ∣ i)
    (disjoint : ∀ i j, i + j = n → substXY Ψ (ent h.turn.xM) i j ≠ 0 →
      substXY Ψ (ent h.xM) i j = 0)
    (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → substXY Ψ (ent h.turn.xM) (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
      substXY Ψ (ent h.turn.xM) u v = profile (-(u : ℤ))) :
    ∃ θ : HField, ∃ Φ : PowerSeries HField,
      PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      (∀ (Z : ℕ → ℕ → HField) i j,
        substXY Φ Z i j = substXY (shift θ (e + 2)) (substXY Ψ Z) i j) ∧
      (∀ i j, i + j < n + (e + 2) →
        substXY Φ (ent h.turn.xM) i j = substXY Ψ (ent h.turn.xM) i j ∧
          substXY Φ (ent h.xM) i j = substXY Ψ (ent h.xM) i j) ∧
      substXY Φ (ent h.xM) (n - d) (d + (e + 2)) = 0 ∧
      (∀ x q, x + q = n + (e + 2) → substXY Φ (ent h.xM) x q ≠ 0 →
        x = d ∨ q = d) ∧
      (∀ j, ¬d ∣ n + a - j → ¬d ∣ j + (e + 2) → j + d + (e + 2) ≤ n + a →
        substXY Φ (ent h.turn.xM) (n + a - j) (j + (e + 2)) =
          substXY Φ (ent h.turn.xM) (n + a - (j + d)) (j + d + (e + 2))) ∧
      (∀ l, 0 < l → l ≤ e + 2 → ∀ j, ent h.xM (d + l) j = 0) ∧
      (∀ x j, d < x → x ≤ d + (e + 2) → substXY Φ (ent h.xM) x j = 0) ∧
      (∀ x q, d < x → x + a ≤ d + (e + 3) → x + q = n + (e + 3) →
        substXY Φ (ent h.xM) x q = 0) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY Φ (ent h.turn.xM) u v = profile (-(u : ℤ)) := by
  have := S.a_pos
  have rawX : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j ij =>
    belowX i j (by omega) (by omega) ij
  have loX : ∀ i j, i + j < n → substXY Ψ (ent h.turn.xM) i j = 0 :=
    fun _ _ total => substXY_eq_zero rawX total
  have skewY := substXY_skew Ψ (ent h.xM) h.ent_skew
  have samp1 := sampleB 1 (by omega)
  have pivot1 : substXY Ψ (ent h.xM) (n - d) d ≠ 0 := by
    intro z
    simp only [Nat.one_mul, Int.natCast_one] at samp1
    unfold zEntry at samp1
    simp only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] at samp1
    rw [z] at samp1
    exact firstB samp1
  have pivot2 : substXY Ψ (ent h.xM) d (n - d) ≠ 0 := by
    rw [skewY]
    exact neg_ne_zero.2 pivot1
  have sampleB' : ∀ i ≤ M, B i = substXY Ψ (ent h.xM) (n - i * d) (i * d) := by
    intro i hi
    have val := sampleB i hi
    unfold zEntry at val
    simpa only [Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast] using val
  obtain ⟨A, dA, An, activeA⟩ :=
    lower_repeated_interior skewY nM three pdiv pM sampleB' periodB firstB
  obtain ⟨θ, norm2, caps2, step2, low', post', keep, pulse⟩ :=
    lower_second_normalized_support S four ae ed loX grid band rowbelow post pivot2 disjoint
      firstcap nM three pdiv pM sampleB odd periodB firstB active cycle sample profile slice
  obtain ⟨Φ, Φ0, Φ1, comp⟩ := lower_first_composite (e := e + 1) zero one θ
  have gridΦ : ∀ i j, i + j = n → substXY Φ (ent h.xM) i j ≠ 0 → d ∣ i := by
    intro i j total nz
    rw [comp] at nz
    rw [(keep i j (by omega)).2] at nz
    exact grid i j total nz
  have bandΦ : ∀ i j, n < i + j → i + j ≤ n + e → substXY Φ (ent h.xM) i j = 0 := by
    intro i j lo hi
    rw [comp, (keep i j (by omega)).2]
    exact band i j lo hi
  have pivotΦ : substXY Φ (ent h.xM) d (n - d) ≠ 0 := by
    rw [comp, (keep d (n - d) (by omega)).2]
    exact pivot2
  have activeΦ : substXY Φ (ent h.xM) A (n - A) ≠ 0 := by
    rw [comp, (keep A (n - A) (by omega)).2]
    exact activeA
  have normΦ : ∀ u, e < u → u ≤ e + 2 →
      substXY Φ (ent h.xM) (n - d) (d + u) = 0 := by
    intro u ue uc
    rcases (show u = e + 1 ∨ u = e + 2 by omega) with old | current
    · subst u
      rw [comp, (keep (n - d) (d + (e + 1)) (by omega)).2]
      exact firstnorm
    · subst u
      rw [comp]
      exact norm2
  have capsΦ : ∀ u, e < u → u ≤ e + 2 → ∀ x q, x + q = n + u →
      substXY Φ (ent h.xM) x q ≠ 0 → x = d ∨ q = d := by
    intro u ue uc x q total nz
    rcases (show u = e + 1 ∨ u = e + 2 by omega) with old | current
    · subst u
      rw [comp, (keep x q (by omega)).2] at nz
      exact firstcap x q total nz
    · subst u
      rw [comp] at nz
      exact caps2 x q total nz
  have rows := lower_physical_rows_of_caps h Φ0 Φ1 span_eq (by omega) (by omega) ed S.d_n
    (by omega) belowY gridΦ bandΦ pivotΦ agree ne dA An activeΦ normΦ capsΦ
  refine ⟨θ, Φ, Φ0, Φ1, ?_, ?_, ?_, ?_, ?_, rows.1, rows.2, ?_, ?_⟩
  · intro Z i j
    simpa [Nat.add_assoc] using comp Z i j
  · intro i j total
    simpa [Nat.add_assoc, comp] using keep i j total
  · rw [comp]
    exact norm2
  · intro x q total nz
    rw [comp] at nz
    exact caps2 x q total nz
  · intro j oj partner room
    simpa [Nat.add_assoc, comp] using step2 j oj partner room
  · intro x q dx bound total
    apply rows.2 x q dx
    omega
  · intro u v u0 v0 total
    rw [comp]
    exact pulse u v u0 v0 total

 
end SkewExistenceAyb.FirstGrid
