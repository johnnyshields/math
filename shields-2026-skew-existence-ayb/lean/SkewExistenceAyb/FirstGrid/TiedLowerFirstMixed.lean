/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.TiedLowerPhysical

/-!
# First lower mixed grade (`subsec:first-grid`)

The first unsettled grade is tested on actual fitted cubic triples, without
future tied normalization or post-row fields.
-/

namespace SkewExistenceAyb.FirstGrid

open SkewExistenceAyb.Offsets
open SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Classification Finset Function
open PowerSeries (coeff)

variable {d n a e N : ℕ} {X Y : ℕ → ℕ → HField}

/-- The actual old-active triple `(I,n,n+e+1-I)` at total `2n+e+1`.
Every positive comparison grade it reads is inside the original zero band;
the leading grid leg vanishes by actual disjointness. -/
theorem lower_first_old_active [NeZero d]
    (S : SiteArrays d n a N X Y) (_four : 4 * d ≤ n)
    (ae : a ≤ e) (ed : e + 1 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    {I : ℕ} (dI : d ∣ I) (dle : d ≤ I) (In : I < n)
    (active : X I (n - I) ≠ 0) : Y I (n + (e + 1) - I) = 0 := by
  have := S.a_pos
  have := S.a_lt
  have := S.fit
  set h := e + 1 with hh
  set z := n + h - I with hz
  set t := h - a with ht
  have oz : ¬d ∣ z := by
    intro dz
    have dh : d ∣ h := by
      have v := dvd_add dz dI
      have v' : d ∣ n + h := by rwa [show z + I = n + h by omega] at v
      exact (Nat.dvd_add_right S.d_n).1 v'
    have := Nat.le_of_dvd (by omega : 0 < h) dh
    omega
  have zA : z ≤ n + a := by omega
  have sum : I + n + z = n + (n + a) + t := by omega
  have eq := S.sites (s := t) (u := I) (v := n) (w := z)
    (by omega) (by omega) zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have positive : ∀ g y, 0 < g → g ≤ t → lift Y n g y = 0 := by
    intro g y g0 gt
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [Int.toNat_natCast]
    exact band _ _ (by omega) (by omega)
  have gI : lift Y n 0 I = 0 := by
    rw [entry 0 I (by omega), Nat.add_zero, S.Y_skew,
      disjoint I (n - I) (by omega) active, neg_zero]
  have gn : lift Y n 0 n = 0 := by
    rw [entry 0 n (by omega), Nat.add_zero, Nat.sub_self]
    exact rowbelow 0 n (by omega)
  have gz : lift Y n 0 z = 0 := by
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [Int.toNat_natCast]
    by_contra nz
    have first := lead _ _ (by omega) nz
    have dz : d ∣ z := by
      have h := Nat.dvd_sub S.d_n first
      rwa [show n - ((n : ℤ) + (0 : ℕ) - z).toNat = z by omega] at h
    exact oz dz
  have terms : ∀ g ≤ t,
      lift Y n g I * (X n (n + a + t - g - n) + X z (n + a + t - g - z)) +
      lift Y n g n * (X I (n + a + t - g - I) + X z (n + a + t - g - z)) +
      lift Y n g z * (X I (n + a + t - g - I) + X n (n + a + t - g - n)) = 0 := by
    intro g gt
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · simp only [gI, gn, gz, zero_mul, add_zero]
    · simp only [positive g I g0 gt, positive g n g0 gt, positive g z g0 gt,
        zero_mul, add_zero]
  rw [sum_eq_zero (fun g hg => terms g (by have := mem_range.1 hg; omega)), zero_add] at eq
  have oldz : SiteArrays.oldLeg X Y n a z I n = 0 := S.old_off oz _
  have oldn : SiteArrays.oldLeg X Y n a n z I = 0 := by
    unfold SiteArrays.oldLeg
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X n p = 0
    · rw [c, zero_mul]
    exfalso
    have dp := (S.X_old n p (by omega) c).2
    have p0 := Nat.eq_zero_of_dvd_of_lt dp (by omega : p < d)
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
        rw [Int.toNat_natCast, show ((z : ℤ) - (n - I : ℕ)).toNat = h by omega]
        exact rowbelow h n (by omega)
      rw [z1, z2, add_zero]
    · intro p hp pne
      have := mem_range.1 hp
      by_cases c : X I p = 0
      · rw [c, zero_mul]
      exfalso
      have dp := (S.X_old I p (by omega) c).2
      have np : n ≤ I + p := by
        by_contra b
        exact c (Xbelow _ _ (by omega))
      have q := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub dp (Nat.dvd_sub S.d_n dI))
        (by omega : p - (n - I) < d)
      omega
    · exact fun c => absurd (mem_range.2 (by omega)) c
  rw [oldI, oldn, oldz, add_zero, add_zero] at eq
  exact (mul_eq_zero.1 eq).resolve_left active

/-- The first actual anchor probe supplies the regular step without
assuming `TiedData` or any later normalization or post fields. -/
theorem lower_first_regular_step [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N (e + 1) X Y) (four : 4 * d ≤ n)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (offoff : ∀ x q, x + q = n + (e + 1) → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + (e + 1)) = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + (e + 1))
    (room : j + d + (e + 1) ≤ n + a) :
    X (n + a - j) (j + (e + 1)) =
      X (n + a - (j + d)) (j + d + (e + 1)) := by
  have := L.a_pos
  have := L.a_lt
  have := L.fit
  set s := e + 1 with hs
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
  have positive : ∀ g y, 0 < g → g < s → lift Y n g y = 0 := by
    intro g y g0 gs
    unfold lift zEntry
    split_ifs with c
    swap
    · rfl
    rw [Int.toNat_natCast]
    exact band _ _ (by omega) (by dsimp [s] at gs; omega)
  rw [oldu, oldp v w u oj, oldp w u v ow, add_zero, add_zero, add_zero, sum_range_succ',
    sum_eq_zero (fun g hg => ?_), zero_add] at eq
  swap
  · have := mem_range.1 hg
    rcases (show g + 1 ≤ s by omega).lt_or_eq with c | c
    · simp only [positive (g + 1) u (by omega) c, positive (g + 1) v (by omega) c,
        positive (g + 1) w (by omega) c, zero_mul, add_zero]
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

 
/-- Every old-inactive interior grid site beyond the cap vanishes at the
first lower grade, using the actual anchor slide and zero-band history. -/
theorem lower_first_inactive_grid [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N (e + 1) X Y) (four : 4 * d ≤ n)
    (ae : a ≤ e) (ed : e + 1 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((e + 1 : ℕ) : ZMod d) →
      lift Y n (e + 1) (n + a - i) = 0)
    (offoff : ∀ x q, x + q = n + (e + 1) → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + (e + 1)) = 0)
    {I : ℕ} (dI : d ∣ I) (Id : d < I) (In : I < n)
    (old : X I (n - I) = 0) : Y I (n + (e + 1) - I) = 0 := by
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
  have off_s : ((e + 1 : ℕ) : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ed
  have nontriv : ((e + 1 : ℕ) : ZMod d) ≠ a := by
    intro h
    have z : (((e + 1) - a : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_sub (by omega), h, sub_self]
    have div := (ZMod.natCast_eq_zero_iff _ _).1 z
    have := Nat.le_of_dvd (by omega : 0 < (e + 1) - a) div
    omega
  have regular : ∀ i : ℕ, 0 < i → i + (e + 1) < n + 2 * a → i ≤ n + a →
      (i : ZMod d) ≠ a → (i : ZMod d) ≠ a - ((e + 1 : ℕ) : ZMod d) →
      lift Y n (e + 1) (n + a - i) = 0 := by
    intro i i0 room iA r1 r2
    exact L.regular_vanish (by omega) cycle sample base i0 room iA r1 r2
  have out := L.grid_vanish (by omega) Xbelow cycle sample off_s (Or.inl nontriv)
    regular dI (by omega) (by omega) old (by
      intro g g0 gs v w ov ow vA wA sum
      unfold lift zEntry
      split_ifs with c
      swap
      · rw [zero_mul]
      rw [Int.toNat_natCast, band _ _ (by omega) (by omega), zero_mul]) (by
      intro j j0 jd r1 r2
      have jA : j ≤ n + a := by omega
      have oj : ¬d ∣ n + a - j := fun c => by
        have h := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_sub jA, Nat.cast_add, n0, zero_add, sub_eq_zero] at h
        exact r1 h.symm
      have opart : ¬d ∣ j + (e + 1) := fun c => by
        have h := (ZMod.natCast_eq_zero_iff _ _).2 c
        rw [Nat.cast_add] at h
        exact r2 (by linear_combination h)
      obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub L.d_n dI
      rw [Nat.mul_comm d m] at hm
      have it := iterate_step (h := e + 1)
        (fun j => lower_first_regular_step L four band pivot disjoint cycle sample offoff norm
          (j := j)) m j oj opart (by omega)
      rwa [show n + a - (j + m * d) = I + a - j by omega,
        show j + m * d + (e + 1) = n + (e + 1) + j - I by omega] at it)
  unfold lift zEntry at out
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + (e + 1 : ℕ) - I).toNat = n + (e + 1) - I by omega] at out
  rw [L.Y_skew, out, neg_zero]

 
/-- Full cap support at the first unsettled lower grade, from the actual
normalized anchor and regular base, with no future lower-stage fields. -/
theorem lower_first_support [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N (e + 1) X Y) (four : 4 * d ≤ n)
    (ae : a ≤ e) (ed : e + 1 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (base : ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((e + 1 : ℕ) : ZMod d) →
      lift Y n (e + 1) (n + a - i) = 0)
    (offoff : ∀ x q, x + q = n + (e + 1) → ¬d ∣ x → ¬d ∣ q → Y x q = 0)
    (norm : Y (n - d) (d + (e + 1)) = 0)
    {x q : ℕ} (sum : x + q = n + (e + 1)) (ne : Y x q ≠ 0) :
    x = d ∨ q = d := by
  have := L.a_pos
  have := L.a_lt
  have gridzero : ∀ I, d ∣ I → I ≠ d → I ≤ n + (e + 1) →
      Y I (n + (e + 1) - I) = 0 := by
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
      rw [show n + (e + 1) - n = e + 1 by omega, L.Y_skew,
        rowbelow (e + 1) n ed, neg_zero]
    have Il : I < n := by omega
    by_cases active : X I (n - I) = 0
    · exact lower_first_inactive_grid L four ae ed Xbelow band pivot disjoint cycle sample base
        offoff norm dI (by omega) Il active
    · exact lower_first_old_active L.toSiteArrays four ae ed Xbelow L.lead band rowbelow disjoint
        dI dI' Il active
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · apply ne
    have h := gridzero x dx none.1 (by omega)
    rwa [show n + (e + 1) - x = q by omega] at h
  by_cases dq : d ∣ q
  · apply ne
    have h := gridzero q dq none.2 (by omega)
    rw [show n + (e + 1) - q = x by omega] at h
    rw [L.Y_skew, h, neg_zero]
  exact ne (offoff x q sum dx dq)

 
/-- One genuine common postcomposition proves first-grade cap support and
the regular step on the same changed pair, while retaining the true rows,
earlier coefficients and proper pulse. -/
theorem lower_first_normalized_support [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (ae : a ≤ e)
    (ed : e + 1 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + e → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (profile : ℤ → HField)
    (slice : ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a → X u v = profile (-(u : ℤ))) :
    ∃ θ : HField,
      substXY (shift θ (e + 1)) Y (n - d) (d + (e + 1)) = 0 ∧
      (∀ x q, x + q = n + (e + 1) → substXY (shift θ (e + 1)) Y x q ≠ 0 →
        x = d ∨ q = d) ∧
      (∀ j, ¬d ∣ n + a - j → ¬d ∣ j + (e + 1) → j + d + (e + 1) ≤ n + a →
        substXY (shift θ (e + 1)) X (n + a - j) (j + (e + 1)) =
          substXY (shift θ (e + 1)) X (n + a - (j + d)) (j + d + (e + 1))) ∧
      (∀ x q, x < d → substXY (shift θ (e + 1)) Y x q = 0) ∧
      (∀ x q, d < x → x ≤ d + e → substXY (shift θ (e + 1)) Y x q = 0) ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY (shift θ (e + 1)) X i j = X i j ∧
        substXY (shift θ (e + 1)) Y i j = Y i j) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY (shift θ (e + 1)) X u v = profile (-(u : ℤ)) := by
  have := S.a_pos
  have pivot' : Y (n - d) d ≠ 0 := by
    rw [S.Y_skew]
    exact neg_ne_zero.2 pivot
  obtain ⟨θ, norm, keep, rows, pulse⟩ :=
    lower_first_stage four S.d_n ae ed Xbelow S.Y_below lead pivot' rowbelow post profile slice
  have L := lower_first_active S ae Xbelow lead band θ
  have base := lower_first_base S four ae ed rowbelow post θ
  have off : ∀ x q, x + q = n + (e + 1) → ¬d ∣ x → ¬d ∣ q →
      substXY (shift θ (e + 1)) Y x q = 0 := fun _ _ total ox oq =>
    lower_first_off_off S four ae ed Xbelow lead band rowbelow post cycle sample θ total ox oq
  have xlow : ∀ x q, x + q < n → substXY (shift θ (e + 1)) X x q = 0 :=
    fun _ _ total => substXY_eq_zero Xbelow total
  have band' : ∀ x q, n < x + q → x + q ≤ n + e →
      substXY (shift θ (e + 1)) Y x q = 0 := by
    intro x q lo hi
    rw [(keep x q (by omega)).2]
    exact band x q lo hi
  have pivot'' : substXY (shift θ (e + 1)) Y d (n - d) ≠ 0 := by
    rwa [(keep d (n - d) (by omega)).2]
  have disjoint' : ∀ x q, x + q = n → substXY (shift θ (e + 1)) X x q ≠ 0 →
      substXY (shift θ (e + 1)) Y x q = 0 := by
    intro x q total nz
    rw [(keep x q (by omega)).1] at nz
    rw [(keep x q (by omega)).2]
    exact disjoint x q total nz
  have sample' : ∀ i, 0 < i → i < n + a →
      substXY (shift θ (e + 1)) X (n + a - i) i = F i := by
    intro i i0 iA
    rw [(keep (n + a - i) i (by omega)).1]
    exact sample i i0 iA
  refine ⟨θ, norm, ?_, ?_, lower_preserve_low_rows rowbelow θ (e + 1), rows, keep, pulse⟩
  · intro x q total nz
    exact lower_first_support L four ae ed xlow band'
      (lower_preserve_low_rows rowbelow θ (e + 1)) pivot'' disjoint' cycle sample' base off norm
      total nz
  · intro j oj partner room
    exact lower_first_regular_step L four band' pivot'' disjoint' cycle sample' off norm
      oj partner room

 
/-- The first common change composes with the original actual substitution
to one normalized series on both physical matrices. -/
theorem lower_first_composite
    {Ψ : PowerSeries HField} (zero : PowerSeries.constantCoeff Ψ = 0)
    (one : coeff 1 Ψ = 1) (θ : HField) :
    ∃ Φ : PowerSeries HField, PowerSeries.constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧
      ∀ (M : ℕ → ℕ → HField) i j,
        substXY Φ M i j = substXY (shift θ (e + 1)) (substXY Ψ M) i j := by
  have s0 := constantCoeff_shift θ (e + 1)
  have val : ∀ i a, powC (PowerSeries.subst (shift θ (e + 1)) Ψ) i a =
      ∑ p ∈ range (i + 1), powC (shift θ (e + 1)) i p * powC Ψ p a := powC_subst s0
  refine ⟨PowerSeries.subst (shift θ (e + 1)) Ψ, ?_, ?_, ?_⟩
  · have h := val 0 1
    rw [sum_range_one, show powC Ψ 0 1 = 0 from powC_of_lt zero (by omega), mul_zero] at h
    rwa [powC, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  · have h := val 1 1
    rw [sum_range_succ, sum_range_one, show powC Ψ 0 1 = 0 from powC_of_lt zero (by omega),
      mul_zero, zero_add, powC_self s0 (coeff_one_shift θ (by omega)), one_mul] at h
    simp only [powC, pow_one] at h
    rw [h, one]
  · intro M i j
    exact (substXY_comp s0 zero M i j).symm

 
/-- The just-proved first cap support supplies the actual principal square
for the next physical two-power step. No support at a later grade is used. -/
theorem lower_next_physical_rows {F₀ G₀ : Diagram} {N n d e A : ℕ}
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (span_eq : N = n + e) (e0 : 0 < e) (ed : e + 1 < d) (dn : d ∣ n)
    (double : 2 * d + 1 ≤ n)
    (below : VanishesBelow (ent h.xM) N n)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (pivot : substXY Ψ (ent h.xM) d (n - d) ≠ 0)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (dA : d < A) (An : A < n - d)
    (activeA : substXY Ψ (ent h.xM) A (n - A) ≠ 0)
    (first_norm : substXY Ψ (ent h.xM) (n - d) (d + (e + 1)) = 0)
    (first_cap : ∀ x q, x + q = n + (e + 1) →
      substXY Ψ (ent h.xM) x q ≠ 0 → x = d ∨ q = d) :
    (∀ l, 0 < l → l ≤ e + 1 → ∀ j, ent h.xM (d + l) j = 0) ∧
      ∀ x j, d < x → x ≤ d + (e + 1) → substXY Ψ (ent h.xM) x j = 0 := by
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
      · exact substXY_eq_zero bz lt
      · exact band i j gt (by omega)
  have active : ent h.xM d (n - d) ≠ 0 := by
    rwa [diag d (n - d) (by omega)] at pivot
  have least : ∀ i < d, ent h.xM i (n - i) = 0 := fun i id =>
    OneShort.rows_below_lag h (by omega) agree id _
  have period : ∀ i ≤ n, ent h.xM i (n - i) ≠ 0 → d ∣ i := by
    intro i in' nz
    exact grid i (n - i) (by omega) (by rwa [diag i (n - i) (by omega)])
  have square : ∀ i j, i + d ≤ n → j + d ≤ n → n < i + j → i + j ≤ n + (e + 1) →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j id jd lo hi
    by_cases old : i + j ≤ n + e
    · exact band i j lo old
    by_contra nz
    rcases first_cap i j (by omega) nz with cap | cap <;> omega
  have actualA : ent h.xM A (n - A) ≠ 0 := by
    rwa [diag A (n - A) (by omega)] at activeA
  have norm : ∀ u, 0 < u → u ≤ e + 1 → substXY Ψ (ent h.xM) (n - d) (d + u) = 0 := by
    intro u u0 ue
    by_cases old : u ≤ e
    · exact band _ _ (by omega) (by omega)
    · have eq : u = e + 1 := by omega
      simpa [eq] using first_norm
  exact natural_post_rows h zero one span_eq e0 (by omega) dn double below lead active least period
    agree ne ed square dA An actualA norm

 
/-- Reusable physical row promotion at any settled cutoff `c<d`.
Only the already proved cap and normalization grades through `c` are read;
no later support is assumed. -/
theorem lower_physical_rows_of_caps {F₀ G₀ : Diagram} {N n d e c A : ℕ}
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (span_eq : N = n + e) (e0 : 0 < e) (ec : e ≤ c) (cd : c < d) (dn : d ∣ n)
    (double : 2 * d + 1 ≤ n)
    (below : VanishesBelow (ent h.xM) N n)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (pivot : substXY Ψ (ent h.xM) d (n - d) ≠ 0)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (dA : d < A) (An : A < n - d)
    (activeA : substXY Ψ (ent h.xM) A (n - A) ≠ 0)
    (norm : ∀ u, e < u → u ≤ c → substXY Ψ (ent h.xM) (n - d) (d + u) = 0)
    (caps : ∀ u, e < u → u ≤ c → ∀ x q, x + q = n + u →
      substXY Ψ (ent h.xM) x q ≠ 0 → x = d ∨ q = d) :
    (∀ l, 0 < l → l ≤ c → ∀ j, ent h.xM (d + l) j = 0) ∧
      ∀ x j, d < x → x ≤ d + c → substXY Ψ (ent h.xM) x j = 0 := by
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
      · exact substXY_eq_zero bz lt
      · exact band i j gt (by omega)
  have active : ent h.xM d (n - d) ≠ 0 := by
    rwa [diag d (n - d) (by omega)] at pivot
  have least : ∀ i < d, ent h.xM i (n - i) = 0 := fun i id =>
    OneShort.rows_below_lag h (by omega) agree id _
  have period : ∀ i ≤ n, ent h.xM i (n - i) ≠ 0 → d ∣ i := by
    intro i in' nz
    exact grid i (n - i) (by omega) (by rwa [diag i (n - i) (by omega)])
  have square : ∀ i j, i + d ≤ n → j + d ≤ n → n < i + j → i + j ≤ n + c →
      substXY Ψ (ent h.xM) i j = 0 := by
    intro i j id jd lo hi
    by_cases old : i + j ≤ n + e
    · exact band i j lo old
    by_contra nz
    rcases caps (i + j - n) (by omega) (by omega) i j (by omega) nz with cap | cap <;> omega
  have actualA : ent h.xM A (n - A) ≠ 0 := by
    rwa [diag A (n - A) (by omega)] at activeA
  have allnorm : ∀ u, 0 < u → u ≤ c → substXY Ψ (ent h.xM) (n - d) (d + u) = 0 := by
    intro u u0 uc
    by_cases old : u ≤ e
    · exact band _ _ (by omega) (by omega)
    · exact norm u (by omega) uc
  exact natural_post_rows h zero one span_eq e0 (by omega) dn double below lead active least period
    agree ne cd square dA An actualA allnorm

 
/-- The next grade's needed regular grade-one shift follows directly from
the original zero band, the true pivot, and leading disjointness. -/
theorem lower_first_grade_one_regular [NeZero d]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (ae : a ≤ e)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    {j : ℕ} (oj : ¬d ∣ n + a - j) (partner : ¬d ∣ j + 1)
    (room : j + d + 1 ≤ n + a) :
    X (n + a - j) (j + 1) = X (n + a - (j + d)) (j + d + 1) := by
  have := S.a_pos
  have := S.a_lt
  have anchor : X (n - d) d = 0 := by
    by_contra nz
    have y := disjoint (n - d) d (by omega) nz
    have p : Y (n - d) d ≠ 0 := by
      rw [S.Y_skew]
      exact neg_ne_zero.2 pivot
    exact p y
  exact S.early_small_step lead (fun _ _ lo hi => band _ _ lo (by omega))
    (rowbelow 0 n (by omega)) pivot anchor room (Or.inl oj) partner

/-- The singular grade-one grid list needed at the next lower grade is
also produced from the just-proved first caps and the actual leading
profile, including its final fitted grid station. -/
theorem lower_first_grade_one_singular [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (ae : a ≤ e) (ed : e + 1 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (firstcap : ∀ x q, x + q = n + (e + 1) → Y x q ≠ 0 → x = d ∨ q = d)
    {M P : ℕ} {B : ℤ → HField} (grid : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (sampleB : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z)
    (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i)
    {i : ℕ} (iM : i < M) :
    X (n - i * d) (a + i * d + 1) = X n (a + 1) := by
  have := S.a_pos
  have off : ¬d ∣ a + 1 := by
    intro div
    have := Nat.le_of_dvd (by omega : 0 < a + 1) div
    omega
  have T : SiteArrays.TiedArrays d n a 1 N X Y := by
    refine ⟨S, (by omega), off, Xbelow, lead, ?_, ?_⟩
    · intro x y g g0 g1 total nz
      exact absurd (band x y (by omega) (by omega)) nz
    · intro x y total nz
      by_cases old : a + 1 ≤ e
      · exact absurd (band x y (by omega) (by omega)) nz
      · have h : a + 1 = e + 1 := by omega
        exact firstcap x y (by omega) nz
  exact SiteArrays.tied_singular T grid three pdiv pM sampleB odd periodB firstB active iM

 
/-- The first cap grade and its two proved grade-one reads construct the
entire active-lower contract for `e+2`. No support at `e+2` is assumed. -/
theorem lower_second_active_from_first [NeZero d] [NeZero (2 : HField)]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n)
    (ae : a ≤ e) (ed : e + 1 < d)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (pivot : Y d (n - d) ≠ 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (firstcap : ∀ x q, x + q = n + (e + 1) → Y x q ≠ 0 → x = d ∨ q = d)
    {M P : ℕ} {B : ℤ → HField} (grid : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (sampleB : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z)
    (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i) :
    ActiveLowerGrades d n a N (e + 2) X Y := by
  have := S.a_pos
  have := S.a_lt
  have grade : ∀ g v, 0 < g → g < e + 2 → lift Y n g v ≠ 0 → g = e + 1 := by
    intro g v g0 gs nz
    by_cases old : g ≤ e
    · unfold lift zEntry at nz
      split_ifs at nz with c
      swap
      · exact absurd rfl nz
      rw [Int.toNat_natCast] at nz
      exact absurd (band _ _ (by omega) (by omega)) nz
    · omega
  refine ⟨S, lead, ?_, ?_⟩
  · intro g v g0 gs off nz
    have ge := grade g v g0 gs nz
    unfold lift zEntry at nz
    split_ifs at nz with c
    swap
    · exact absurd rfl nz
    rw [Int.toNat_natCast] at nz
    obtain cap | cap := firstcap _ _ (by omega) nz
    · exact ⟨by omega, by omega⟩
    · exact absurd (cap ▸ dvd_rfl) off
  · intro g v g0 gs off nz u du uA ow
    have ge := grade g v g0 gs nz
    have rem : e + 2 - g = 1 := by omega
    rw [rem] at du ow ⊢
    by_cases ugrid : d ∣ u
    swap
    · have st := lower_first_grade_one_regular S four ae lead band rowbelow pivot disjoint
        (j := n + a - u)
        (by rwa [show n + a - (n + a - u) = u by omega])
        (by
          intro c
          refine ow ?_
          rw [show n + a + d + 1 - u = (n + a - u + 1) + d by omega]
          exact dvd_add c dvd_rfl)
        (by omega)
      rw [show n + a - (n + a - u) = u by omega,
        show n + a - (n + a - u + d) = u - d by omega] at st
      rw [show n + a + 1 - (u - d) = n + a - u + d + 1 by omega,
        show n + a + 1 - u = n + a - u + 1 by omega]
      exact st.symm
    have un : u ≤ n := by
      by_contra c
      have z := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub ugrid S.d_n) (by omega : u - n < d)
      omega
    obtain ⟨i, hi⟩ : d ∣ n - u := Nat.dvd_sub S.d_n ugrid
    rw [Nat.mul_comm] at hi
    have iM : i + 1 < M := by
      by_contra c
      have mul := Nat.mul_le_mul_right d (show M ≤ i + 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at mul
      omega
    have one := lower_first_grade_one_singular S ae ed Xbelow lead band firstcap
      grid three pdiv pM sampleB odd periodB firstB active (i := i) (by omega)
    have two := lower_first_grade_one_singular S ae ed Xbelow lead band firstcap
      grid three pdiv pM sampleB odd periodB firstB active (i := i + 1) iM
    rw [show n - i * d = u by omega,
      show a + i * d + 1 = n + a + 1 - u by omega] at one
    rw [Nat.add_mul, Nat.one_mul, show n - (i * d + d) = u - d by omega,
      show a + (i * d + d) + 1 = n + a + 1 - (u - d) by omega] at two
    rw [one, two]

 
/-- The newly produced real row through `d+e+1` gives the next lower
grade's complete regular base, leaving its singular residue excluded. -/
theorem lower_second_base [NeZero d]
    (S : SiteArrays d n a N X Y) (four : 4 * d ≤ n) (ae : a ≤ e)
    (_ed : e + 2 < d)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + (e + 1) → Y x q = 0) :
    ∀ i : ℕ, 0 < i → i ≤ d → (i : ZMod d) ≠ a →
      (i : ZMod d) ≠ a - ((e + 2 : ℕ) : ZMod d) →
      lift Y n (e + 2) (n + a - i) = 0 := by
  have := S.a_pos
  have := S.a_lt
  intro i i0 id ia ir
  have value : lift Y n (e + 2) (n + a - i) =
      Y (e + 2 + i - a) (n + a - i) := by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + (e + 2 : ℕ) - (n + a - i : ℕ)).toNat =
        e + 2 + i - a by omega]
  rw [value]
  by_cases low : e + 2 + i - a < d
  · exact rowbelow _ _ low
  have neq : e + 2 + i - a ≠ d := by
    intro h
    apply ir
    have eq : d + a = e + 2 + i := by omega
    have z := congrArg (Nat.cast : ℕ → ZMod d) eq
    push_cast at z
    rw [ZMod.natCast_self] at z
    push_cast
    linear_combination -z
  exact post _ _ (by omega) (by omega)

/-- The just-produced next active-lower contract and physical row prove
all next-grade off-off entries; no next-grade normalization is used. -/
theorem lower_second_off_off [NeZero d] [NeZero (2 : HField)]
    (L : ActiveLowerGrades d n a N (e + 2) X Y) (four : 4 * d ≤ n)
    (ae : a ≤ e) (ed : e + 2 < d)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x ≤ d + (e + 1) → Y x q = 0)
    {F : ZMod d → HField} (cycle : OddCycle F (a : ZMod d))
    (sample : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    {x q : ℕ} (sum : x + q = n + (e + 2)) (ox : ¬d ∣ x) (oq : ¬d ∣ q) :
    Y x q = 0 := by
  have := L.a_pos
  have := L.a_lt
  have base := lower_second_base L.toSiteArrays four ae ed rowbelow post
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
  have r2 : ((n + a - q : ℕ) : ZMod d) ≠ a - (e + 2 : ℕ) := by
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
    show ((n : ℤ) + (e + 2 : ℕ) - (n + a - (n + a - q) : ℕ)).toNat = x by omega,
    show n + a - (n + a - q) = q by omega] at out

 
/-- If the next cost is already `d`, the one proved lower grade and its
real promoted rows complete the lower `TiedData.norm` and `post` fields. -/
theorem one_grade_completes_tied {K : Type*} [Field K]
    {X Y : ℕ → ℕ → K} {F : ZMod d → K} {B : ℤ → K} {M P : ℕ}
    (S : SiteArrays d n a N X Y) (ae : a ≤ e) (last : e + 2 = d) (four : 4 * d ≤ n)
    (Xbelow : ∀ x q, x + q < n → X x q = 0)
    (lead : ∀ x q, x + q = n → Y x q ≠ 0 → d ∣ x)
    (grid : n = M * d) (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (rowbelow : ∀ x q, x < d → Y x q = 0)
    (post : ∀ x q, d < x → x < 2 * d → Y x q = 0)
    (band : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0)
    (firstnorm : Y (n - d) (d + (e + 1)) = 0)
    (disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0)
    (cycle : OddCycle F (a : ZMod d))
    (values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i)
    (sample : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ))
    (odd : ∀ z, B (-z) = -B z)
    (period : ∀ z, B (z + P) = B z) (first : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i) :
    TiedData d n a e N M P X Y F B := by
  have := S.a_pos
  refine ⟨S, ae, Xbelow, lead, grid, three, pdiv, pM, ?_, band, ?_, ?_,
    disjoint, cycle, values, sample, odd, period, first, active⟩
  · intro x q xd total
    exact rowbelow x q xd
  · intro h h0 hd
    by_cases old : h ≤ e
    · exact band _ _ (by omega) (by omega)
    · have eq : h = e + 1 := by omega
      simpa [eq] using firstnorm
  · intro h x q hd dx bound total
    apply post x q dx
    omega

 
/-- The actual first physical grade is fully settled on both commonly
changed matrices, and its cap proof supplies the real post rows needed at
the following grade. -/
theorem physical_first_lower_mixed {F₀ G₀ : Diagram} {N n d a e M P : ℕ}
    {F : ZMod d → HField} {B : ℤ → HField} [NeZero d] [NeZero (2 : HField)]
    (h : Coequal F₀ G₀ N) {Ψ : PowerSeries HField}
    (zero : PowerSeries.constantCoeff Ψ = 0) (one : coeff 1 Ψ = 1)
    (S : SiteArrays d n a N (substXY Ψ (ent h.turn.xM)) (substXY Ψ (ent h.xM)))
    (span_eq : N = n + e) (ae : a ≤ e) (ed : e + 1 < d)
    (four : 4 * d ≤ n) (nM : n = M * d)
    (three : 3 ≤ P) (pdiv : P ∣ M) (pM : P < M)
    (belowX : VanishesBelow (ent h.turn.xM) N n)
    (belowY : VanishesBelow (ent h.xM) N n)
    (agree : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (grid : ∀ i j, i + j = n → substXY Ψ (ent h.xM) i j ≠ 0 → d ∣ i)
    (band : ∀ i j, n < i + j → i + j ≤ n + e → substXY Ψ (ent h.xM) i j = 0)
    (sampleB : ∀ i ≤ M, B i = substXY Ψ (ent h.xM) (n - i * d) (i * d))
    (periodB : ∀ z, B (z + P) = B z) (firstB : B 1 ≠ 0)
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
        substXY Φ Z i j = substXY (shift θ (e + 1)) (substXY Ψ Z) i j) ∧
      (∀ i j, i + j < n + (e + 1) →
        substXY Φ (ent h.turn.xM) i j = substXY Ψ (ent h.turn.xM) i j ∧
          substXY Φ (ent h.xM) i j = substXY Ψ (ent h.xM) i j) ∧
      (∀ x q, x < d → substXY Φ (ent h.xM) x q = 0) ∧
      substXY Φ (ent h.xM) (n - d) (d + (e + 1)) = 0 ∧
      (∀ x q, x + q = n + (e + 1) → substXY Φ (ent h.xM) x q ≠ 0 →
        x = d ∨ q = d) ∧
      (∀ j, ¬d ∣ n + a - j → ¬d ∣ j + (e + 1) → j + d + (e + 1) ≤ n + a →
        substXY Φ (ent h.turn.xM) (n + a - j) (j + (e + 1)) =
          substXY Φ (ent h.turn.xM) (n + a - (j + d)) (j + d + (e + 1))) ∧
      (∀ l, 0 < l → l ≤ e + 1 → ∀ j, ent h.xM (d + l) j = 0) ∧
      (∀ x j, d < x → x ≤ d + (e + 1) → substXY Φ (ent h.xM) x j = 0) ∧
      (∀ x q, d < x → x + a ≤ d + (e + 2) → x + q = n + (e + 2) →
        substXY Φ (ent h.xM) x q = 0) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u + v = n + a →
        substXY Φ (ent h.turn.xM) u v = profile (-(u : ℤ)) := by
  have := S.a_pos
  have d0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have dn : d ∣ n := S.d_n
  have rawX : ∀ i j, i + j < n → ent h.turn.xM i j = 0 := fun i j ij =>
    belowX i j (by omega) (by omega) ij
  have loX : ∀ i j, i + j < n → substXY Ψ (ent h.turn.xM) i j = 0 :=
    fun _ _ total => substXY_eq_zero rawX total
  have rowbelow := lower_physical_rows_below h (d := d) (by omega) agree Ψ
  have skewY := substXY_skew Ψ (ent h.xM) h.ent_skew
  have samp1 := sampleB 1 (by omega)
  have pivot1 : substXY Ψ (ent h.xM) (n - d) d ≠ 0 := by
    intro z
    simp only [Nat.one_mul, Int.natCast_one] at samp1
    rw [z] at samp1
    exact firstB samp1
  have pivot2 : substXY Ψ (ent h.xM) d (n - d) ≠ 0 := by
    rw [skewY]
    exact neg_ne_zero.2 pivot1
  obtain ⟨A, dA, An, activeA⟩ :=
    lower_repeated_interior skewY nM three pdiv pM sampleB periodB firstB
  have oldrows := lower_first_physical_post h zero one span_eq (by omega) (by omega) dn
    (by omega) belowY grid band pivot2 agree ne dA An activeA
  obtain ⟨θ, norm, cap, step, low', post', keep, pulse⟩ :=
    lower_first_normalized_support S four ae ed loX grid band rowbelow oldrows.2 pivot2 disjoint
      cycle sample profile slice
  obtain ⟨Φ, Φ0, Φ1, comp⟩ := lower_first_composite (e := e) zero one θ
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
  have normΦ : substXY Φ (ent h.xM) (n - d) (d + (e + 1)) = 0 := by
    rw [comp]
    exact norm
  have capΦ : ∀ x q, x + q = n + (e + 1) → substXY Φ (ent h.xM) x q ≠ 0 →
      x = d ∨ q = d := by
    intro x q total nz
    rw [comp] at nz
    exact cap x q total nz
  have newrows := lower_next_physical_rows h Φ0 Φ1 span_eq (by omega) ed dn (by omega)
    belowY gridΦ bandΦ pivotΦ agree ne dA An activeΦ normΦ capΦ
  refine ⟨θ, Φ, Φ0, Φ1, comp, ?_, ?_, normΦ, capΦ, ?_, newrows.1, newrows.2, ?_, ?_⟩
  · intro i j total
    simpa only [comp] using keep i j total
  · intro x q xd
    rw [comp]
    exact low' x q xd
  · intro j oj partner room
    simp only [comp]
    exact step j oj partner room
  · intro x q dx bound total
    apply newrows.2 x q dx
    have := S.a_pos
    omega
  · intro u v u0 v0 total
    rw [comp]
    exact pulse u v u0 v0 total

 
end SkewExistenceAyb.FirstGrid
