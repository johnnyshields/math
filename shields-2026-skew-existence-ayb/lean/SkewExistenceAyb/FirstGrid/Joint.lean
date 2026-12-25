/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.Vanishing

/-!
# The joint induction on the grade at equal totals (`subsec:tied-first`)

Below the step `d`, three statements are proved together by induction on the grade `h`:

* grade `h` of the comparison is zero off the two caps `(d, n - d + h)`, `(n - d + h, d)`, and it
  is zero unless `a < h`;
* the list of grade `h` of the new component has the step `d` off the grid
  (**`eq:tied-regular`**, regular case);
* the grid list of grade `h - a` is constant (**`eq:tied-regular`**, singular case).

* `TiedData`: the inputs.
* `Settled`: the three statements at the grade `h`.
* `TiedData.settled`: they hold at every grade `0 < h < d`.
* `tiedData_witness`: the inputs are satisfiable with nonzero leading lists of both components.
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewExistenceAyb.Offsets

variable {K : Type*} [Field K]

/-- The inputs of the induction at equal totals.  `F` is the leading cycle of the new component
and `B` the leading profile of the comparison sampled on the grid, of period `P`. -/
structure TiedData (d n a e N M P : ℕ) (X Y : ℕ → ℕ → K) (F : ZMod d → K) (B : ℤ → K) : Prop
    extends SiteArrays d n a N X Y where
  a_le : a ≤ e
  X_below : ∀ x r, x + r < n → X x r = 0
  lead : ∀ x y, x + y = n → Y x y ≠ 0 → d ∣ x
  grid : n = M * d
  three : 3 ≤ P
  P_M : P ∣ M
  P_lt : P < M
  /-- The lag of the comparison is `d`. -/
  lag : ∀ x q, x < d → x + q < n + d → Y x q = 0
  /-- The grades through `e` are zero. -/
  grades : ∀ x q, n < x + q → x + q ≤ n + e → Y x q = 0
  /-- The normalization at the grid exponent `n - d`. -/
  norm : ∀ h, 0 < h → h < d → Y (n - d) (d + h) = 0
  /-- The post rows `d < x ≤ d + h - a` at grade `h`. -/
  post : ∀ h x q, h < d → d < x → x + a ≤ d + h → x + q = n + h → Y x q = 0
  disjoint : ∀ x q, x + q = n → X x q ≠ 0 → Y x q = 0
  cycle : OddCycle F (a : ZMod d)
  values : ∀ i, 0 < i → i < n + a → X (n + a - i) i = F i
  sample : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ)
  odd : ∀ x, B (-x) = -B x
  periodic : ∀ x, B (x + P) = B x
  first : B 1 ≠ 0
  active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i

/-- The three statements at the grade `h`. -/
structure Settled (d n a M : ℕ) (X Y : ℕ → ℕ → K) (h : ℕ) : Prop where
  support : ∀ x q, x + q = n + h → Y x q ≠ 0 → a < h ∧ (x = d ∨ q = d)
  regular : ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + h → j + d + h ≤ n + a →
    X (n + a - j) (j + h) = X (n + a - (j + d)) (j + d + h)
  singular : ∀ v, 0 < v → v + a = h → ∀ i < M, X (n - i * d) (a + i * d + v) = X n (a + v)

namespace TiedData

variable {d n a e N M P : ℕ} {X Y : ℕ → ℕ → K} {F : ZMod d → K} {B : ℤ → K}

theorem M4 (D : TiedData d n a e N M P X Y F B) : 4 * d ≤ n := by
  have h1 := D.three
  have h2 := D.P_lt
  have h3 := Nat.le_of_dvd (by omega) (Nat.dvd_sub D.P_M dvd_rfl : P ∣ M - P)
  have h4 : 4 ≤ M := by omega
  have := Nat.mul_le_mul_right d h4
  have := D.grid
  omega

theorem anchor (D : TiedData d n a e N M P X Y F B) : X (n - d) d = 0 := by
  have := D.three
  have := D.P_lt
  by_contra ne
  have := Nat.le_of_dvd one_pos (D.active 1 (by omega) (by rwa [Nat.one_mul]))
  omega

theorem pivot (D : TiedData d n a e N M P X Y F B) : Y d (n - d) ≠ 0 := by
  have := D.M4
  intro c
  have e1 := D.sample 1 (by have := D.three; have := D.P_lt; omega)
  rw [Nat.cast_one, Nat.one_mul] at e1
  refine D.first (e1.trans ?_)
  unfold zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast, Int.toNat_natCast, D.Y_skew, c,
    neg_zero]

theorem low_rows (D : TiedData d n a e N M P X Y F B) {s : ℕ} (sd : s < d) :
    ∀ x q, x < d → x + q = n + s → Y x q = 0 := fun x q c sum => D.lag x q c (by omega)

theorem all_rows (D : TiedData d n a e N M P X Y F B) {s : ℕ} (sd : s < d) :
    ∀ x q, x + a ≤ d + s → x ≠ d → x + q = n + s → Y x q = 0 := fun x q xa xne sum => by
  rcases Nat.lt_or_ge x d with c | c
  · exact D.lag x q c (by omega)
  · exact D.post s x q sd (by omega) xa sum

theorem anchor_low (D : TiedData d n a e N M P X Y F B) {s : ℕ} (sd : s < d)
    (ih : ∀ g, 0 < g → g < s → Settled d n a M X Y g) :
    ∀ g, 0 < g → g < s → lift Y n g (n - d) = 0 := by
  intro g g0 gs
  have := D.M4
  unfold lift zEntry
  rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + g - (n - d : ℕ)).toNat = d + g by omega]
  by_contra ne
  obtain ⟨-, q | q⟩ := (ih g g0 gs).support (d + g) (n - d) (by omega) ne <;> omega

/-- The inputs of the vanishing lemmas at the grade `s`, from the lower grades. -/
private theorem lower (D : TiedData d n a e N M P X Y F B) {s : ℕ} (sd : s < d)
    (ih : ∀ g, 0 < g → g < s → Settled d n a M X Y g) : LowerGrades d n a N s X Y := by
  refine ⟨D.toSiteArrays, D.lead, fun g v g0 gs off ne => ?_, fun h h0 hs u du uA ow => ?_⟩
  · unfold lift zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast] at ne
    obtain ⟨ag, c' | c'⟩ := (ih g g0 gs).support ((n : ℤ) + g - v).toNat v (by omega) ne
    · exact ⟨ag, by omega⟩
    · exact absurd (c' ▸ dvd_rfl) off
  have := D.a_lt
  have := D.M4
  by_cases du' : d ∣ u
  swap
  · have st := (ih h h0 (by omega)).regular (n + a - u)
      (by rwa [show n + a - (n + a - u) = u by omega])
      (by
        intro c
        refine ow ?_
        rw [show n + a + d + h - u = (n + a - u + h) + d by omega]
        exact dvd_add c dvd_rfl)
      (by omega)
    rw [show n + a - (n + a - u) = u by omega,
      show n + a - (n + a - u + d) = u - d by omega] at st
    rw [show n + a + h - (u - d) = n + a - u + d + h by omega,
      show n + a + h - u = n + a - u + h by omega]
    exact st.symm
  -- a grid site: the singular case at the grade `h + a < s`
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
  have sing := (ih (h + a) (by omega) hs).singular h h0 rfl
  have e1 := sing i (by omega)
  have e2 := sing (i + 1) iM
  rw [show n - i * d = u by omega, show a + i * d + h = n + a + h - u by omega] at e1
  rw [Nat.add_mul, Nat.one_mul, show n - (i * d + d) = u - d by omega,
    show a + (i * d + d) + h = n + a + h - (u - d) by omega] at e2
  rw [e1, e2]

/-- Both exponents off the grid: the regular vanishing, from the rows through `d + s - a`. -/
theorem off_off [NeZero d] [NeZero (2 : K)] (D : TiedData d n a e N M P X Y F B) {s : ℕ}
    (s0 : 0 < s) (sd : s < d + a) (L : LowerGrades d n a N s X Y)
    (low : ∀ x q, x < d → x + q = n + s → Y x q = 0)
    (rows : ∀ x q, x + a ≤ d + s → x ≠ d → x + q = n + s → Y x q = 0) {x q : ℕ}
    (sum : x + q = n + s) (ox : ¬d ∣ x) (oq : ¬d ∣ q) : Y x q = 0 := by
  have := D.a_lt
  have := D.a_pos
  have := D.M4
  rcases Nat.lt_or_ge x d with xd | xd
  · exact low x q xd sum
  rcases Nat.lt_or_ge q d with qd | qd
  · rw [D.Y_skew, low q x qd (by omega), neg_zero]
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  have qA : q ≤ n + a := by omega
  have ci : ((n + a - q : ℕ) : ZMod d) = a - q := by
    rw [Nat.cast_sub qA, Nat.cast_add, n0, zero_add]
  have base := L.base_of_rows (by omega) rows
  have r1 : ((n + a - q : ℕ) : ZMod d) ≠ a := by
    rw [ci]
    intro c
    exact oq ((ZMod.natCast_eq_zero_iff _ _).1 (by linear_combination -c))
  have r2 : ((n + a - q : ℕ) : ZMod d) ≠ a - s := by
    rw [ci]
    intro c
    refine ox ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    have e1 := congrArg (Nat.cast : ℕ → ZMod d) sum
    rw [Nat.cast_add, Nat.cast_add, n0, zero_add] at e1
    linear_combination e1 + c
  have v := L.regular_vanish s0 D.cycle D.values base (i := n + a - q) (by omega) (by omega)
    (by omega) r1 r2
  unfold lift zEntry at v
  rwa [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
    show ((n : ℤ) + s - (n + a - (n + a - q) : ℕ)).toNat = x by omega,
    show n + a - (n + a - q) = q by omega] at v

/-- **`eq:tied-regular`, regular case**, from the anchor at the site `a + d`.  `anchorTerm` is
the cancellation of the positive grades below `s` on the anchor leg `n - d`. -/
theorem step_off [NeZero d] [NeZero (2 : K)] (D : TiedData d n a e N M P X Y F B) {s : ℕ}
    (s0 : 0 < s) (L : LowerGrades d n a N s X Y)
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
  -- entries of the comparison at positive grade on the anchor leg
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
  -- the list of grade `0` at the anchor
  have Xu : X u (n + a - u) = F a := by
    have e1 := D.values (a + d) (by omega) (by omega)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero] at e1
    rwa [show n + a - (a + d) = u by omega, show a + d = n + a - u by omega] at e1
  -- the current terms: a mixed leg has a zero multiplier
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
  -- all grades but `0` vanish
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

/-- **Vanishing at an active grid site**: the equation at `(I, n, n + s - I)`. -/
theorem old_active (D : TiedData d n a e N M P X Y F B) {s : ℕ} (as' : a < s)
    (sa : s - a < d) (ns : ¬d ∣ s) (row : Y s n = 0)
    (ih : ∀ g, 0 < g → g + a ≤ s → ∀ x q, x + q = n + g → Y x q ≠ 0 →
      a < g ∧ (x = d ∨ q = d))
    {I : ℕ} (dI : d ∣ I) (dI' : d ≤ I) (sI : s ≤ I + a) (In : I < n) (act : X I (n - I) ≠ 0) :
    Y I (n + s - I) = 0 := by
  have := D.a_lt
  have := D.a_pos
  have := D.M4
  have := D.fit
  have Id : I ≠ d := by
    intro c
    refine act ?_
    rw [c, D.X_skew, D.anchor, neg_zero]
  have off : ∀ t : ℕ, 0 < t → t < d → ¬d ∣ t := fun t t0 td c => by
    have := Nat.eq_zero_of_dvd_of_lt c td
    omega
  set z := n + s - I with hz
  have oz : ¬d ∣ z := fun c => by
    have h1 : d ∣ z + I := dvd_add c dI
    rw [show z + I = n + s by omega, Nat.dvd_add_right D.d_n] at h1
    exact ns h1
  have sum : I + n + z = n + (n + a) + (s - a) := by omega
  have zA : z ≤ n + a := by omega
  have eq := D.toSiteArrays.sites (s := s - a) (u := I) (v := n) (w := z) (by omega) (by omega)
    zA sum
  have entry : ∀ g y : ℕ, y ≤ n + g → lift Y n g y = Y (n + g - y) y := fun g y c => by
    unfold lift zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + g - y).toNat = n + g - y by omega]
  have gI : ∀ g ≤ s - a, lift Y n g I = 0 := by
    intro g gs
    rw [entry g I (by omega)]
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · rw [Nat.add_zero, D.Y_skew, D.disjoint I (n - I) (by omega) act, neg_zero]
    by_contra ne
    obtain ⟨-, q | q⟩ := ih g g0 (by omega) (n + g - I) I (by omega) ne
    · have h1 : d ∣ n + g - I + I := by rw [q]; exact dvd_add dvd_rfl dI
      rw [show n + g - I + I = n + g by omega, Nat.dvd_add_right D.d_n] at h1
      exact off g g0 (by omega) h1
    · exact Id q
  have gn : ∀ g ≤ s - a, lift Y n g n = 0 := by
    intro g gs
    rw [entry g n (by omega), show n + g - n = g by omega]
    exact D.lag g n (by omega) (by omega)
  have gz : ∀ g ≤ s - a, lift Y n g z = 0 := by
    intro g gs
    rcases Nat.lt_or_ge (n + g) z with c | c
    · unfold lift zEntry
      rw [ite_eq_right (by omega)]
    rw [entry g z c]
    by_contra ne
    rcases Nat.eq_zero_or_pos g with rfl | g0
    · have h1 : d ∣ n + 0 - z := D.lead _ _ (by omega) ne
      have h2 := Nat.dvd_sub dI h1
      rw [show I - (n + 0 - z) = s by omega] at h2
      exact ns h2
    obtain ⟨ag, q | q⟩ := ih g g0 (by omega) (n + g - z) z (by omega) ne
    · have h1 : d ∣ s - g := by
        have := Nat.dvd_sub dI (dvd_rfl : d ∣ d)
        rwa [show I - d = s - g by omega] at this
      obtain ⟨m, hm⟩ := h1
      have m2 : m < 2 := by
        by_contra b
        have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
        omega
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · omega
      · omega
    · exact oz (by rw [q])
  rw [sum_eq_zero fun g hg => ?_, zero_add] at eq
  swap
  · have := mem_range.1 hg
    rw [gI g (by omega), gn g (by omega), gz g (by omega), zero_mul, zero_mul, zero_mul,
      add_zero, add_zero]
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
        exact row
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

/-- The support of grade `s`: only the two caps. -/
private theorem support_at [NeZero d] [NeZero (2 : K)] (D : TiedData d n a e N M P X Y F B)
    {s : ℕ} (s0 : 0 < s) (sd : s < d) (L : LowerGrades d n a N s X Y)
    (ih : ∀ g, 0 < g → g < s → Settled d n a M X Y g)
    (reg : ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + s → j + d + s ≤ n + a →
      X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s))
    {x q : ℕ} (sum : x + q = n + s) (ne : Y x q ≠ 0) : a < s ∧ (x = d ∨ q = d) := by
  have := D.a_lt
  have := D.a_pos
  have := D.M4
  have es : e < s := by
    by_contra c
    exact ne (D.grades x q (by omega) (by omega))
  have as' : a < s := lt_of_le_of_lt D.a_le es
  refine ⟨as', ?_⟩
  have off : ¬d ∣ s := fun c => by
    have := Nat.eq_zero_of_dvd_of_lt c sd
    omega
  have n0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 D.d_n
  -- a grid exponent other than `d` carries nothing
  have zero : ∀ I : ℕ, d ∣ I → I ≠ d → I ≤ n + s → Y I (n + s - I) = 0 := by
    intro I dI Id Is
    have In : I ≤ n := by
      by_contra c
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub dI D.d_n) (by omega : I - n < d)
      omega
    rcases Nat.eq_zero_or_pos I with c | c
    · exact D.lag I _ (by omega) (by omega)
    have d2 : 2 * d ≤ I := by
      obtain ⟨m, rfl⟩ := dI
      have m2 : 2 ≤ m := by
        by_contra b
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · omega
        · exact Id (Nat.mul_one d)
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left d m2
    rcases In.lt_or_eq with lt | rfl
    swap
    · rw [show I + s - I = s by omega, D.Y_skew, D.lag s I sd (by omega), neg_zero]
    by_cases act : X I (n - I) = 0
    swap
    · exact D.old_active as' (by omega) off (D.lag s n sd (by omega))
        (fun g g0 gs => (ih g g0 (by omega)).support) dI (by omega) (by omega) lt act
    have v := L.grid_vanish s0 D.X_below D.cycle D.values
      (fun c => off ((ZMod.natCast_eq_zero_iff _ _).1 c)) (Or.inl fun c => by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt sd, Nat.mod_eq_of_lt D.a_lt] at c
        omega)
      (fun i i0 room iA r1 r2 => by
        rcases Nat.lt_or_ge (n + s) (n + a - i) with c' | c'
        · unfold lift zEntry
          rw [ite_eq_right (by omega)]
        have oq : ¬d ∣ n + a - i := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_sub iA, Nat.cast_add, n0, zero_add, sub_eq_zero] at this
          exact r1 this.symm
        have ox : ¬d ∣ n + s - (n + a - i) := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_sub c', Nat.cast_sub iA, Nat.cast_add, Nat.cast_add, n0] at this
          exact r2 (by linear_combination this)
        have v := D.off_off s0 (by omega) L (D.low_rows sd) (D.all_rows sd)
          (x := n + s - (n + a - i)) (q := n + a - i) (by omega) ox oq
        unfold lift zEntry
        rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
          show ((n : ℤ) + s - (n + a - i : ℕ)).toNat = n + s - (n + a - i) by omega, v])
      dI In (by omega) act
      (fun g g0 gs v w _ _ _ _ _ => by
        refine mul_eq_zero_of_left ?_ _
        unfold lift zEntry
        split_ifs with c'
        swap
        · rfl
        rw [Int.toNat_natCast, show ((n : ℤ) + g - I).toNat = n + g - I by omega]
        by_contra ne
        obtain ⟨-, b | b⟩ := (ih g g0 gs).support (n + g - I) I (by omega) ne
        · have h1 : d ∣ n + g - I + I := by rw [b]; exact dvd_add dvd_rfl dI
          rw [show n + g - I + I = n + g by omega, Nat.dvd_add_right D.d_n] at h1
          have := Nat.eq_zero_of_dvd_of_lt h1 (by omega : g < d)
          omega
        · exact Id b)
      (fun j j0 jd r1 r2 => by
        have jA : j ≤ n + a := by omega
        have oj : ¬d ∣ n + a - j := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_sub jA, Nat.cast_add, n0, zero_add, sub_eq_zero] at this
          exact r1 this.symm
        have opart : ¬d ∣ j + s := fun c => by
          have := (ZMod.natCast_eq_zero_iff _ _).2 c
          rw [Nat.cast_add] at this
          exact r2 (by linear_combination this)
        obtain ⟨m, hm⟩ : d ∣ n - I := Nat.dvd_sub D.d_n dI
        have iter : ∀ t ≤ m, X (n + a - j) (j + s) = X (n + a - (j + t * d)) (j + t * d + s) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            intro tm
            have le : t * d + d ≤ d * m := by
              have := Nat.mul_le_mul_right d tm
              rwa [Nat.add_mul, Nat.one_mul, Nat.mul_comm m] at this
            have dt : d ∣ t * d := dvd_mul_left d t
            have st := reg (j + t * d) (fun c => by
                rcases le_or_gt (j + t * d) (n + a) with b | b
                · refine oj ?_
                  have := dvd_add c dt
                  rwa [show n + a - (j + t * d) + t * d = n + a - j by omega] at this
                · omega)
              (fun c => by
                rw [Nat.add_right_comm] at c
                exact opart ((Nat.dvd_add_left dt).1 c))
              (by omega)
            rw [iht (by omega), st, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
        have := iter m le_rfl
        rw [Nat.mul_comm] at this
        rwa [show n + a - (j + d * m) = I + a - j by omega,
          show j + d * m + s = n + s + j - I by omega] at this)
    unfold lift zEntry at v
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
      show ((n : ℤ) + s - I).toNat = n + s - I by omega] at v
    rw [D.Y_skew, v, neg_zero]
  by_contra none
  rw [not_or] at none
  by_cases dx : d ∣ x
  · refine ne ?_
    have := zero x dx none.1 (by omega)
    rwa [show n + s - x = q by omega] at this
  by_cases dq : d ∣ q
  · refine ne ?_
    have := zero q dq none.2 (by omega)
    rw [show n + s - q = x by omega] at this
    rw [D.Y_skew, this, neg_zero]
  exact ne (D.off_off s0 (by omega) L (D.low_rows sd) (D.all_rows sd) sum dx dq)

/-- **The joint induction**: at every grade `0 < h < d` the comparison is supported on the caps
and the lists of the new component satisfy `eq:tied-regular`. -/
theorem settled [NeZero d] [NeZero (2 : K)] (D : TiedData d n a e N M P X Y F B) {h : ℕ}
    (h0 : 0 < h) (hd : h < d) : Settled d n a M X Y h := by
  induction h using Nat.strong_induction_on with
  | _ s ih =>
  have ih' : ∀ g, 0 < g → g < s → Settled d n a M X Y g := fun g g0 gs =>
    ih g gs g0 (by omega)
  have L := D.lower hd ih'
  have reg : ∀ j, ¬d ∣ n + a - j → ¬d ∣ j + s → j + d + s ≤ n + a →
      X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := fun j oj partner room =>
    D.step_off h0 L
      (fun x q sum ox oq => D.off_off h0 (by omega) L (D.low_rows hd) (D.all_rows hd) sum ox oq)
      (D.norm s h0 hd) (fun g g0 gs v w _ _ _ _ _ =>
        mul_eq_zero_of_left (D.anchor_low hd ih' g g0 gs) _) oj partner room
  have supp : ∀ x q, x + q = n + s → Y x q ≠ 0 → a < s ∧ (x = d ∨ q = d) := fun x q sum ne =>
    D.support_at h0 hd L ih' reg sum ne
  refine ⟨supp, reg, fun v v0 va i iM => ?_⟩
  have := D.a_pos
  have T : SiteArrays.TiedArrays d n a v N X Y := by
    refine ⟨D.toSiteArrays, by omega, fun c => ?_, D.X_below, D.lead,
      fun x y g g0 gv sum ne => (ih' g g0 (by omega)).support x y sum ne,
      fun x y sum ne => (supp x y (by omega) ne).2⟩
    have := Nat.eq_zero_of_dvd_of_lt c (by omega : a + v < d)
    omega
  exact SiteArrays.tied_singular T D.grid D.three D.P_M D.P_lt D.sample D.odd D.periodic
    D.first D.active iM

end TiedData

/-- The cycle `0, 0, 0, 1, -1` of length `5`, odd about `1`. -/
private def five (x : ZMod 5) : ℚ := if x = 3 then 1 else if x = 4 then -1 else 0

/-- The profile `0, 1, -1` of period `3`. -/
private def three (x : ℤ) : ℚ := if x % 3 = 1 then 1 else if x % 3 = 2 then -1 else 0

/-- The new component, of total `32`. -/
private def newPart (x y : ℕ) : ℚ := if x + y = 32 then five y else 0

/-- The comparison, of total `30`. -/
private def cmpPart (x y : ℕ) : ℚ := if x + y = 30 ∧ 5 ∣ x then three ((x / 5 : ℕ) : ℤ) else 0

/-- **The inputs of the joint induction are satisfiable**, with nonzero leading lists of both
components: `d = 5`, `a = e = 2`, `n = 30`, `M = 6`, `P = 3`. -/
theorem tiedData_witness :
    TiedData 5 30 2 2 32 6 3 newPart cmpPart five (fun x => -three x) ∧
      newPart 29 3 ≠ 0 ∧ cmpPart 5 25 ≠ 0 := by
  have odd5 : ∀ x : ZMod 5, five (2 - x) = -five x := by
    intro x
    unfold five
    fin_cases x <;> (simp +decide; try norm_num)
  have odd3 : ∀ x, three (-x) = -three x := by
    intro x
    unfold three
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with c | c | c
    · rw [c, show (-x) % 3 = 0 by omega]
      norm_num
    · rw [c, show (-x) % 3 = 2 by omega]
      norm_num
    · rw [c, show (-x) % 3 = 1 by omega]
      norm_num
  have per3 : ∀ x, three (x + 3) = three x := fun x => by
    unfold three
    rw [Int.add_emod_right]
  have five_co : ∀ i j : ℕ, (i + j) % 5 = 2 → five j = -five i := by
    intro i j c
    rw [← odd5]
    congr 1
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← ZMod.natCast_mod, Nat.add_comm, c, Nat.cast_ofNat]
  have Xskew : ∀ i j, newPart i j = -newPart j i := by
    intro i j
    unfold newPart
    by_cases c : i + j = 32
    · rw [ite_eq_left c, ite_eq_left (by omega : j + i = 32), five_co i j (by omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega : ¬j + i = 32), neg_zero]
  have Yskew : ∀ i j, cmpPart i j = -cmpPart j i := by
    intro i j
    unfold cmpPart
    by_cases c : i + j = 30 ∧ 5 ∣ i
    · have c' : j + i = 30 ∧ 5 ∣ j := by omega
      have e : ((i / 5 : ℕ) : ℤ) = -((j / 5 : ℕ) : ℤ) + 3 + 3 := by omega
      rw [ite_eq_left c, ite_eq_left c', e, per3, per3, odd3]
    · have c' : ¬(j + i = 30 ∧ 5 ∣ j) := by omega
      rw [ite_eq_right c, ite_eq_right c', neg_zero]
  have Xzero : ∀ x y : ℕ, x + y ≠ 32 → newPart x y = 0 := fun x y c => ite_eq_right c
  have Yzero : ∀ x y : ℕ, x + y ≠ 30 → cmpPart x y = 0 := fun x y c =>
    ite_eq_right fun d => c d.1
  have Ysupp : ∀ x y, cmpPart x y ≠ 0 → x + y = 30 ∧ 5 ∣ x := by
    intro x y ne
    by_contra c
    exact ne (ite_eq_right c)
  -- the single entry of a row of the new component
  set c : ℕ → ℚ := fun w => if w ≤ 30 ∧ 5 ∣ w then three (((30 - w) / 5 : ℕ) : ℤ) else 0 with hc
  have row : ∀ u ≤ 32, ∀ v w : ℕ, ∑ p ∈ range (v + 1), newPart u p * cmpPart (v - p) w
      = if u + v + w = 62 then five ((32 - u : ℕ) : ZMod 5) * c w else 0 := by
    intro u uN v w
    rcases le_or_gt (32 - u) v with q | q
    · rw [sum_eq_single (32 - u)]
      · rw [show newPart u (32 - u) = five ((32 - u : ℕ) : ZMod 5) from
          ite_eq_left (by omega)]
        by_cases s : u + v + w = 62
        · rw [ite_eq_left s]
          congr 1
          simp only [hc, cmpPart]
          by_cases f : w ≤ 30 ∧ 5 ∣ w
          · rw [ite_eq_left f, ite_eq_left (by omega),
              show v - (32 - u) = 30 - w by omega]
          · rw [ite_eq_right f, ite_eq_right (by omega)]
        · rw [ite_eq_right s, Yzero _ _ (by omega), mul_zero]
      · intro p _ ne
        rw [Xzero u p (by omega), zero_mul]
      · exact fun h => absurd (mem_range.2 (by omega)) h
    · rw [sum_eq_zero fun p hp => by
        have := mem_range.1 hp
        rw [Xzero u p (by omega), zero_mul]]
      split_ifs with s
      · rw [show c w = 0 from ite_eq_right (by omega), mul_zero]
      · rfl
  have cancel : ∀ u v w : ℕ, u ≤ 32 → w ≤ 32 → u + v + w = 62 →
      c v * (five ((32 - u : ℕ) : ZMod 5) + five ((32 - w : ℕ) : ZMod 5)) = 0 := by
    intro u v w uN wN s
    by_cases f : v ≤ 30 ∧ 5 ∣ v
    · rw [five_co (32 - u) (32 - w) (by omega), add_neg_cancel, mul_zero]
    · rw [show c v = 0 from ite_eq_right f, zero_mul]
  have pol : ∀ x ≤ 32, ∀ y ≤ 32, ∀ z ≤ 32,
      EquationsEarly.polTerm newPart cmpPart x y z + EquationsEarly.polTerm newPart cmpPart y z x
        + EquationsEarly.polTerm newPart cmpPart z x y = 0 := by
    intro x hx y hy z hz
    have flip : ∀ u v w : ℕ, ∑ p ∈ range (u + 1), newPart p v * cmpPart w (u - p)
        = ∑ p ∈ range (u + 1), newPart v p * cmpPart (u - p) w := by
      intro u v w
      refine sum_congr rfl fun p _ => ?_
      rw [Xskew, Yskew w, neg_mul_neg]
    unfold EquationsEarly.polTerm
    rw [flip x y z, flip y z x, flip z x y, row x hx, row y hy, row z hz, row x hx, row y hy,
      row z hz]
    by_cases s : x + y + z = 62
    · rw [ite_eq_left s, ite_eq_left (by omega : y + z + x = 62),
        ite_eq_left (by omega : z + x + y = 62), ite_eq_left (by omega : x + z + y = 62),
        ite_eq_left (by omega : y + x + z = 62), ite_eq_left (by omega : z + y + x = 62)]
      linear_combination cancel x y z hx hz s + cancel y z x hy hx (by omega)
        + cancel z x y hz hy (by omega)
    · rw [ite_eq_right s, ite_eq_right (by omega : ¬y + z + x = 62),
        ite_eq_right (by omega : ¬z + x + y = 62), ite_eq_right (by omega : ¬x + z + y = 62),
        ite_eq_right (by omega : ¬y + x + z = 62), ite_eq_right (by omega : ¬z + y + x = 62)]
      simp
  refine ⟨⟨⟨⟨Xskew, Yskew, pol, fun x y s => Yzero x y (by omega)⟩, by norm_num, by norm_num,
    by norm_num, by norm_num, fun j => ?_, fun x r s ne => absurd (Xzero x r (by omega)) ne⟩,
    le_rfl, fun x r s => Xzero x r (by omega), fun x y _ ne => (Ysupp x y ne).2, by norm_num,
    le_rfl, by norm_num, by norm_num, fun x q xd s => ?_,
    fun x q s _ => Yzero x q (by omega), fun h h0 _ => Yzero _ _ (by omega),
    fun h x q _ dx xa s => Yzero x q (by omega), fun x q s ne => ?_,
    ⟨odd5, fun k per => ?_⟩, fun i _ iA => ?_, fun i iM => ?_, fun x => ?_, fun x => ?_,
    by norm_num [three], fun i iM ne => absurd (Xzero _ _ (by omega)) ne⟩, ?_, ?_⟩
  · unfold newPart
    split_ifs with s
    · obtain rfl : j = 32 := by omega
      unfold five
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · rfl
  · by_contra ne
    obtain ⟨t, f⟩ := Ysupp x q ne
    obtain rfl : x = 0 := by omega
    exact ne (by simp [cmpPart, three])
  · exact absurd (Xzero x q (by omega)) ne
  · have h0 := per 0
    have h2 := per 2
    rw [zero_add] at h0
    unfold five at h0 h2
    revert h0 h2
    fin_cases k <;> (simp +decide; try norm_num)
    all_goals rfl
  · rw [newPart, ite_eq_left (by omega)]
  · have e : ((6 - i : ℕ) : ℤ) = -(i : ℤ) + 3 + 3 := by omega
    unfold zEntry cmpPart
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast, Int.toNat_natCast,
      ite_eq_left (by omega), show (30 - i * 5) / 5 = 6 - i by omega, e, per3, per3, odd3]
  · rw [odd3]
  · rw [Nat.cast_ofNat, per3]
  · simp +decide
  · norm_num [cmpPart, three]

/-- The witness of `tiedData_witness` with the rows of its comparison. -/
theorem tiedData_witness_rows : ∃ (X Y : ℕ → ℕ → ℚ) (F : ZMod 5 → ℚ) (B : ℤ → ℚ),
    TiedData 5 30 2 2 32 6 3 X Y F B ∧ X 29 3 ≠ 0 ∧ Y 5 25 ≠ 0 ∧
      (∀ x q, x < 5 → Y x q = 0) ∧ ∀ x q, x + q ≠ 30 → Y x q = 0 := by
  obtain ⟨D, hX, hY⟩ := tiedData_witness
  refine ⟨_, _, _, _, D, hX, hY, fun x q c => ?_, fun x q c => ite_eq_right fun d => c d.1⟩
  unfold cmpPart
  split_ifs with h
  swap
  · rfl
  obtain rfl : x = 0 := by omega
  simp [three]

end SkewExistenceAyb.FirstGrid
