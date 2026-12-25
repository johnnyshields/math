/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.Cubic
import SkewExistenceAyb.FirstGrid.TiedShift

/-!
# The equations at the sites of the common notation

The new component of `X` has total `n + a`; a leg at exponent `n + a - i` is the site `i`, and
the grid sites are `i ≡ a` modulo `d`.

* `early_small_step`: **`eq:early-small-step`**, from the anchor at the site `a + d`.
* `tie_square`: **`eq:tie-square`** at equal totals, from two grid sites and a private one, with
  the old terms kept on the right.
* `tied_split`: the two-split equation of `subsec:tied-first`.
* `tied_singular`: the singular case of **`eq:tied-regular`** below `d`: the grid list of grade
  `v` is constant through the last age.
* `tied_witness`: the hypotheses of `tied_singular` are satisfiable with a nonzero leading
  profile (and `X = 0`).
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewExistenceAyb.EquationsEarly SkewExistenceAyb.Offsets

variable {K : Type*} [Field K]

/-- The data shared by the site equations: `eq:polarized` arrays with `d ∣ n`, the new total
`n + a` with `0 < a < d`, and `X` on `d` below it. -/
structure SiteArrays (d n a N : ℕ) (X Y : ℕ → ℕ → K) : Prop extends CubicArrays n N X Y where
  d_n : d ∣ n
  a_pos : 0 < a
  a_lt : a < d
  fit : n + a ≤ N
  X_row : ∀ j, X 0 j = 0
  X_old : ∀ x r, x + r < n + a → X x r ≠ 0 → d ∣ x ∧ d ∣ r

namespace SiteArrays

variable {d n a N : ℕ} {X Y : ℕ → ℕ → K}

theorem X_axis (h : SiteArrays d n a N X Y) (x : ℕ) : X x 0 = 0 := by
  rw [h.X_skew, h.X_row, neg_zero]

/-- A leg off the grid has no old term. -/
theorem old_off (h : SiteArrays d n a N X Y) {u : ℕ} (off : ¬d ∣ u) (f : ℕ → K) :
    ∑ p ∈ range (n + a - u), X u p * f p = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have := mem_range.1 hp
  by_cases c : X u p = 0
  · rw [c, zero_mul]
  exact absurd (h.X_old u p (by omega) c).1 off

/-- **`eq:early-small-step`.**  With the grades `1, …, s` of `Y` zero, the anchor at the site
`a + d` and two private partners give the step `d` of the list of grade `s`.  The site `j` may
also be the zero axis `a` of the leading list. -/
theorem early_small_step {j s : ℕ} (h : SiteArrays d n a N X Y)
    (grid : ∀ x y, x + y = n → Y x y ≠ 0 → d ∣ x)
    (grades : ∀ x y, n < x + y → x + y ≤ n + s → Y x y = 0)
    (Y_row : Y 0 n = 0) (pivot : Y d (n - d) ≠ 0) (anchor : X (n - d) d = 0)
    (room : j + d + s ≤ n + a) (site : ¬d ∣ n + a - j ∨ j = a)
    (partner : ¬d ∣ j + s) :
    X (n + a - j) (j + s) = X (n + a - (j + d)) (j + d + s) := by
  have dn : d ≤ n := by
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun c => ?_) h.d_n
    have := h.a_lt
    refine partner ?_
    rw [show j + s = 0 by omega]
    exact dvd_zero d
  have := h.a_lt
  have := h.fit
  set k := n + a - d - s - j with hk
  set u := n - d with hu
  set v := n + a - j with hv
  set w := n + a - k with hw
  have wval : w = d + s + j := by omega
  have woff : ¬d ∣ w := by
    rw [wval, Nat.add_assoc, Nat.dvd_add_right dvd_rfl, Nat.add_comm]
    exact partner
  have sum : u + v + w = n + (n + a) + s := by omega
  have uA : u ≤ n + a := by omega
  have vA : v ≤ n + a := by omega
  have wA : w ≤ n + a := by omega
  have eq := h.legs (x := u) (y := v) (z := w) (by omega) (by omega) (by omega)
  rw [h.leg uA sum, h.leg (s := s) vA (show v + w + u = _ by omega),
    h.leg (s := s) wA (show w + u + v = _ by omega)] at eq
  -- the grades of `Y`
  have high : ∀ y g : ℕ, 0 < g → g ≤ s → zEntry Y ((n : ℤ) + g - y) y = 0 := by
    intro y g g0 gs
    unfold zEntry
    split_ifs with c
    · exact grades _ _ (by omega) (by omega)
    · rfl
  have lead : ∀ (f : ℕ → K) (y z : ℕ),
      ∑ g ∈ range (s + 1), f g * (zEntry Y ((n : ℤ) + g - y) y + zEntry Y ((n : ℤ) + g - z) z)
        = f 0 * (zEntry Y ((n : ℤ) - y) y + zEntry Y ((n : ℤ) - z) z) := by
    intro f y z
    rw [sum_range_succ', sum_eq_zero fun g hg => ?_, zero_add, Nat.cast_zero, add_zero]
    have := mem_range.1 hg
    rw [high y (g + 1) (by omega) (by omega), high z (g + 1) (by omega) (by omega), add_zero,
      mul_zero]
  have off : ∀ y : ℕ, ¬d ∣ y ∨ y = n → zEntry Y ((n : ℤ) - y) y = 0 := by
    intro y c
    unfold zEntry
    split_ifs with b
    swap
    · rfl
    have yn : y ≤ n := by omega
    rw [show ((n : ℤ) - y).toNat = n - y by omega, Int.toNat_natCast]
    rcases c with c | rfl
    · by_contra ne
      have g := grid (n - y) y (by omega) ne
      have := Nat.dvd_sub h.d_n g
      rw [show n - (n - y) = y by omega] at this
      exact c this
    · rw [Nat.sub_self]
      exact Y_row
  have voff : ¬d ∣ v ∨ v = n := site.imp id fun c => by omega
  have piv : zEntry Y ((n : ℤ) - u) u = Y d (n - d) := by
    unfold zEntry
    rw [ite_eq_left ⟨by omega, by omega⟩, show ((n : ℤ) - u).toNat = d by omega,
      Int.toNat_natCast]
  -- the old terms
  have oldu : ∀ f : ℕ → K, ∑ p ∈ range (n + a - u), X u p * f p = 0 := by
    intro f
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases c : X u p = 0
    · rw [c, zero_mul]
    exfalso
    obtain ⟨q, rfl⟩ := (h.X_old u p (by omega) c).2
    have q2 : q < 2 := by
      by_contra b
      have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
      omega
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact c (by rw [Nat.mul_zero]; exact h.X_axis u)
    · exact c (by rw [Nat.mul_one]; exact anchor)
  have oldv : ∀ f : ℕ → K, ∑ p ∈ range (n + a - v), X v p * f p = 0 := by
    intro f
    rcases voff with c | c
    · exact h.old_off c f
    refine sum_eq_zero fun p hp => ?_
    have := mem_range.1 hp
    by_cases e : X v p = 0
    · rw [e, zero_mul]
    have dp := (h.X_old v p (by omega) e).2
    have p0 : p = 0 := Nat.eq_zero_of_dvd_of_lt dp (by omega)
    exact absurd (by rw [p0]; exact h.X_axis v) e
  rw [oldu, oldv, h.old_off woff, lead, lead, lead, off v voff, off w (Or.inl woff), piv] at eq
  simp only [zero_add, add_zero, mul_zero, Nat.sub_zero] at eq
  have Zv : X v (n + a + s - v) = X (n + a - j) (j + s) := by
    rw [show n + a + s - v = j + s by omega]
  have Zw : X w (n + a + s - w) = -X (n + a - (j + d)) (j + d + s) := by
    rw [h.X_skew, show n + a + s - w = n + a - (j + d) by omega,
      show w = j + d + s by omega]
  rw [Zv, Zw, ← add_mul] at eq
  have := (mul_eq_zero.1 eq).resolve_right pivot
  linear_combination this

/-- The old term of `eq:tie-square` at the grid sites `x`, `y`. -/
def oldTerm (X Y : ℕ → ℕ → K) (n a v x y : ℕ) : K :=
  X (n - x) x * (zEntry Y ((n : ℤ) - x - y) (a + v + x + y : ℕ)
    + zEntry Y ((a : ℤ) + v + y) (n - y : ℕ))

/-- **`eq:tie-square`** at equal totals.  `x`, `y` are grid exponents, `V g I = Y(I, n + g - I)`
and `T g z = X(n - z, a + z + g)`.  The only hypothesis on `Y` is that a grade `g ≤ v` meeting one
of the three legs has `d ∣ g` and that leg on `d`. -/
theorem tie_square (h : SiteArrays d n a N X Y) (X_below : ∀ x r, x + r < n → X x r = 0)
    {v x y : ℕ} (dx : d ∣ x) (dy : d ∣ y) (room : x + y + v ≤ n) (off : ¬d ∣ a + v)
    (grade : ∀ g ≤ v, ∀ s, s = n - x ∨ s = n - y ∨ s = a + v + x + y →
      zEntry Y ((n : ℤ) + g - s) s ≠ 0 → d ∣ g ∧ d ∣ s) :
    ∑ g ∈ range (v + 1),
        (zEntry Y (n - x : ℕ) ((n : ℤ) + g - (n - x : ℕ))
            * (X (n - y) (a + y + (v - g)) - X (n - (x + y + g)) (a + (x + y + g) + (v - g)))
          + zEntry Y (n - y : ℕ) ((n : ℤ) + g - (n - y : ℕ))
            * (X (n - x) (a + x + (v - g)) - X (n - (x + y + g)) (a + (x + y + g) + (v - g))))
      = oldTerm X Y n a v x y + oldTerm X Y n a v y x := by
  have := h.a_lt
  have := h.a_pos
  have := h.fit
  set u1 := n - x with h1
  set u2 := n - y with h2
  set u3 := a + v + x + y with h3
  have u3off : ¬d ∣ u3 := fun c => by
    rw [show u3 = (a + v) + (x + y) by omega] at c
    exact off ((Nat.dvd_add_left (dvd_add dx dy)).1 c)
  have sum : u1 + u2 + u3 = n + (n + a) + v := by omega
  have A1 : u1 ≤ n + a := by omega
  have A2 : u2 ≤ n + a := by omega
  have A3 : u3 ≤ n + a := by omega
  have eq := h.legs (x := u1) (y := u2) (z := u3) (by omega) (by omega) (by omega)
  rw [h.leg A1 sum, h.leg (s := v) A2 (show u2 + u3 + u1 = _ by omega),
    h.leg (s := v) A3 (show u3 + u1 + u2 = _ by omega)] at eq
  have zskew := zEntry_skew h.Y_skew
  -- the old terms
  have old : ∀ x y : ℕ, d ∣ x → x + y + v ≤ n →
      ∑ p ∈ range (n + a - (n - x)), X (n - x) p
          * (zEntry Y (((n - y : ℕ) : ℤ) - p) (a + v + x + y : ℕ)
            + zEntry Y (((a + v + x + y : ℕ) : ℤ) - p) (n - y : ℕ))
        = oldTerm X Y n a v x y := by
    intro x y dx room
    rw [sum_eq_single x]
    · unfold oldTerm
      congr 2 <;> congr 1 <;> omega
    · intro p hp px
      have := mem_range.1 hp
      by_cases c : X (n - x) p = 0
      · rw [c, zero_mul]
      exfalso
      have dp := (h.X_old _ _ (by omega) c).2
      have xp : x ≤ p := by
        by_contra b
        exact c (X_below _ _ (by omega))
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub dp dx) (by omega : p - x < d)
      omega
    · exact fun c => absurd (mem_range.2 (by omega)) c
  have old1 := old x y dx room
  have old2 := old y x dy (by omega)
  have e2 : a + v + y + x = u3 := by omega
  rw [e2] at old2
  rw [← h1, ← h2] at old1 old2
  -- `old1` is the leg `u1`, `old2` the leg `u2`
  have old2' : ∑ p ∈ range (n + a - u2), X u2 p
      * (zEntry Y ((u3 : ℤ) - p) u1 + zEntry Y ((u1 : ℤ) - p) u3) = oldTerm X Y n a v y x := by
    rw [← old2]
    exact sum_congr rfl fun p _ => by rw [add_comm (zEntry Y _ _)]
  rw [old1, old2', h.old_off u3off] at eq
  have none : ∀ g ≤ v, zEntry Y ((n : ℤ) + g - u3) u3 = 0 := fun g gv => by
    by_contra c
    exact u3off (grade g gv u3 (Or.inr (Or.inr rfl)) c).2
  have flip : ∀ (g s : ℕ), zEntry Y ((n : ℤ) + g - s) s = -zEntry Y s ((n : ℤ) + g - s) :=
    fun g s => zskew _ _
  have leg1 : ∀ g ∈ range (v + 1), X u1 (n + a + v - g - u1)
        * (zEntry Y ((n : ℤ) + g - u3) u3 + zEntry Y ((n : ℤ) + g - u2) u2)
      = -(zEntry Y u2 ((n : ℤ) + g - u2) * X u1 (a + x + (v - g))) := by
    intro g hg
    have := mem_range.1 hg
    rw [none g (by omega), zero_add, flip,
      show n + a + v - g - u1 = a + x + (v - g) by omega]
    ring
  have leg2 : ∀ g ∈ range (v + 1), X u2 (n + a + v - g - u2)
        * (zEntry Y ((n : ℤ) + g - u1) u1 + zEntry Y ((n : ℤ) + g - u3) u3)
      = -(zEntry Y u1 ((n : ℤ) + g - u1) * X u2 (a + y + (v - g))) := by
    intro g hg
    have := mem_range.1 hg
    rw [none g (by omega), add_zero, flip,
      show n + a + v - g - u2 = a + y + (v - g) by omega]
    ring
  have leg3 : ∀ g ∈ range (v + 1), X u3 (n + a + v - g - u3)
        * (zEntry Y ((n : ℤ) + g - u2) u2 + zEntry Y ((n : ℤ) + g - u1) u1)
      = (zEntry Y u1 ((n : ℤ) + g - u1) + zEntry Y u2 ((n : ℤ) + g - u2))
          * X (n - (x + y + g)) (a + (x + y + g) + (v - g)) := by
    intro g hg
    have := mem_range.1 hg
    rw [flip g u2, flip g u1, h.X_skew,
      show n + a + v - g - u3 = n - (x + y + g) by omega,
      show u3 = a + (x + y + g) + (v - g) by omega]
    ring
  rw [sum_congr rfl leg1, sum_congr rfl leg2, sum_congr rfl leg3] at eq
  have total : ∑ g ∈ range (v + 1),
        (zEntry Y u1 ((n : ℤ) + g - u1)
            * (X u2 (a + y + (v - g)) - X (n - (x + y + g)) (a + (x + y + g) + (v - g)))
          + zEntry Y u2 ((n : ℤ) + g - u2)
            * (X u1 (a + x + (v - g)) - X (n - (x + y + g)) (a + (x + y + g) + (v - g))))
      = -(∑ g ∈ range (v + 1), -(zEntry Y u2 ((n : ℤ) + g - u2) * X u1 (a + x + (v - g)))
        + ∑ g ∈ range (v + 1), -(zEntry Y u1 ((n : ℤ) + g - u1) * X u2 (a + y + (v - g)))
        + ∑ g ∈ range (v + 1),
          (zEntry Y u1 ((n : ℤ) + g - u1) + zEntry Y u2 ((n : ℤ) + g - u2))
            * X (n - (x + y + g)) (a + (x + y + g) + (v - g))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun g _ => by ring
  rw [total]
  linear_combination -eq

/-- The hypotheses on the tied comparison at a grade `v < d`: the leading diagonal on `d`, the
grades through `v` only at caps `{d, n - d + g}` with `a < g`, and grade `a + v` only on the row
or column `d`. -/
structure TiedArrays (d n a v N : ℕ) (X Y : ℕ → ℕ → K) : Prop extends SiteArrays d n a N X Y where
  v_lt : v < d
  off : ¬d ∣ a + v
  X_below : ∀ x r, x + r < n → X x r = 0
  lead : ∀ x y, x + y = n → Y x y ≠ 0 → d ∣ x
  caps : ∀ x y g, 0 < g → g ≤ v → x + y = n + g → Y x y ≠ 0 → a < g ∧ (x = d ∨ y = d)
  top : ∀ x y, x + y = n + a + v → Y x y ≠ 0 → x = d ∨ y = d

/-- **The two-split equation of `subsec:tied-first`**, at ages `i`, `j`: before the sum `M - 1`
unconditionally, and at it when both old legs are inactive. -/
theorem tied_split {v M i j : ℕ} (h : TiedArrays d n a v N X Y) (nM : n = M * d)
    (iM : i + 2 ≤ M) (jM : j + 2 ≤ M) (ij : i + j + 1 ≤ M)
    (old : i + j + 2 ≤ M ∨ X (n - i * d) (i * d) = 0 ∧ X (n - j * d) (j * d) = 0) :
    (zEntry Y (n - i * d : ℕ) (i * d : ℕ) + zEntry Y (n - j * d : ℕ) (j * d : ℕ))
        * X (n - (i + j) * d) (a + (i + j) * d + v)
      = zEntry Y (n - i * d : ℕ) (i * d : ℕ) * X (n - j * d) (a + j * d + v)
        + zEntry Y (n - j * d : ℕ) (j * d : ℕ) * X (n - i * d) (a + i * d + v) := by
  have d0 : 0 < d := lt_trans h.a_pos h.a_lt
  have := h.v_lt
  have := h.a_lt
  have := h.a_pos
  have mono : ∀ k l : ℕ, k ≤ l → k * d ≤ l * d := fun k l c => Nat.mul_le_mul_right d c
  have m2 : ∀ k, k + 2 ≤ M → k * d + 2 * d ≤ n := fun k c => by
    have := mono (k + 2) M c
    rw [Nat.add_mul] at this
    omega
  have i2 := m2 i iM
  have j2 := m2 j jM
  have ij1 : i * d + j * d + d ≤ n := by
    have := mono (i + j + 1) M ij
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
    omega
  set x := i * d with hx
  set y := j * d with hy
  have dx : d ∣ x := dvd_mul_left d i
  have dy : d ∣ y := dvd_mul_left d j
  have room : x + y + v ≤ n := by omega
  have off3 : ¬d ∣ a + v + x + y := fun c => by
    rw [show a + v + x + y = (a + v) + (x + y) by omega] at c
    exact h.off ((Nat.dvd_add_left (dvd_add dx dy)).1 c)
  -- no positive grade through `v` meets the three legs
  have nocap : ∀ g, 0 < g → g ≤ v → ∀ s, s = n - x ∨ s = n - y ∨ s = a + v + x + y →
      zEntry Y ((n : ℤ) + g - s) s = 0 := by
    intro g g0 gv s hs
    unfold zEntry
    split_ifs with c
    swap
    · rfl
    by_contra ne
    rw [Int.toNat_natCast] at ne
    have sle : s ≤ n + g := by omega
    rw [show ((n : ℤ) + g - s).toNat = n + g - s by omega] at ne
    obtain ⟨ag, cap⟩ := h.caps _ _ g g0 gv (by omega) ne
    have grid : ∀ z, d ∣ z → z + 2 * d ≤ n → s = n - z → False := by
      intro z dz zn e
      rcases cap with c | c
      swap
      · omega
      have := Nat.eq_zero_of_dvd_of_lt dz (by omega : z < d)
      omega
    rcases hs with rfl | rfl | rfl
    · exact grid x dx (by omega) rfl
    · exact grid y dy (by omega) rfl
    · rcases cap with c | c
      swap
      · exact off3 (c ▸ dvd_rfl)
      · -- the third leg at `n - d + g`
        have e : a + v - g = n - d - x - y := by omega
        have : d ∣ a + v - g := by
          rw [e]
          exact Nat.dvd_sub (Nat.dvd_sub (Nat.dvd_sub h.d_n dvd_rfl) dx) dy
        have := Nat.eq_zero_of_dvd_of_lt this (by omega)
        omega
  have grade : ∀ g ≤ v, ∀ s, s = n - x ∨ s = n - y ∨ s = a + v + x + y →
      zEntry Y ((n : ℤ) + g - s) s ≠ 0 → d ∣ g ∧ d ∣ s := by
    intro g gv s hs ne
    rcases Nat.eq_zero_or_pos g with rfl | g0
    swap
    · exact absurd (nocap g g0 gv s hs) ne
    refine ⟨dvd_zero d, ?_⟩
    unfold zEntry at ne
    split_ifs at ne with c
    swap
    · exact absurd rfl ne
    rw [Int.toNat_natCast, show ((n : ℤ) + (0 : ℕ) - s).toNat = n - s by omega] at ne
    have := Nat.dvd_sub h.d_n (h.lead (n - s) s (by omega) ne)
    rwa [show n - (n - s) = s by omega] at this
  have eq := h.toSiteArrays.tie_square h.X_below dx dy room h.off grade
  -- only the grade `0` survives
  have vanish : ∀ g, 0 < g → g ≤ v → ∀ s, s = n - x ∨ s = n - y →
      zEntry Y s ((n : ℤ) + g - s) = 0 := by
    intro g g0 gv s hs
    rw [zEntry_skew h.Y_skew, nocap g g0 gv s (hs.imp id Or.inl), neg_zero]
  rw [sum_range_succ', sum_eq_zero fun g hg => ?_, zero_add] at eq
  swap
  · have := mem_range.1 hg
    rw [vanish (g + 1) (by omega) (by omega) _ (Or.inl rfl),
      vanish (g + 1) (by omega) (by omega) _ (Or.inr rfl), zero_mul, zero_mul, add_zero]
  -- the old terms
  have oldz : ∀ i j : ℕ, i + 2 ≤ M → j + 2 ≤ M → i + j + 1 ≤ M →
      (i + j + 2 ≤ M ∨ X (n - i * d) (i * d) = 0) → oldTerm X Y n a v (i * d) (j * d) = 0 := by
    intro i j iM jM ij c
    unfold oldTerm
    rcases c with c | c
    swap
    · rw [c, zero_mul]
    have i2 := m2 i iM
    have j2 := m2 j jM
    have ij2 : i * d + j * d + 2 * d ≤ n := by
      have := mono (i + j + 2) M c
      rw [Nat.add_mul, Nat.add_mul] at this
      omega
    have di : d ∣ i * d := dvd_mul_left d i
    have dj : d ∣ j * d := dvd_mul_left d j
    have no : ∀ p q : ℕ, p + q = n + a + v → p ≠ d → q ≠ d → Y p q = 0 := by
      intro p q s pd qd
      by_contra ne
      rcases h.top p q s ne with c | c
      · exact pd c
      · exact qd c
    have first : zEntry Y ((n : ℤ) - (i * d : ℕ) - (j * d : ℕ))
        (a + v + i * d + j * d : ℕ) = 0 := by
      unfold zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((n : ℤ) - (i * d : ℕ) - (j * d : ℕ)).toNat = n - i * d - j * d by omega]
      refine no _ _ (by omega) (by omega) fun c => h.off ?_
      have e : a + v = d - i * d - j * d := by omega
      have le : i * d + j * d ≤ d := by omega
      rw [e]
      exact Nat.dvd_sub (Nat.dvd_sub dvd_rfl di) dj
    have second : zEntry Y ((a : ℤ) + v + (j * d : ℕ)) (n - j * d : ℕ) = 0 := by
      unfold zEntry
      rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast,
        show ((a : ℤ) + v + (j * d : ℕ)).toNat = a + v + j * d by omega]
      refine no _ _ (by omega) (fun c => h.off ?_) (by omega)
      have e : a + v = d - j * d := by omega
      rw [e]
      exact Nat.dvd_sub dvd_rfl dj
    rw [first, second, add_zero, mul_zero]
  have z1 := oldz i j iM jM ij (old.imp id And.left)
  have z2 := oldz j i jM iM (by omega) (old.imp (fun c => by omega) And.right)
  rw [← hx, ← hy] at z1 z2
  rw [z1, z2, add_zero] at eq
  have lead0 : ∀ s : ℕ, s ≤ n → zEntry Y s ((n : ℤ) + (0 : ℕ) - s) = zEntry Y s (n - s : ℕ) := by
    intro s sn
    congr 1
    omega
  rw [lead0 _ (Nat.sub_le _ _), lead0 _ (Nat.sub_le _ _)] at eq
  have flip : ∀ k : ℕ, k * d ≤ n → zEntry Y (n - k * d : ℕ) (n - (n - k * d) : ℕ)
      = zEntry Y (n - k * d : ℕ) (k * d : ℕ) := fun k c => by
    rw [Nat.sub_sub_self c]
  rw [flip i (by omega), flip j (by omega), ← hx, ← hy] at eq
  have e : (i + j) * d = x + y := by rw [Nat.add_mul]
  rw [e]
  simp only [Nat.sub_zero] at eq
  linear_combination -eq

/-- **The singular shift of `eq:tied-regular`** below `d`, from `eq:polarized`: the grid list of
grade `v` is constant through the last age.  `B` is the leading profile sampled on the grid and
`P` its period; an old leg is active only at multiples of `P`. -/
theorem tied_singular [NeZero (2 : K)] {v M P : ℕ} (h : TiedArrays d n a v N X Y)
    (nM : n = M * d) (three : 3 ≤ P) (PM : P ∣ M) (long : P < M) {B : ℤ → K}
    (sample : ∀ i ≤ M, B i = zEntry Y (n - i * d : ℕ) (i * d : ℕ)) (odd : ∀ x, B (-x) = -B x)
    (periodic : ∀ x, B (x + P) = B x) (first : B 1 ≠ 0)
    (active : ∀ i ≤ M, X (n - i * d) (i * d) ≠ 0 → P ∣ i) {i : ℕ} (iM : i < M) :
    X (n - i * d) (a + i * d + v) = X n (a + v) := by
  have list : TiedList B (fun i => X (n - i * d) (a + i * d + v)) P M := by
    refine ⟨three, PM, long, odd, periodic, first, fun i j iM jM ij ok => ?_⟩
    rw [sample i (by omega), sample j (by omega)]
    refine tied_split h nM iM jM ij (ok.imp id fun c => ⟨?_, ?_⟩)
    · by_contra ne
      exact c.1 (active i (by omega) ne)
    · by_contra ne
      exact c.2 (active j (by omega) ne)
  have := list.constant iM
  simpa using this

end SiteArrays

/-- The leading profile `0, 1, -1` of period `3`, on the grid of step `3` and total `18`. -/
private def leading (x y : ℕ) : ℚ :=
  if x + y = 18 ∧ 3 ∣ x then (if x % 9 = 3 then 1 else if x % 9 = 6 then -1 else 0) else 0

/-- **The hypotheses of `tied_singular` are satisfiable** with a nonzero leading profile:
`d = 3`, `n = 18`, `a = v = 1`, `X = 0`. -/
theorem tied_witness : SiteArrays.TiedArrays 3 18 1 1 19 (fun _ _ => (0 : ℚ)) leading ∧
    leading (18 - 1 * 3) (1 * 3) ≠ 0 := by
  have skew : ∀ i j, leading i j = -leading j i := by
    intro i j
    unfold leading
    by_cases c : i + j = 18 ∧ 3 ∣ i
    · have c' : j + i = 18 ∧ 3 ∣ j := by omega
      rw [ite_eq_left c, ite_eq_left c']
      rcases (by omega : i % 9 = 0 ∧ j % 9 = 0 ∨ i % 9 = 3 ∧ j % 9 = 6 ∨ i % 9 = 6 ∧ j % 9 = 3)
        with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> norm_num [p, q]
    · have c' : ¬(j + i = 18 ∧ 3 ∣ j) := by omega
      rw [ite_eq_right c, ite_eq_right c', neg_zero]
  have supp : ∀ x y, leading x y ≠ 0 → x + y = 18 ∧ 3 ∣ x := by
    intro x y ne
    by_contra c
    exact ne (ite_eq_right c)
  have zero : ∀ x y : ℕ, x + y ≠ 18 → leading x y = 0 := fun x y c =>
    ite_eq_right fun d => c d.1
  refine ⟨⟨⟨⟨fun _ _ => neg_zero.symm, skew, fun _ _ _ _ _ _ => by simp [EquationsEarly.polTerm],
    fun x y c => zero x y (by omega)⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => rfl, fun _ _ _ c => absurd rfl c⟩, by norm_num, by norm_num, fun _ _ _ => rfl,
    fun x y _ ne => (supp x y ne).2, fun x y g g0 _ s ne => ?_, fun x y s ne => ?_⟩, ?_⟩
  · have := (supp x y ne).1
    omega
  · have := (supp x y ne).1
    omega
  · norm_num [leading]

end SkewExistenceAyb.FirstGrid
