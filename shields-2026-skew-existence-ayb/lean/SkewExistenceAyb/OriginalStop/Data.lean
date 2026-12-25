/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Periods.FirstMean

/-!
# The data of `lem:original-stop`

The tables and support facts of `eq:first-lower-data`, with the periodicity of the lists `C^w`
and the reflections used throughout the induction.

The trial divisor is `q`, the older spacing `L = q ℓ`, the older period `p = L P`, and `H = q h`.
The cycle `qℤ/pℤ` is `ZMod (ℓ * P)`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The data of `eq:first-lower-data` used through the grade `R`, with the trial divisor `q`, the
least first-column support `Q`, the leading cycle `c` and a class `j₀` where it does not vanish. -/
structure StopData (X Y : ℕ → ℕ → K) (n e a H Q R q ℓ P h j0 : ℕ) (c : ZMod ℓ → K) : Prop where
  X_skew : ∀ u v, X u v = -X v u
  Y_skew : ∀ u v, Y u v = -Y v u
  X_zero : ∀ u, X u 0 = 0
  Y_zero : ∀ u, Y u 0 = 0
  X_low : ∀ u v, u + v < n - H → X u v = 0
  Y_low : ∀ u v, u + v < n → Y u v = 0
  /-- `eq:polarized` on the box of span `n + e`. -/
  pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
    (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
      + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
      + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
        + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0
  q_pos : 0 < q
  H_pos : 0 < H
  H_le : H ≤ n
  H_eq : H = q * h
  /-- The older period divides `m = n - H`. -/
  p_m : q * (ℓ * P) ∣ n - H
  p_Q : q * (ℓ * P) ∣ Q
  Q_pos : 0 < Q
  m_big : 2 * Q + q * (ℓ * P) ≤ n - H
  /-- The first column `a_u = X_{m-u,u}` vanishes below `Q`. -/
  col_low : ∀ u < Q, X (n - H - u) u = 0
  col_Q : ∀ u, X (n - H - u) u ≠ 0 → X (n - H - Q) Q ≠ 0
  /-- The normalization at the column `Q`: its higher entries have orders on `p`. -/
  col_period : ∀ y, 0 < y → y < H + a → X (n - H - Q) (Q + y) ≠ 0 → q * (ℓ * P) ∣ y
  a_le : a ≤ e
  e_lt : e < a + q
  e_lt_L : e < q * ℓ
  a_lt : a < q * ℓ
  R_lt : R < q * ℓ
  R_old : R < H + a
  /-- Before the age `a` both indices of `X'` are on `L`. -/
  old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → q * ℓ ∣ u ∧ q * ℓ ∣ v
  /-- The grid of `Y'` through the grade `R`. -/
  grid : ∀ u v, Y u v ≠ 0 → u + v ≤ n + R → q ∣ u ∧ q ∣ v
  /-- The leading list is the cycle `c`, with its blanks, away from the two axes and from the
  simultaneous `L`-pairs when `H` is on `L`. -/
  leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (q : ℤ) ∣ s →
    (¬((q * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
    tabC Y n 0 s = c ((s / q : ℤ) : ZMod ℓ)
  /-- The period `p` of the older lists `C^w` on the positions off `H` modulo `L`, and from the
  cost `L` on also off `-w`: `eq:old-regular`, produced in `OlderSafePeriods.lean`. -/
  periodSafe : ∀ w, 1 ≤ w → w < H + a → ∀ s : ℤ, -(e : ℤ) ≤ s → s + (q * (ℓ * P) : ℕ) ≤ n →
    s + (q * (ℓ * P) : ℕ) + w ≤ n + e → s + w ≠ 0 →
    ¬((q * ℓ : ℕ) : ℤ) ∣ s - H → (w < q * ℓ ∨ ¬((q * ℓ : ℕ) : ℤ) ∣ w + s) →
    tabC Y n w (s + (q * (ℓ * P) : ℕ)) = tabC Y n w s
  /-- The period `p` of the lists `C^w`, `w ≤ R`, on the grid below the axis, except on the
  simultaneous `p`-pairs. -/
  periodGrid : ∀ w, 1 ≤ w → w ≤ R → ∀ s : ℤ, -(e : ℤ) ≤ s → s + (q * (ℓ * P) : ℕ) < n →
    s + (q * (ℓ * P) : ℕ) + w ≤ n + e → s + w ≠ 0 →
    (q : ℤ) ∣ s →
    ¬(((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((q * (ℓ * P) : ℕ) : ℤ) ∣ s + w) →
    tabC Y n w (s + (q * (ℓ * P) : ℕ)) = tabC Y n w s
  /-- `eq:fixed-first-anchor`. -/
  anchor : ∀ r ≤ R, ¬q ∣ a + r → tabZ X n a r (H + Q) = tabZ X n a r H
  odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x
  least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0
  j0_lt : j0 + R < q * ℓ
  q_j0 : q ∣ j0
  c_j0 : c ((j0 / q : ℕ) : ZMod ℓ) ≠ 0
  j0_zero : c 0 ≠ 0 → j0 = 0

/-- A position off `H` modulo `L`. -/
def Safe (q ℓ H : ℕ) (s : ℤ) : Prop := ¬((q * ℓ : ℕ) : ℤ) ∣ s - H

/-- The point of the cycle `qℤ/pℤ` under a position on `q`. -/
def cls (q M : ℕ) (s : ℤ) : ZMod M := ((s / q : ℤ) : ZMod M)

/-- The list `Z^t` at the positive representatives. -/
def cycW (X : ℕ → ℕ → K) (n a q M t : ℕ) (g : ZMod M) : K := tabZ X n a t (siteRep q g)

/-- The list `C^w` at the positive representatives. -/
def cycV (Y : ℕ → ℕ → K) (n q M w : ℕ) (g : ZMod M) : K := tabC Y n w (siteRep q g)

/-- The lists `C^w` on the cycle, with the leading list completed by its cycle `c`. -/
def listC {ℓ : ℕ} (Y : ℕ → ℕ → K) (n q M : ℕ) (c : ZMod ℓ → K) (w : ℕ) (g : ZMod M) : K :=
  if w = 0 then c (g.val : ZMod ℓ) else cycV Y n q M w g

/-- A step `p` on an interval identifies congruent positions. -/
theorem eq_of_step {α : Type*} {p : ℤ} (p0 : 0 < p) (F : ℤ → α) (lo hi : ℤ) (S : ℤ → Prop)
    (hS : ∀ s t, p ∣ s - t → (S s ↔ S t))
    (step : ∀ t, lo ≤ t → t + p ≤ hi → S t → F (t + p) = F t)
    {s s' : ℤ} (h1 : lo ≤ s) (h2 : s ≤ hi) (h3 : lo ≤ s') (h4 : s' ≤ hi) (dv : p ∣ s - s')
    (hs : S s) : F s = F s' := by
  have up : ∀ s s' : ℤ, lo ≤ s → s' ≤ hi → s ≤ s' → p ∣ s' - s → S s → F s' = F s := by
    intro s s' h1 h4 le dv hs
    obtain ⟨k, hk⟩ := dv
    have k0 : 0 ≤ k := by
      by_contra h
      have : p * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) p0.le
      omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have key : ∀ j : ℕ, j ≤ k → F (s + p * j) = F s := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have e : s + p * ((j + 1 : ℕ) : ℤ) = (s + p * j) + p := by push_cast; ring
        have le : s + p * j + p ≤ hi := by
          have : p * ((j : ℤ) + 1) ≤ p * k := mul_le_mul_of_nonneg_left (by omega) p0.le
          rw [mul_add, mul_one] at this
          omega
        have nn := mul_nonneg p0.le (Int.natCast_nonneg j)
        rw [e, step _ (by omega) le ((hS _ s (by simp)).2 hs), ih (by omega)]
    have := key k le_rfl
    rwa [show s + p * (k : ℤ) = s' by omega] at this
  rcases le_total s s' with le | le
  · exact (up s s' h1 h4 le (by simpa using dv.neg_right) hs).symm
  · exact up s' s h3 h2 le dv ((hS _ _ dv).1 hs)

namespace StopData

variable {X Y : ℕ → ℕ → K} {n e a H Q R q ℓ P h j0 : ℕ} {c : ZMod ℓ → K}
  [NeZero ℓ] [NeZero P]

theorem numbers (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    q ≤ q * ℓ ∧ q * ℓ ≤ q * (ℓ * P) ∧ q * (ℓ * P) ≤ Q ∧ 3 * (q * (ℓ * P)) + H ≤ n ∧
      0 < q * (ℓ * P) := by
  have hℓ := NeZero.pos ℓ
  have hP := NeZero.pos P
  have p0 : 0 < q * (ℓ * P) := Nat.mul_pos D.q_pos (Nat.mul_pos hℓ hP)
  have pQ : q * (ℓ * P) ≤ Q := Nat.le_of_dvd D.Q_pos D.p_Q
  have := D.m_big
  have := D.H_le
  refine ⟨Nat.le_mul_of_pos_right q hℓ, Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right ℓ hP),
    pQ, by omega, p0⟩

theorem L_p (_ : StopData X Y n e a H Q R q ℓ P h j0 c) :
    ((q * ℓ : ℕ) : ℤ) ∣ ((q * (ℓ * P) : ℕ) : ℤ) :=
  Int.natCast_dvd_natCast.2 (mul_dvd_mul_left q (dvd_mul_right ℓ P))

theorem q_L (_ : StopData X Y n e a H Q R q ℓ P h j0 c) : (q : ℤ) ∣ ((q * ℓ : ℕ) : ℤ) :=
  Int.natCast_dvd_natCast.2 (dvd_mul_right q ℓ)

theorem q_p (D : StopData X Y n e a H Q R q ℓ P h j0 c) : (q : ℤ) ∣ ((q * (ℓ * P) : ℕ) : ℤ) :=
  D.q_L.trans D.L_p

theorem q_H (D : StopData X Y n e a H Q R q ℓ P h j0 c) : (q : ℤ) ∣ (H : ℤ) :=
  Int.natCast_dvd_natCast.2 (D.H_eq ▸ dvd_mul_right q h)

theorem p_nH (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    ((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - H := by
  have := Int.natCast_dvd_natCast.2 D.p_m
  rwa [Nat.cast_sub D.H_le] at this

theorem q_n (D : StopData X Y n e a H Q R q ℓ P h j0 c) : q ∣ n := by
  have h1 := dvd_add (D.q_p.trans D.p_nH) D.q_H
  rw [sub_add_cancel] at h1
  exact Int.natCast_dvd_natCast.1 h1

theorem L_nH (D : StopData X Y n e a H Q R q ℓ P h j0 c) :
    ((q * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - H :=
  D.L_p.trans D.p_nH

/-- A position off `q` is safe. -/
theorem safe_of_off (D : StopData X Y n e a H Q R q ℓ P h j0 c) {s : ℤ} (hs : ¬(q : ℤ) ∣ s) :
    Safe q ℓ H s := fun c => hs <| by
  have := dvd_add (D.q_L.trans c) D.q_H
  simpa using this

theorem safe_congr (D : StopData X Y n e a H Q R q ℓ P h j0 c) {s t : ℤ}
    (dv : ((q * (ℓ * P) : ℕ) : ℤ) ∣ s - t) : Safe q ℓ H s ↔ Safe q ℓ H t := by
  unfold Safe
  have := D.L_p.trans dv
  rw [show s - (H : ℤ) = (s - t) + (t - H) by ring]
  exact not_congr (dvd_add_right this)

theorem safe_iff (D : StopData X Y n e a H Q R q ℓ P h j0 c) {s : ℤ} (qs : (q : ℤ) ∣ s) :
    Safe q ℓ H s ↔ ((s / q : ℤ) : ZMod ℓ) ≠ (h : ZMod ℓ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast D.q_pos.ne'
  obtain ⟨t, rfl⟩ := qs
  rw [Int.mul_ediv_cancel_left _ hq]
  refine not_congr ?_
  rw [D.H_eq]
  push_cast
  rw [← mul_sub, mul_dvd_mul_iff_left hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero

theorem rep_cls (_ : StopData X Y n e a H Q R q ℓ P h j0 c) {s : ℤ} (qs : (q : ℤ) ∣ s) :
    ((q * (ℓ * P) : ℕ) : ℤ) ∣ s - siteRep q (cls q (ℓ * P) s) := by
  have := siteRep_intCast (q := q) (M := ℓ * P) (s / q)
  rwa [Int.mul_ediv_cancel' qs] at this

theorem rep_bounds (D : StopData X Y n e a H Q R q ℓ P h j0 c) (g : ZMod (ℓ * P)) :
    0 < siteRep q g ∧ siteRep q g ≤ (q * (ℓ * P) : ℕ) ∧ (q : ℤ) ∣ siteRep q g :=
  siteRep_bounds D.q_pos g

theorem cls_add (D : StopData X Y n e a H Q R q ℓ P h j0 c) {s t : ℤ} (hs : (q : ℤ) ∣ s) :
    cls q (ℓ * P) (s + t) = cls q (ℓ * P) s + cls q (ℓ * P) t := by
  unfold cls
  rw [Int.add_ediv_of_dvd_left hs, Int.cast_add]

theorem cls_mul (D : StopData X Y n e a H Q R q ℓ P h j0 c) (t : ℤ) :
    cls q (ℓ * P) (q * t) = (t : ZMod (ℓ * P)) := by
  unfold cls
  rw [Int.mul_ediv_cancel_left]
  exact_mod_cast D.q_pos.ne'

theorem cls_add_p (D : StopData X Y n e a H Q R q ℓ P h j0 c) {s : ℤ} (hs : (q : ℤ) ∣ s) :
    cls q (ℓ * P) (s + (q * (ℓ * P) : ℕ)) = cls q (ℓ * P) s := by
  rw [D.cls_add hs, Nat.cast_mul q, D.cls_mul, Int.cast_natCast, ZMod.natCast_self, add_zero]

theorem cls_rep (D : StopData X Y n e a H Q R q ℓ P h j0 c) (g : ZMod (ℓ * P)) :
    cls q (ℓ * P) (siteRep q g) = g := by
  unfold siteRep
  rw [D.cls_mul]
  split_ifs with h0
  · rw [Int.cast_natCast, ZMod.natCast_self, (ZMod.val_eq_zero g).1 h0]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `C^w_t = -C^w_{n-w-t}`. -/
theorem C_reflect (D : StopData X Y n e a H Q R q ℓ P h j0 c) (w : ℕ) (t : ℤ) :
    tabC Y n w t = -tabC Y n w (n - w - t) := by
  unfold tabC
  rw [zent_skew D.Y_skew]
  congr 2 <;> ring

/-- `Z^t_{n-a-t-k} = -Z^t_k`. -/
theorem Z_reflect (D : StopData X Y n e a H Q R q ℓ P h j0 c) (t : ℕ) (k : ℤ) :
    tabZ X n a t (n - a - t - k) = -tabZ X n a t k := by
  unfold tabZ
  rw [zent_skew D.X_skew]
  congr 2 <;> ring

/-- The support of `C^w` for `w ≤ R`. -/
theorem C_support (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ} (hw : w ≤ R) {s : ℤ}
    (c0 : tabC Y n w s ≠ 0) : (q : ℤ) ∣ s ∧ q ∣ w := by
  unfold tabC zent at c0
  split_ifs at c0 with c1
  swap
  · exact absurd rfl c0
  obtain ⟨c1, c2⟩ := c1
  obtain ⟨h1, h2⟩ := D.grid _ _ c0 (by omega)
  have hn : (q : ℤ) ∣ n := Int.natCast_dvd_natCast.2 D.q_n
  have a1 := Int.natCast_dvd_natCast.2 h1
  have a2 := Int.natCast_dvd_natCast.2 h2
  rw [Int.toNat_of_nonneg c1] at a1
  rw [Int.toNat_of_nonneg c2] at a2
  have hs : (q : ℤ) ∣ s := by simpa using dvd_sub hn a1
  exact ⟨hs, Int.natCast_dvd_natCast.1 (by simpa using dvd_sub a2 hs)⟩

theorem C0_cycle (_ : StopData X Y n e a H Q R q ℓ P h j0 c) (t : ℤ) :
    listC Y n q (ℓ * P) c 0 (t : ZMod (ℓ * P)) = c (t : ZMod ℓ) := by
  rw [listC, ite_eq_left rfl]
  congr 1
  have h1 := ZMod.val_intCast (n := ℓ * P) t
  have h2 : (ℓ : ℤ) ∣ ((ℓ * P : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_right ℓ P)
  rw [← Int.cast_natCast, h1]
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (h2.trans ?_)
  exact Int.dvd_self_sub_emod

theorem h_ne [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) (c0 : c 0 ≠ 0) :
    (h : ZMod ℓ) ≠ 0 := fun h0 => c0 <| by
  have h1 := D.odd 0
  rw [h0, sub_self] at h1
  have : (2 : K) * c 0 = 0 := by linear_combination h1
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- The literal zero of `C^w` at the axis `-w`. -/
theorem C_axis (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ} {t : ℤ} (h0 : t + w = 0) :
    tabC Y n w t = 0 := by
  unfold tabC zent
  split_ifs with c1
  · rw [h0, Int.toNat_zero, D.Y_zero]
  · rfl

/-- A list `C^w`, `w ≤ R`, takes below the axis the value at the representative. -/
theorem C_rep_grid (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ} (w1 : 1 ≤ w) (hw : w ≤ R)
    {t : ℤ} (t0 : -(e : ℤ) ≤ t) (t1 : t < n) (qt : (q : ℤ) ∣ t)
    (ns : ¬(((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - t ∧ ((q * (ℓ * P) : ℕ) : ℤ) ∣ t + w))
    (tw : t + w ≤ n + e) (tz : t + w ≠ 0) :
    tabC Y n w t = cycV Y n q (ℓ * P) w (cls q (ℓ * P) t) := by
  obtain ⟨b1, b2, b3⟩ := D.rep_bounds (cls q (ℓ * P) t)
  obtain ⟨qL, Lp, -, size, p0⟩ := D.numbers
  have := D.H_pos
  have keep : ∀ x y : ℤ, ((q * (ℓ * P) : ℕ) : ℤ) ∣ x - y →
      ((((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - x ∧ ((q * (ℓ * P) : ℕ) : ℤ) ∣ x + w) ↔
        (((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - y ∧ ((q * (ℓ * P) : ℕ) : ℤ) ∣ y + w)) := by
    intro x y dv
    refine and_congr (dvd_iff_dvd_of_dvd_sub ?_) (dvd_iff_dvd_of_dvd_sub ?_)
    · rw [show (n : ℤ) - x - (n - y) = -(x - y) by ring]
      exact dv.neg_right
    · rwa [show x + w - (y + w) = x - y by ring]
  have pZ : (0 : ℤ) < ((q * (ℓ * P) : ℕ) : ℤ) := by exact_mod_cast p0
  have := D.R_old
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have size' := D.m_big
  have wR : w ≤ n := by omega
  -- the chain of steps stays off the axis `-w`
  have := D.e_lt_L
  have wp : w < q * (ℓ * P) := by omega
  obtain ⟨lo, lo0, lot, lor, hlo⟩ : ∃ lo : ℤ, -(e : ℤ) ≤ lo ∧ lo ≤ t ∧
      lo ≤ siteRep q (cls q (ℓ * P) t) ∧
      (((q * (ℓ * P) : ℕ) : ℤ) ∣ t + w → 0 < lo) := by
    by_cases axis : ((q * (ℓ * P) : ℕ) : ℤ) ∣ t + w
    · have : 0 < t := by
        by_contra c1
        obtain ⟨k, hk⟩ := axis
        have k1 : -1 < k := by
          by_contra c2
          have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
            (Int.natCast_nonneg (q * (ℓ * P)))
          omega
        have k2 : k < 1 := by
          by_contra c2
          have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
            (Int.natCast_nonneg (q * (ℓ * P)))
          omega
        obtain rfl : k = 0 := by omega
        rw [mul_zero] at hk
        exact tz hk
      exact ⟨1, by omega, by omega, by omega, fun _ => one_pos⟩
    · exact ⟨-(e : ℤ), le_rfl, t0, by omega, fun c1 => absurd c1 axis⟩
  refine eq_of_step pZ (tabC Y n w) lo (min ((n : ℤ) - 1) (n + e - w))
    (fun s => (q : ℤ) ∣ s ∧
      ¬(((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((q * (ℓ * P) : ℕ) : ℤ) ∣ s + w) ∧
      (((q * (ℓ * P) : ℕ) : ℤ) ∣ s + w → 0 < lo))
    (fun x y dv => ?_) (fun u u0 u1 hu => ?_) (s' := siteRep q (cls q (ℓ * P) t)) (s := t)
    (by omega) (by omega) lor (by omega) (D.rep_cls qt) ⟨qt, ns, fun c1 => hlo c1⟩
  · have key : ((q * (ℓ * P) : ℕ) : ℤ) ∣ x + w ↔ ((q * (ℓ * P) : ℕ) : ℤ) ∣ y + w :=
      dvd_iff_dvd_of_dvd_sub (by rwa [show x + w - (y + w) = x - y by ring])
    exact and_congr (dvd_iff_dvd_of_dvd_sub (D.q_p.trans dv))
      (and_congr (not_congr (keep x y dv)) (imp_congr key Iff.rfl))
  · refine D.periodGrid w w1 hw u (by omega) (by omega) (by omega) (fun c1 => ?_) hu.1 hu.2.1
    have := hu.2.2 (by rw [c1]; exact dvd_zero _)
    omega

/-- A list `C^w`, `0 < w < H + a`, takes equal values at congruent safe positions of the whole
box, when the reflected positions are safe too. -/
theorem C_congr (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ} (w1 : 1 ≤ w)
    (hw : w < H + a) {x y : ℤ} (x0 : -(e : ℤ) ≤ x) (x1 : x + w ≤ n + e) (y0 : -(e : ℤ) ≤ y)
    (y1 : y + w ≤ n + e) (dv : ((q * (ℓ * P) : ℕ) : ℤ) ∣ x - y) (sx : Safe q ℓ H x)
    (rx : ¬((q * ℓ : ℕ) : ℤ) ∣ w + x) : tabC Y n w x = tabC Y n w y := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have pZ : (0 : ℤ) < ((q * (ℓ * P) : ℕ) : ℤ) := by exact_mod_cast p0
  have := D.a_le
  have := D.e_lt_L
  have := D.a_lt
  refine eq_of_step (p := ((q * (ℓ * P) : ℕ) : ℤ)) pZ (tabC Y n w) (-(e : ℤ)) (n + e - w)
    (fun s => Safe q ℓ H s ∧ ¬((q * ℓ : ℕ) : ℤ) ∣ w + s) (fun s t dv => ?_)
    (fun t t0 t1 ht => ?_) x0 (by omega) y0 (by omega) dv ⟨sx, rx⟩
  · refine and_congr (D.safe_congr dv) (not_congr ?_)
    rw [show (w : ℤ) + s = (s - t) + (w + t) by ring]
    exact dvd_add_right (D.L_p.trans dv)
  by_cases tn : t + (q * (ℓ * P) : ℕ) ≤ n
  · refine D.periodSafe w w1 hw t t0 tn (by omega) (fun c1 => ht.2 ?_) ht.1 (Or.inr ht.2)
    rw [show (w : ℤ) + t = 0 by omega]
    exact dvd_zero _
  have su : Safe q ℓ H (n - w - t - (q * (ℓ * P) : ℕ)) := fun c => ht.2 <| by
    have := dvd_sub (dvd_sub D.L_nH c) D.L_p
    rwa [show (n : ℤ) - H - (n - w - t - (q * (ℓ * P) : ℕ) - H) - (q * (ℓ * P) : ℕ) = w + t by
      ring] at this
  have uz : n - w - t - (q * (ℓ * P) : ℕ) + (w : ℤ) ≠ 0 := fun c1 => by
    have safe' : Safe q ℓ H (t + (q * (ℓ * P) : ℕ)) := (D.safe_congr (by simp)).2 ht.1
    apply safe'
    rw [show t + (q * (ℓ * P) : ℕ) - H = (n : ℤ) - H by omega]
    exact D.L_nH
  have ur : ¬((q * ℓ : ℕ) : ℤ) ∣ w + (n - w - t - (q * (ℓ * P) : ℕ)) := fun c => ht.1 <| by
    have := dvd_sub (dvd_sub D.L_nH c) D.L_p
    rwa [show (n : ℤ) - H - (w + (n - w - t - (q * (ℓ * P) : ℕ))) - (q * (ℓ * P) : ℕ) = t - H by
      ring] at this
  have := D.periodSafe w w1 hw _ (by omega) (by omega) (by omega) uz su (Or.inr ur)
  rw [sub_add_cancel] at this
  rw [D.C_reflect w t, D.C_reflect w (t + _), this]
  congr 2
  ring

end StopData

end SkewExistenceAyb.OriginalStop
