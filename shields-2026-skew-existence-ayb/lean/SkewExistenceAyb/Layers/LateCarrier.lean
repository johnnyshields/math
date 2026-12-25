/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.LateExtension
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# Extension across the earlier grid, from the coefficient matrices

`lem:late-extension` from `eq:polarized`.  `LateCarrier` is the data of `subsec:earlier-grid` on
the two coefficient matrices: their first diagonals, the grids carried by the layers before the
new one, the earlier `p`-steps and the probe.  `eq:late-full` and the equations at the earlier
totals are coefficients of `eq:polarized`, and `eq:late-anchor` is obtained by a common change of
variable of order `Δ = R + v`, which changes no list entering the other hypotheses.
-/

namespace SkewExistenceAyb.Layers

open Finset
open PowerSeries (coeff)

variable {K : Type*} [Field K]

/-! ### The cost formula of the substitution -/

theorem powC_shift_top (θ : K) {r : ℕ} (hr : 1 ≤ r) (p : ℕ) :
    powC (shift θ r) (p + r) p = p * θ := by
  have dvd : ∀ p : ℕ, (PowerSeries.X : PowerSeries K) ^ (r + 1) ∣
      (1 + PowerSeries.C θ * PowerSeries.X ^ r) ^ p
        - (1 + (p : PowerSeries K) * (PowerSeries.C θ * PowerSeries.X ^ r)) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have e : (1 + PowerSeries.C θ * (PowerSeries.X : PowerSeries K) ^ r) ^ (p + 1)
          - (1 + ((p + 1 : ℕ) : PowerSeries K) * (PowerSeries.C θ * PowerSeries.X ^ r))
          = ((1 + PowerSeries.C θ * PowerSeries.X ^ r) ^ p
              - (1 + (p : PowerSeries K) * (PowerSeries.C θ * PowerSeries.X ^ r)))
            * (1 + PowerSeries.C θ * PowerSeries.X ^ r)
            + PowerSeries.X ^ (r + r) * ((p : PowerSeries K) * PowerSeries.C θ ^ 2) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ, pow_add]
        ring
      rw [e]
      exact dvd_add (ih.mul_right _) ((pow_dvd_pow _ (by omega)).mul_right _)
  have h := PowerSeries.X_pow_dvd_iff.1 (dvd p) r (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [powC, shift_eq, mul_pow, add_comm p r, PowerSeries.coeff_X_pow_mul, h, map_add,
    PowerSeries.coeff_one, if_neg (by omega), zero_add, ← map_natCast (PowerSeries.C (R := K)),
    ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow, if_pos rfl]

/-- **The change of cost `r`.**  A substitution of order `r` adds to each coefficient of total
`m + r` the two derivative terms of the first diagonal. -/
theorem substXY_cost (θ : K) {r m : ℕ} (hr : 1 ≤ r) (M : ℕ → ℕ → K)
    (low : ∀ i j, i + j < m → M i j = 0) (i j : ℕ) (h : i + j = m + r) :
    substXY (shift θ r) M i j = M i j
      + θ * (((i - r : ℕ) : K) * M (i - r) j + ((j - r : ℕ) : K) * M i (j - r)) := by
  have term : ∀ a ∈ range (i + 1), ∀ b ∈ range (j + 1),
      powC (shift θ r) i a * powC (shift θ r) j b * M a b
        = (if a = i then (if b = j then M i j else 0) else 0)
          + (if a = i - r then (if b = j then θ * (((i - r : ℕ) : K) * M (i - r) j) else 0) else 0)
          + (if a = i then (if b = j - r then θ * (((j - r : ℕ) : K) * M i (j - r)) else 0)
              else 0) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    have z1 : ¬ r < i → θ * (((i - r : ℕ) : K) * M (i - r) j) = 0 := fun h => by
      rw [show i - r = 0 by omega, Nat.cast_zero, zero_mul, mul_zero]
    have z2 : ¬ r < j → θ * (((j - r : ℕ) : K) * M i (j - r)) = 0 := fun h => by
      rw [show j - r = 0 by omega, Nat.cast_zero, zero_mul, mul_zero]
    have o1 : a ≠ i - r ∨ b ≠ j ∨ r < i ∨ ¬ r < i := Or.inr (Or.inr (em _))
    have second : ¬(r < i ∧ a + r = i ∧ b = j) →
        (if a = i - r then (if b = j then θ * (((i - r : ℕ) : K) * M (i - r) j) else 0)
          else 0) = 0 := fun h => by
      split_ifs with h1 h2
      · exact z1 fun c => h ⟨c, by omega, h2⟩
      · rfl
      · rfl
    have third : ¬(r < j ∧ a = i ∧ b + r = j) →
        (if a = i then (if b = j - r then θ * (((j - r : ℕ) : K) * M i (j - r)) else 0)
          else 0) = 0 := fun h => by
      split_ifs with h1 h2
      · exact z2 fun c => h ⟨c, h1, by omega⟩
      · rfl
      · rfl
    have first : ¬(a = i ∧ b = j) →
        (if a = i then (if b = j then M i j else 0) else 0) = 0 := fun h => by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ h
      · rfl
      · rfl
    by_cases hab : a + b < m
    · rw [low a b hab, mul_zero, first (by omega), second (by omega), third (by omega), add_zero,
        add_zero]
    by_cases c1 : i < a + r ∧ j < b + r
    · rw [powC_shift θ r c1.1, powC_shift θ r c1.2, second (by omega), third (by omega), add_zero,
        add_zero]
      by_cases h1 : a = i
      · by_cases h2 : b = j
        · rw [if_pos h1.symm, if_pos h2.symm, if_pos h1, if_pos h2, one_mul, one_mul, h1, h2]
        · rw [if_neg (Ne.symm h2), mul_zero, zero_mul, first (by tauto)]
      · rw [if_neg (Ne.symm h1), zero_mul, zero_mul, first (by tauto)]
    by_cases c2 : a + r = i
    · have hb' : b = j := by omega
      have hi : i = a + r := c2.symm
      rw [first (by omega), third (by omega), zero_add, add_zero,
        if_pos (show a = i - r by omega), if_pos hb', show i - r = a by omega, hb']
      conv_lhs => rw [hi, powC_shift_top θ hr a, powC_shift θ r (show j < j + r by omega),
        if_pos rfl]
      ring
    · have ha' : a = i := by omega
      have hj : j = b + r := by omega
      rw [first (by omega), second (by omega), zero_add, zero_add, if_pos ha',
        if_pos (show b = j - r by omega), show j - r = b by omega, ha']
      conv_lhs => rw [hj, powC_shift_top θ hr b, powC_shift θ r (show i < i + r by omega),
        if_pos rfl]
      ring
  unfold substXY
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => term a ha b hb]
  simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (show i - r < i + 1 by omega),
    if_pos (by omega), if_pos (by omega), if_pos (show j - r < j + 1 by omega)]
  ring

/-- A substitution of order `r` leaves the totals below `m + r` unchanged. -/
theorem substXY_cost_low (θ : K) {r m : ℕ} (M : ℕ → ℕ → K)
    (low : ∀ i j, i + j < m → M i j = 0) (i j : ℕ) (h : i + j < m + r) :
    substXY (shift θ r) M i j = M i j := by
  have term : ∀ a ∈ range (i + 1), ∀ b ∈ range (j + 1),
      powC (shift θ r) i a * powC (shift θ r) j b * M a b =
        powC PowerSeries.X i a * powC PowerSeries.X j b * M a b := by
    intro a ha b hb
    rw [mem_range] at ha hb
    by_cases hab : a + b < m
    · rw [low a b hab, mul_zero, mul_zero]
    rw [powC_shift θ r (by omega), powC_shift θ r (by omega), powC_X, powC_X]
  rw [← substXY_X M i j]
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => term a ha b hb

/-! ### The data of `subsec:earlier-grid` on the coefficient matrices -/

/-- The coefficient matrices `X`, `Y` of `subsec:earlier-grid` on the square of exponents at most
`n + e`, `n = m + H`. -/
structure LateCarrier (K : Type*) [Field K] where
  m : ℕ
  H : ℕ
  e : ℕ
  b : ℕ
  l : ℕ
  P : ℕ
  p : ℕ
  t : ℕ
  Q : ℕ
  R : ℕ
  v : ℕ
  j₀ : ℕ
  β : K
  X : ℕ → ℕ → K
  Y : ℕ → ℕ → K
  hbl : b ∣ l
  hlH : l ∣ H
  hlt : l ∣ t
  hlP : l ∣ P
  hPp : P ∣ p
  hpm : p ∣ m
  hpQ : p ∣ Q
  ht : 0 < t
  htl : t + l ≤ P
  hbp : b ≤ p
  hQ : 0 < Q
  hQm : Q + 2 * p ≤ m
  hv : 0 < v
  hvb : v < b
  heb : e < b
  haR : R ≤ H + e
  haR' : H + e < R + b
  hRe : e < R
  hbu : ¬ (b : ℤ) ∣ (R : ℤ) + v - H
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  X_row : ∀ j, X 0 j = 0
  Y_row : ∀ j, Y 0 j = 0
  /-- `eq:polarized`. -/
  polarized : ∀ a ≤ m + H + e, ∀ b ≤ m + H + e, ∀ c ≤ m + H + e,
    (∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q))
      + (∑ q ∈ range (c + 1), X b q * Y (c - q) a + ∑ q ∈ range (b + 1), X q c * Y a (b - q))
      + (∑ q ∈ range (a + 1), X c q * Y (a - q) b + ∑ q ∈ range (c + 1), X q a * Y b (c - q)) = 0
  X_below : ∀ i j, i + j < m → X i j = 0
  Y_below : ∀ i j, i + j < m + H → Y i j = 0
  /-- The first diagonal of `X` lies on the `p`-grid, with least site `Q`. -/
  a_supp : ∀ i j, i + j = m → X i j ≠ 0 → p ∣ i ∧ Q ≤ i ∧ i ≤ m - Q
  aQ : X Q (m - Q) ≠ 0
  /-- The layers before the new one have both exponents on `Π`. -/
  X_layers : ∀ i j, m ≤ i + j → i + j < m + R → X i j ≠ 0 → P ∣ i ∧ P ∣ j
  /-- The layers of `Y` before the lag have both exponents on `l`. -/
  Y_layers : ∀ i j, m + H ≤ i + j → i + j < m + H + t → Y i j ≠ 0 → l ∣ i ∧ l ∣ j

namespace LateCarrier

variable (S : LateCarrier K)

/-- A matrix on the square, extended by zero to all integer exponents. -/
def ext (M : ℕ → ℕ → K) (u v : ℤ) : K :=
  if 0 ≤ u ∧ 0 ≤ v ∧ u ≤ S.m + S.H + S.e ∧ v ≤ S.m + S.H + S.e then M u.toNat v.toNat else 0

/-- `C^z_y = Y_{n-y, y+z}`. -/
def cC (z : ℕ) (y : ℤ) : K := S.ext S.Y ((S.m : ℤ) + S.H - y) (y + z)

/-- `x^w_i = X_{n-i, i-H+w}`. -/
def xx (w : ℕ) (i : ℤ) : K := S.ext S.X ((S.m : ℤ) + S.H - i) (i - S.H + w)

/-- `W_i = X_{n-i, i+a+v}`. -/
def W (i : ℤ) : K := S.ext S.X ((S.m : ℤ) + S.H - i) (i + S.R + S.v - S.H)

theorem ext_nat (M : ℕ → ℕ → K) (u v : ℕ) (hu : u ≤ S.m + S.H + S.e)
    (hv : v ≤ S.m + S.H + S.e) : S.ext M u v = M u v := by
  unfold ext
  rw [if_pos (by omega), Int.toNat_natCast, Int.toNat_natCast]

theorem ext_ne {M : ℕ → ℕ → K} {u v : ℤ} (h : S.ext M u v ≠ 0) :
    ∃ a b : ℕ, (a : ℤ) = u ∧ (b : ℤ) = v ∧ a ≤ S.m + S.H + S.e ∧ b ≤ S.m + S.H + S.e ∧
      M a b ≠ 0 := by
  unfold ext at h
  split_ifs at h with c
  · exact ⟨u.toNat, v.toNat, by omega, by omega, by omega, by omega, h⟩
  · exact absurd rfl h

theorem ext_skew (M : ℕ → ℕ → K) (h : ∀ i j, M i j = -M j i) (u v : ℤ) :
    S.ext M u v = -S.ext M v u := by
  unfold ext
  by_cases c : 0 ≤ u ∧ 0 ≤ v ∧ u ≤ S.m + S.H + S.e ∧ v ≤ S.m + S.H + S.e
  · rw [if_pos c, if_pos (by omega), h]
  · rw [if_neg c, if_neg (by omega), neg_zero]

theorem X_col (i : ℕ) : S.X i 0 = 0 := by rw [S.X_skew, S.X_row, neg_zero]

theorem Y_col (i : ℕ) : S.Y i 0 = 0 := by rw [S.Y_skew, S.Y_row, neg_zero]

theorem cC_skew (z : ℕ) (y : ℤ) : S.cC z y = -S.cC z ((S.m : ℤ) + S.H - y - z) := by
  unfold cC
  rw [S.ext_skew S.Y S.Y_skew]
  congr 2 <;> ring

/-- A sum over the splits of the shared exponent, indexed by the cost of `X`. -/
theorem sum_window (g : ℤ → K) (b r : ℕ) (s : ℤ) (low : ∀ z, z < 0 → g z = 0)
    (high : ∀ z, (b : ℤ) < z → g z = 0) (before : ∀ z, z < s → g z = 0)
    (after : ∀ z, s + r < z → g z = 0) :
    ∑ q ∈ range (b + 1), g q = ∑ w ∈ range (r + 1), g (s + w) := by
  refine sum_bij_ne_zero (fun q _ _ => (q - s : ℤ).toNat) (fun q hq h => ?_)
    (fun q _ h q' _ h' e => ?_) (fun w hw h => ?_) (fun q _ h => ?_)
  · have h1 : s ≤ q := not_lt.1 fun c => h (before _ c)
    have h2 : (q : ℤ) ≤ s + r := not_lt.1 fun c => h (after _ c)
    exact mem_range.2 (by omega)
  · have h1 : s ≤ q := not_lt.1 fun c => h (before _ c)
    have h2 : s ≤ q' := not_lt.1 fun c => h' (before _ c)
    omega
  · have h1 : 0 ≤ s + w := not_lt.1 fun c => h (low _ c)
    have h2 : s + w ≤ b := not_lt.1 fun c => h (high _ c)
    have e : (((s + w).toNat : ℕ) : ℤ) = s + w := Int.toNat_of_nonneg h1
    refine ⟨(s + w).toNat, mem_range.2 (by omega), by rwa [e], by omega⟩
  · have h1 : s ≤ q := not_lt.1 fun c => h (before _ c)
    rw [show s + (((q : ℤ) - s).toNat : ℤ) = q by omega]

/-- The convolution of `eq:polarized` at cost `r` above the two first diagonals. -/
theorem conv (r : ℕ) (a b c : ℕ) (ha : a ≤ S.m + S.H + S.e) (hb : b ≤ S.m + S.H + S.e)
    (hc : c ≤ S.m + S.H + S.e) (hs : (a : ℤ) + b + c = 2 * S.m + S.H + r) :
    ∑ q ∈ range (b + 1), S.X a q * S.Y (b - q) c =
      ∑ w ∈ range (r + 1),
        S.ext S.X a ((S.m : ℤ) + w - a) * S.ext S.Y ((b : ℤ) - (S.m + w - a)) c := by
  set g : ℤ → K := fun z => S.ext S.X a z * S.ext S.Y ((b : ℤ) - z) c with hg
  have eq : ∀ q ∈ range (b + 1), S.X a q * S.Y (b - q) c = g q := by
    intro q hq
    rw [mem_range] at hq
    simp only [hg]
    rw [show (b : ℤ) - q = ((b - q : ℕ) : ℤ) by omega, S.ext_nat _ _ _ ha (by omega),
      S.ext_nat _ _ _ (by omega) hc]
  have zX : ∀ z : ℤ, z < 0 ∨ a + z < S.m → S.ext S.X a z = 0 := by
    intro z h
    by_contra hne
    obtain ⟨u, v, hu, hv, -, -, hm⟩ := S.ext_ne hne
    exact hm (S.X_below _ _ (by omega))
  have zY : ∀ z : ℤ, (b : ℤ) < z ∨ (b : ℤ) - z + c < S.m + S.H →
      S.ext S.Y ((b : ℤ) - z) c = 0 := by
    intro z h
    by_contra hne
    obtain ⟨u, v, hu, hv, -, -, hm⟩ := S.ext_ne hne
    exact hm (S.Y_below _ _ (by omega))
  rw [sum_congr rfl eq, sum_window g b r ((S.m : ℤ) - a)]
  · exact sum_congr rfl fun w _ => by
      simp only [hg]
      rw [show (S.m : ℤ) - a + w = S.m + w - a by ring]
  · intro z h; simp only [hg]; rw [zX z (Or.inl h), zero_mul]
  · intro z h; simp only [hg]; rw [zY z (Or.inl h), mul_zero]
  · intro z h; simp only [hg]; rw [zX z (Or.inr (by omega)), zero_mul]
  · intro z h; simp only [hg]; rw [zY z (Or.inr (by omega)), mul_zero]

/-- The two convolutions of one cyclic term. -/
theorem term (r : ℕ) (i j k : ℤ) (hi : -(S.e : ℤ) ≤ i) (hi' : i ≤ S.m + S.H)
    (hj : -(S.e : ℤ) ≤ j) (hj' : j ≤ S.m + S.H) (hk : -(S.e : ℤ) ≤ k) (hk' : k ≤ S.m + S.H)
    (hs : i + j + k = S.m + 2 * S.H - r) :
    ∑ q ∈ range (((S.m : ℤ) + S.H - k).toNat + 1),
        S.X ((S.m : ℤ) + S.H - i).toNat q
          * S.Y (((S.m : ℤ) + S.H - k).toNat - q) ((S.m : ℤ) + S.H - j).toNat
      + ∑ q ∈ range (((S.m : ℤ) + S.H - i).toNat + 1),
        S.X q ((S.m : ℤ) + S.H - k).toNat
          * S.Y ((S.m : ℤ) + S.H - j).toNat (((S.m : ℤ) + S.H - i).toNat - q)
      = -∑ w ∈ range (r + 1), S.cC (r - w) j * (S.xx w i + S.xx w k) := by
  have ea : ((((S.m : ℤ) + S.H - i).toNat : ℕ) : ℤ) = S.m + S.H - i :=
    Int.toNat_of_nonneg (by omega)
  have eb : ((((S.m : ℤ) + S.H - k).toNat : ℕ) : ℤ) = S.m + S.H - k :=
    Int.toNat_of_nonneg (by omega)
  have ec : ((((S.m : ℤ) + S.H - j).toNat : ℕ) : ℤ) = S.m + S.H - j :=
    Int.toNat_of_nonneg (by omega)
  have second : ∑ q ∈ range (((S.m : ℤ) + S.H - i).toNat + 1),
        S.X q ((S.m : ℤ) + S.H - k).toNat
          * S.Y ((S.m : ℤ) + S.H - j).toNat (((S.m : ℤ) + S.H - i).toNat - q)
      = ∑ q ∈ range (((S.m : ℤ) + S.H - i).toNat + 1),
        S.X ((S.m : ℤ) + S.H - k).toNat q
          * S.Y (((S.m : ℤ) + S.H - i).toNat - q) ((S.m : ℤ) + S.H - j).toNat :=
    sum_congr rfl fun q _ => by
      rw [S.X_skew q, S.Y_skew ((S.m : ℤ) + S.H - j).toNat]; ring
  rw [second,
    S.conv r _ _ _ (by omega) (by omega) (by omega) (by omega),
    S.conv r _ _ _ (by omega) (by omega) (by omega) (by omega),
    ea, eb, ec, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_range] at hw
  have t := S.ext_skew S.Y S.Y_skew
  unfold cC xx
  rw [show (S.m : ℤ) + w - (S.m + S.H - i) = i - S.H + w by ring,
    show (S.m : ℤ) + w - (S.m + S.H - k) = k - S.H + w by ring,
    show (S.m : ℤ) + S.H - k - (i - S.H + w) = j + (r - w : ℕ) by omega,
    show (S.m : ℤ) + S.H - i - (k - S.H + w) = j + (r - w : ℕ) by omega,
    t (j + (r - w : ℕ)) (S.m + S.H - j)]
  ring

/-- **The coefficient of `eq:polarized` at total `m + n + r`.** -/
theorem equation (r : ℕ) (i j k : ℤ) (hi : -(S.e : ℤ) ≤ i) (hi' : i ≤ S.m + S.H)
    (hj : -(S.e : ℤ) ≤ j) (hj' : j ≤ S.m + S.H) (hk : -(S.e : ℤ) ≤ k) (hk' : k ≤ S.m + S.H)
    (hs : i + j + k = S.m + 2 * S.H - r) :
    ∑ w ∈ range (r + 1), (S.xx w i * (S.cC (r - w) j + S.cC (r - w) k)
      + S.xx w j * (S.cC (r - w) k + S.cC (r - w) i)
      + S.xx w k * (S.cC (r - w) i + S.cC (r - w) j)) = 0 := by
  have p := S.polarized ((S.m : ℤ) + S.H - i).toNat (by omega)
    ((S.m : ℤ) + S.H - k).toNat (by omega) ((S.m : ℤ) + S.H - j).toNat (by omega)
  rw [S.term r i j k hi hi' hj hj' hk hk' hs,
    S.term r k i j hk hk' hi hi' hj hj' (by omega),
    S.term r j k i hj hj' hk hk' hi hi' (by omega),
    ← neg_add, ← neg_add, neg_eq_zero, ← sum_add_distrib, ← sum_add_distrib] at p
  rw [← p]
  exact sum_congr rfl fun w _ => by ring

/-! ### The list data -/

/-- The hypotheses of `lem:late-extension` itself: the earlier `p`-steps on the probe class, one
of the two probes and `eq:late-safe`. -/
structure Inputs : Prop where
  C_step : ∀ z, 0 < z → z < S.R → (S.P : ℤ) ∣ (S.R : ℤ) + S.v - z → ∀ y : ℤ,
    (S.P : ℤ) ∣ y - S.j₀ → -(S.e : ℤ) ≤ y → y + S.p ≤ (S.m : ℤ) + S.H + S.e - z →
    S.cC z (y + S.p) = S.cC z y
  probe :
    (S.j₀ = 0 ∧ ¬ S.P ∣ S.H ∧ S.cC 0 0 = 0 ∧
        (∀ j : ℤ, 0 < j → j < (S.m : ℤ) + S.H → (S.P : ℤ) ∣ j → S.cC 0 j = S.β) ∧
        (∀ i : ℤ, 0 < i → i < (S.m : ℤ) + S.H → (S.P : ℤ) ∣ i - S.H → S.cC 0 i = -S.β)) ∨
      (S.j₀ = S.t ∧ ¬ (S.P : ℤ) ∣ (S.t : ℤ) - S.H ∧
        ∀ j : ℤ, 0 < j → j < (S.m : ℤ) + S.H → (S.P : ℤ) ∣ j - S.t → S.cC 0 j = S.β)
  hβ : S.β ≠ 0
  safe : ∀ i : ℤ, 0 < i → i < (S.m : ℤ) + S.H → (S.b : ℤ) ∣ i → ¬ (S.P : ℤ) ∣ i - S.H →
    S.W i = S.W 0

variable {S}

theorem small (S : LateCarrier K) : 0 < S.b ∧ S.b ≤ S.l ∧ S.l ≤ S.P ∧ S.b ≤ S.P ∧ 0 < S.H := by
  have h1 : 0 < S.b := lt_of_le_of_lt (Nat.zero_le _) S.hvb
  have hp : 0 < S.p := lt_of_lt_of_le h1 S.hbp
  have P0 : S.P ≠ 0 := fun e => by
    have := S.hPp
    rw [e, zero_dvd_iff] at this
    omega
  have l0 : S.l ≠ 0 := fun e => by
    have := S.hlP
    rw [e, zero_dvd_iff] at this
    exact P0 this
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero l0) S.hbl
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero P0) S.hlP
  have h4 := S.haR
  have h5 := S.hRe
  exact ⟨h1, h2, h3, h2.trans h3, by omega⟩

theorem Δ_not_dvd (S : LateCarrier K) : ¬ (S.b : ℤ) ∣ (S.R : ℤ) + S.v := fun h =>
  S.hbu (dvd_sub h (Int.natCast_dvd_natCast.2 (dvd_trans S.hbl S.hlH)))

/-- A list of `Y` of cost below the lag is supported on the grid `l`. -/
theorem cC_early (z : ℕ) (hz : z < S.t) (y : ℤ) (h : S.cC z y ≠ 0) :
    (S.l : ℤ) ∣ y ∧ S.l ∣ z := by
  unfold cC at h
  obtain ⟨a, b, ha, hb, -, -, hm⟩ := S.ext_ne h
  have hn : (S.l : ℤ) ∣ (S.m : ℤ) + S.H := by
    have hm' : S.l ∣ S.m := dvd_trans (dvd_trans S.hlP S.hPp) S.hpm
    exact_mod_cast dvd_add hm' S.hlH
  obtain ⟨u, v⟩ := S.Y_layers a b (by omega) (by omega) hm
  have u' : (S.l : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.2 u
  have v' : (S.l : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.2 v
  rw [ha] at u'
  rw [hb] at v'
  have hy : (S.l : ℤ) ∣ y := by
    have := dvd_sub hn u'
    rwa [sub_sub_cancel] at this
  refine ⟨hy, ?_⟩
  have := dvd_sub v' hy
  rw [add_sub_cancel_left] at this
  exact_mod_cast this

/-- The old lists have both exponents on `Π`. -/
theorem x_supp (w : ℕ) (hw : w < S.R) (j : ℤ) (h : S.xx w j ≠ 0) :
    (S.P : ℤ) ∣ j - S.H ∧ S.P ∣ w ∧ 0 < j - S.H + w := by
  unfold xx at h
  obtain ⟨a, b, ha, hb, -, -, hm⟩ := S.ext_ne h
  have hPm : (S.P : ℤ) ∣ (S.m : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans S.hPp S.hpm)
  obtain ⟨u, v⟩ := S.X_layers a b (by omega) (by omega) hm
  have u' : (S.P : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.2 u
  have v' : (S.P : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.2 v
  rw [ha] at u'
  rw [hb] at v'
  have hj : (S.P : ℤ) ∣ j - S.H := by
    have := dvd_sub hPm u'
    rwa [show (S.m : ℤ) - (S.m + S.H - j) = j - S.H by ring] at this
  have hb0 : b ≠ 0 := fun e => hm (by rw [e, S.X_col])
  refine ⟨hj, ?_, by omega⟩
  have := dvd_sub v' hj
  rw [add_sub_cancel_left] at this
  exact_mod_cast this

theorem x_lead (j : ℤ) (h : S.xx 0 j ≠ 0) :
    (S.p : ℤ) ∣ j - S.H ∧ (S.Q : ℤ) ≤ j - S.H ∧ j - S.H ≤ (S.m : ℤ) - S.Q := by
  unfold xx at h
  rw [Nat.cast_zero, add_zero] at h
  obtain ⟨a, b, ha, hb, -, -, hm⟩ := S.ext_ne h
  have hab : a + b = S.m := by omega
  obtain ⟨u, v, w⟩ := S.a_supp a b hab hm
  have hQm := S.hQm
  have hb' : S.p ∣ b := by
    have := Nat.dvd_sub S.hpm u
    rwa [show S.m - a = b by omega] at this
  exact ⟨hb ▸ Int.natCast_dvd_natCast.2 hb', by omega, by omega⟩

theorem x_skew (w : ℕ) (I : ℤ) : S.xx w (S.H + I - w) = -S.xx w ((S.m : ℤ) + S.H - I) := by
  unfold xx
  rw [S.ext_skew S.X S.X_skew]
  congr 2 <;> ring

theorem x_least : S.xx 0 (S.H + S.Q) ≠ 0 := by
  have hQm := S.hQm
  unfold xx
  rw [Nat.cast_zero, add_zero, show (S.m : ℤ) + S.H - (S.H + S.Q) = ((S.m - S.Q : ℕ) : ℤ) by omega,
    add_sub_cancel_left, S.ext_nat _ _ _ (by omega) (by omega), S.X_skew]
  exact neg_ne_zero.2 S.aQ

/-- The old list at a private position vanishes. -/
theorem x_private (w : ℕ) (hw : w < S.R) (j : ℤ) (h : ¬ (S.P : ℤ) ∣ j - S.H) : S.xx w j = 0 :=
  by_contra fun c => h (x_supp w hw j c).1

theorem j0_dvd (hI : S.Inputs) : S.b ∣ S.j₀ := by
  rcases hI.probe with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact dvd_zero _
  · rw [h]; exact dvd_trans S.hbl S.hlt

/-- `eq:late-full`. -/
theorem full (i j : ℤ) (hib : (S.b : ℤ) ∣ i) (hjb : (S.b : ℤ) ∣ j) (hi : -(S.e : ℤ) ≤ i)
    (hi' : i ≤ (S.m : ℤ) + S.H) (hj : -(S.e : ℤ) ≤ j) (hj' : j ≤ (S.m : ℤ) + S.H)
    (hk : -(S.e : ℤ) ≤ (S.m : ℤ) + S.H + S.H - i - j - (S.R + S.v))
    (hk' : (S.m : ℤ) + S.H + S.H - i - j - (S.R + S.v) ≤ S.m + S.H) :
    S.cC 0 i * (S.W j - S.W (i + j)) + S.cC 0 j * (S.W i - S.W (i + j))
      + ∑ w ∈ range S.R, S.xx w i *
          (S.cC (S.R + S.v - w) j - S.cC (S.R + S.v - w) (j + i - S.H + w))
      + ∑ w ∈ range S.R, S.xx w j *
          (S.cC (S.R + S.v - w) i - S.cC (S.R + S.v - w) (i + j - S.H + w)) = 0 := by
  obtain ⟨b0, bl, lP, bP, H0⟩ := S.small
  have hbl' : (S.b : ℤ) ∣ (S.l : ℤ) := Int.natCast_dvd_natCast.2 S.hbl
  have hvt : S.v < S.t := by
    have := Nat.le_of_dvd S.ht S.hlt
    have := S.hvb
    omega
  set k : ℤ := (S.m : ℤ) + S.H + S.H - i - j - (S.R + S.v) with hkd
  have hm : (S.b : ℤ) ∣ (S.m : ℤ) :=
    Int.natCast_dvd_natCast.2 (dvd_trans (dvd_trans S.hbl S.hlP) (dvd_trans S.hPp S.hpm))
  have hH : (S.b : ℤ) ∣ (S.H : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans S.hbl S.hlH)
  have kpriv : ¬ (S.b : ℤ) ∣ k := by
    intro h
    apply S.Δ_not_dvd
    have := dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add hm hH) hH) hib) hjb) h
    rwa [show (S.m : ℤ) + S.H + S.H - i - j - k = S.R + S.v by rw [hkd]; ring] at this
  have old : ∀ w < S.R, S.xx w k = 0 := fun w hw => by
    refine x_private w hw k fun h => kpriv ?_
    have := dvd_add (dvd_trans (Int.natCast_dvd_natCast.2 (dvd_trans S.hbl S.hlP)) h) hH
    rwa [sub_add_cancel] at this
  -- positive costs of `Y` below the lag vanish off the grid
  have Czero : ∀ z < S.t, ∀ y : ℤ, ¬ (S.b : ℤ) ∣ y → S.cC z y = 0 := fun z hz y hy =>
    by_contra fun c => hy (dvd_trans hbl' (cC_early z hz y c).1)
  have Cpos : ∀ z, 0 < z → z < S.b → ∀ y : ℤ, S.cC z y = 0 := fun z z0 zb y =>
    by_contra fun c => by
      have hzt : z < S.t := by
        have := Nat.le_of_dvd S.ht S.hlt
        omega
      have := Nat.le_of_dvd z0 (cC_early z hzt y c).2
      omega
  have Ck : S.cC 0 k = 0 := Czero 0 S.ht k kpriv
  have E := S.equation (S.R + S.v) i j k hi hi' hj hj' hk hk' (by rw [hkd]; push_cast; ring)
  rw [show S.R + S.v + 1 = S.R + (S.v + 1) by ring, sum_range_add] at E
  -- the new layer keeps only its current term
  have new : ∑ s ∈ range (S.v + 1),
        (S.xx (S.R + s) i * (S.cC (S.R + S.v - (S.R + s)) j + S.cC (S.R + S.v - (S.R + s)) k)
          + S.xx (S.R + s) j * (S.cC (S.R + S.v - (S.R + s)) k + S.cC (S.R + S.v - (S.R + s)) i)
          + S.xx (S.R + s) k * (S.cC (S.R + S.v - (S.R + s)) i + S.cC (S.R + S.v - (S.R + s)) j))
      = S.W i * S.cC 0 j + S.W j * S.cC 0 i + S.W k * (S.cC 0 i + S.cC 0 j) := by
    rw [sum_range_succ, sum_eq_zero, zero_add, show S.R + S.v - (S.R + S.v) = 0 by omega, Ck,
      add_zero, zero_add]
    · have e : ∀ y, S.xx (S.R + S.v) y = S.W y := fun y => by
        unfold xx W
        rw [show y - (S.H : ℤ) + ((S.R + S.v : ℕ) : ℤ) = y + S.R + S.v - S.H by push_cast; ring]
      rw [e, e, e]
    · intro s hs
      rw [mem_range] at hs
      have := S.hvb
      rw [show S.R + S.v - (S.R + s) = S.v - s by omega]
      simp only [Cpos (S.v - s) (by omega) (by omega), add_zero, mul_zero]
  have Wk : S.W k = -S.W (i + j) := by
    unfold W
    rw [S.ext_skew S.X S.X_skew]
    congr 2 <;> (rw [hkd]; ring)
  have Cks : ∀ w ≤ S.R + S.v,
      S.cC (S.R + S.v - w) k = -S.cC (S.R + S.v - w) (j + i - S.H + w) := fun w hw => by
    rw [S.cC_skew]
    congr 2
    rw [hkd, Nat.cast_sub hw]
    push_cast
    ring
  have oldsum : ∑ w ∈ range S.R,
        (S.xx w i * (S.cC (S.R + S.v - w) j + S.cC (S.R + S.v - w) k)
          + S.xx w j * (S.cC (S.R + S.v - w) k + S.cC (S.R + S.v - w) i)
          + S.xx w k * (S.cC (S.R + S.v - w) i + S.cC (S.R + S.v - w) j))
      = ∑ w ∈ range S.R, S.xx w i *
          (S.cC (S.R + S.v - w) j - S.cC (S.R + S.v - w) (j + i - S.H + w))
        + ∑ w ∈ range S.R, S.xx w j *
          (S.cC (S.R + S.v - w) i - S.cC (S.R + S.v - w) (i + j - S.H + w)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [mem_range] at hw
    rw [old w hw, Cks w (by omega), show i + j - (S.H : ℤ) + w = j + i - S.H + w by ring]
    ring
  rw [new, oldsum, Wk] at E
  linear_combination E

/-- The equations at the earlier totals, where there is no new layer. -/
theorem early (hI : S.Inputs) (r : ℕ) (hr : r < S.R) (hrP : (S.P : ℤ) ∣ (S.R : ℤ) + S.v - r)
    (i : ℤ) (hi0 : 0 < i) (hin : i < (S.m : ℤ) + S.H) (hiP : (S.P : ℤ) ∣ i - S.H) (j : ℤ)
    (hjP : (S.P : ℤ) ∣ j - S.j₀) (hj0 : 0 ≤ j) (hjp : j < S.p)
    (hk : -(S.e : ℤ) ≤ (S.m : ℤ) + S.H + S.H - i - j - r)
    (hk' : (S.m : ℤ) + S.H + S.H - i - j - r ≤ S.m + S.H) :
    ∑ w ∈ range (r + 1), S.xx w i * (S.cC (r - w) j - S.cC (r - w) (j + i - S.H + w)) = 0 := by
  obtain ⟨b0, bl, lP, bP, H0⟩ := S.small
  have hbP : (S.b : ℤ) ∣ (S.P : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans S.hbl S.hlP)
  have hm : (S.b : ℤ) ∣ (S.m : ℤ) :=
    Int.natCast_dvd_natCast.2 (dvd_trans (dvd_trans S.hbl S.hlP) (dvd_trans S.hPp S.hpm))
  have hH : (S.b : ℤ) ∣ (S.H : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans S.hbl S.hlH)
  have jb : (S.b : ℤ) ∣ j := by
    have := dvd_add (dvd_trans hbP hjP) (Int.natCast_dvd_natCast.2 (j0_dvd hI))
    rwa [sub_add_cancel] at this
  have ib : (S.b : ℤ) ∣ i := by
    have := dvd_add (dvd_trans hbP hiP) hH
    rwa [sub_add_cancel] at this
  set k : ℤ := (S.m : ℤ) + S.H + S.H - i - j - r with hkd
  have rb : ¬ (S.b : ℤ) ∣ (r : ℤ) := by
    intro h
    apply S.Δ_not_dvd
    have := dvd_add (dvd_trans hbP hrP) h
    rwa [sub_add_cancel] at this
  have jsafe : ¬ (S.P : ℤ) ∣ j - S.H := by
    intro h
    have d := dvd_sub h hjP
    rw [show j - (S.H : ℤ) - (j - S.j₀) = S.j₀ - S.H by ring] at d
    rcases hI.probe with ⟨h0, hn, -⟩ | ⟨h0, hn, -⟩
    · rw [h0, Nat.cast_zero, zero_sub, dvd_neg] at d
      exact hn (by exact_mod_cast d)
    · rw [h0] at d; exact hn d
  have kpriv : ¬ (S.P : ℤ) ∣ k - S.H := by
    intro h
    apply rb
    have := dvd_sub (dvd_sub (dvd_sub (dvd_add hm hH) ib) jb) (dvd_trans hbP h)
    rwa [show (S.m : ℤ) + S.H - i - j - (k - S.H) = r by rw [hkd]; ring] at this
  have E := S.equation r i j k (by omega) (by omega) (by omega)
    (by
      have := S.hQm
      omega) hk hk' (by rw [hkd]; ring)
  rw [← E]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_range] at hw
  have Ck : S.cC (r - w) k = -S.cC (r - w) (j + i - S.H + w) := by
    rw [S.cC_skew]
    congr 2
    rw [hkd, Nat.cast_sub (show w ≤ r by omega)]
    ring
  rw [x_private w (by omega) j jsafe, x_private w (by omega) k kpriv, Ck]
  ring

/-- The `Late` data of a carrier. -/
def late (hI : S.Inputs) : Late K where
  m := S.m
  H := S.H
  e := S.e
  b := S.b
  l := S.l
  P := S.P
  p := S.p
  t := S.t
  Q := S.Q
  R := S.R
  v := S.v
  j₀ := S.j₀
  β := S.β
  x := S.xx
  C := S.cC
  W := S.W
  hbl := S.hbl
  hlH := S.hlH
  hlt := S.hlt
  hlP := S.hlP
  hPp := S.hPp
  hpm := S.hpm
  hpQ := S.hpQ
  ht := S.ht
  htl := S.htl
  hbp := S.hbp
  hQ := S.hQ
  hQm := S.hQm
  hv := S.hv
  hvb := S.hvb
  heb := S.heb
  haR := S.haR
  haR' := S.haR'
  hRe := S.hRe
  hbu := S.hbu
  x_supp := x_supp
  x_lead := x_lead
  x_least := x_least
  x_skew w _ I := x_skew w I
  C_early z hz y h := (cC_early z hz y h).2
  C_step := hI.C_step
  probe := hI.probe
  hβ := hI.hβ
  safe := hI.safe
  full := full
  early := early hI

/-! ### The change of variable -/

/-- The data after the common change of variable `z ↦ z + θ z^(Δ+1)`, `Δ = R + v`. -/
noncomputable def change (S : LateCarrier K) (θ : K) (hΔt : S.t < S.R + S.v) : LateCarrier K :=
  have hΔ : 1 ≤ S.R + S.v := by have := S.hv; omega
  have low : ∀ {M : ℕ → ℕ → K} {n i j : ℕ}, (∀ a b, a + b < n → M a b = 0) →
      i + j < n + (S.R + S.v) → substXY (shift θ (S.R + S.v)) M i j = M i j := by
    intro M n i j hM h
    have term : ∀ a ∈ range (i + 1), ∀ b ∈ range (j + 1),
        powC (shift θ (S.R + S.v)) i a * powC (shift θ (S.R + S.v)) j b * M a b =
          powC PowerSeries.X i a * powC PowerSeries.X j b * M a b := by
      intro a ha b hb
      rw [mem_range] at ha hb
      by_cases hab : a + b < n
      · rw [hM a b hab, mul_zero, mul_zero]
      rw [powC_shift θ _ (by omega), powC_shift θ _ (by omega), powC_X, powC_X]
    rw [← substXY_X M i j]
    exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => term a ha b hb
  { S with
    X := substXY (shift θ (S.R + S.v)) S.X
    Y := substXY (shift θ (S.R + S.v)) S.Y
    X_skew := substXY_skew _ _ S.X_skew
    Y_skew := substXY_skew _ _ S.Y_skew
    X_row := substXY_row_zero _ _ S.X_row
    Y_row := substXY_row_zero _ _ S.Y_row
    polarized := fun _ ha _ hb _ hc =>
      polarized_subst (constantCoeff_shift θ _) S.X S.Y S.polarized ha hb hc
    X_below := fun _ _ h => substXY_eq_zero S.X_below h
    Y_below := fun _ _ h => substXY_eq_zero S.Y_below h
    a_supp := fun i j h h' => by
      rw [low S.X_below (by omega)] at h'
      exact S.a_supp i j h h'
    aQ := by
      have := S.hQm
      rw [low S.X_below (by omega)]
      exact S.aQ
    X_layers := fun i j h1 h2 h' => by
      rw [low S.X_below (by omega)] at h'
      exact S.X_layers i j h1 h2 h'
    Y_layers := fun i j h1 h2 h' => by
      rw [low S.Y_below (by omega)] at h'
      exact S.Y_layers i j h1 h2 h' }

/-- The multiplier which sets `W_{H+Q} = W_0`. -/
noncomputable def anchorCoeff (S : LateCarrier K) : K :=
  (S.W 0 - S.W (S.H + S.Q)) / (S.Q * S.X (S.m - S.Q) S.Q)

theorem W_skew (i : ℤ) : S.W ((S.m : ℤ) + S.H - (S.R + S.v - S.H) - i) = -S.W i := by
  unfold W
  rw [S.ext_skew S.X S.X_skew]
  congr 2 <;> ring

/-- The substitution of order `Δ` leaves the totals below `m + Δ` unchanged. -/
theorem change_X_low (θ : K) (hΔt : S.t < S.R + S.v) (i j : ℕ) (h : i + j < S.m + (S.R + S.v)) :
    (S.change θ hΔt).X i j = S.X i j := by
  have hΔ : 1 ≤ S.R + S.v := by have := S.hv; omega
  change substXY (shift θ (S.R + S.v)) S.X i j = S.X i j
  rw [substXY_cost_low θ S.X S.X_below i j h]

theorem change_Y_low (θ : K) (hΔt : S.t < S.R + S.v) (i j : ℕ)
    (h : i + j < S.m + S.H + (S.R + S.v)) : (S.change θ hΔt).Y i j = S.Y i j := by
  change substXY (shift θ (S.R + S.v)) S.Y i j = S.Y i j
  rw [substXY_cost_low θ S.Y S.Y_below i j h]

theorem change_cC (θ : K) (hΔt : S.t < S.R + S.v) (z : ℕ) (hz : z < S.R + S.v) (y : ℤ) :
    (S.change θ hΔt).cC z y = S.cC z y := by
  unfold cC ext
  change (if _ then (S.change θ hΔt).Y _ _ else 0) = _
  split_ifs with c1 c2 c2
  · refine S.change_Y_low θ hΔt _ _ ?_
    have e1 : (S.change θ hΔt).m = S.m := rfl
    have e2 : (S.change θ hΔt).H = S.H := rfl
    omega
  · exact absurd c1 c2
  · exact absurd c2 c1
  · rfl

theorem change_xx (θ : K) (hΔt : S.t < S.R + S.v) (w : ℕ) (hw : w < S.R + S.v) (j : ℤ) :
    (S.change θ hΔt).xx w j = S.xx w j := by
  unfold xx ext
  change (if _ then (S.change θ hΔt).X _ _ else 0) = _
  split_ifs with c1 c2 c2
  · refine S.change_X_low θ hΔt _ _ ?_
    have e1 : (S.change θ hΔt).m = S.m := rfl
    have e2 : (S.change θ hΔt).H = S.H := rfl
    omega
  · exact absurd c1 c2
  · exact absurd c2 c1
  · rfl

/-- At the tested grade, neither exponent of a regular pair can retain a leading coefficient. -/
theorem change_X_regular (θ : K) (hΔt : S.t < S.R + S.v) {i j : ℕ}
    (total : i + j = S.m + (S.R + S.v)) (hi : ¬ S.b ∣ i) (hj : ¬ S.b ∣ j) :
    (S.change θ hΔt).X i j = S.X i j := by
  let Δ := S.R + S.v
  have Δpos : 1 ≤ Δ := by have := S.hv; omega
  have bp : S.b ∣ S.p := S.hbl.trans (S.hlP.trans S.hPp)
  have bm : S.b ∣ S.m := bp.trans S.hpm
  have left : ((i - Δ : ℕ) : K) * S.X (i - Δ) j = 0 := by
    by_cases fit : Δ < i
    · have z : S.X (i - Δ) j = 0 := by
        by_contra nz
        obtain ⟨pi, -, -⟩ := S.a_supp _ _ (by omega) nz
        apply hj
        have := Nat.dvd_sub bm (bp.trans pi)
        rwa [show S.m - (i - Δ) = j by omega] at this
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ Δ), Nat.cast_zero, zero_mul]
  have right : ((j - Δ : ℕ) : K) * S.X i (j - Δ) = 0 := by
    by_cases fit : Δ < j
    · have z : S.X i (j - Δ) = 0 := by
        by_contra nz
        exact hi (bp.trans (S.a_supp _ _ (by omega) nz).1)
      rw [z, mul_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega : j ≤ Δ), Nat.cast_zero, zero_mul]
  change substXY (shift θ Δ) S.X i j = S.X i j
  rw [substXY_cost θ Δpos S.X S.X_below i j total, left, right, zero_add, mul_zero, add_zero]

/-- The change of order `Δ` fixes `W` at zero and at every safe date. -/
theorem change_W_safe (θ : K) (hΔt : S.t < S.R + S.v) (i : ℤ) (hi0 : 0 ≤ i)
    (hin : i < (S.m : ℤ) + S.H) (hib : (S.b : ℤ) ∣ i) (hs : i = 0 ∨ ¬ (S.P : ℤ) ∣ i - S.H) :
    (S.change θ hΔt).W i = S.W i := by
  have hv := S.hv
  have hΔ : 1 ≤ S.R + S.v := by omega
  unfold W ext
  change (if (0 ≤ (S.m : ℤ) + S.H - i ∧ 0 ≤ i + S.R + S.v - S.H
      ∧ (S.m : ℤ) + S.H - i ≤ S.m + S.H + S.e ∧ i + S.R + S.v - S.H ≤ S.m + S.H + S.e)
    then (S.change θ hΔt).X ((S.m : ℤ) + S.H - i).toNat (i + S.R + S.v - S.H).toNat else 0) = _
  split_ifs with c
  swap
  · rfl
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = (S.m : ℤ) + S.H - i :=
    ⟨((S.m : ℤ) + S.H - i).toNat, Int.toNat_of_nonneg c.1⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = i + S.R + S.v - S.H :=
    ⟨(i + S.R + S.v - S.H).toNat, Int.toNat_of_nonneg c.2.1⟩
  rw [← hu, ← hw, Int.toNat_natCast, Int.toNat_natCast]
  change substXY (shift θ (S.R + S.v)) S.X u w = S.X u w
  have huw : u + w = S.m + (S.R + S.v) := by omega
  rw [substXY_cost θ hΔ S.X S.X_below u w huw]
  have hbp : S.b ∣ S.p := dvd_trans (dvd_trans S.hbl S.hlP) S.hPp
  have hbm : S.b ∣ S.m := dvd_trans hbp S.hpm
  have first : ((u - (S.R + S.v) : ℕ) : K) * S.X (u - (S.R + S.v)) w = 0 := by
    by_cases h : S.R + S.v < u
    swap
    · rw [show u - (S.R + S.v) = 0 by omega, Nat.cast_zero, zero_mul]
    have : S.X (u - (S.R + S.v)) w = 0 := by
      by_contra hne
      have hp := (S.a_supp _ _ (by omega) hne).1
      have hbw : S.b ∣ w := by
        have h1 := Nat.dvd_sub hbm (dvd_trans hbp hp)
        rwa [show S.m - (u - (S.R + S.v)) = w by omega] at h1
      apply S.hbu
      have h2 := dvd_sub (Int.natCast_dvd_natCast.2 hbw) hib
      rwa [show (w : ℤ) - i = S.R + S.v - S.H by omega] at h2
    rw [this, mul_zero]
  have second : ((w - (S.R + S.v) : ℕ) : K) * S.X u (w - (S.R + S.v)) = 0 := by
    by_cases h : S.R + S.v < w
    swap
    · rw [show w - (S.R + S.v) = 0 by omega, Nat.cast_zero, zero_mul]
    have : S.X u (w - (S.R + S.v)) = 0 := by
      by_contra hne
      have hp := (S.a_supp _ _ (by omega) hne).1
      have hpw : S.p ∣ w - (S.R + S.v) := by
        have h1 := Nat.dvd_sub S.hpm hp
        rwa [show S.m - u = w - (S.R + S.v) by omega] at h1
      rcases hs with h0 | hs
      · have := S.haR
        have := S.hRe
        omega
      apply hs
      have h2 := Int.natCast_dvd_natCast.2 (dvd_trans S.hPp hpw)
      rwa [show ((w - (S.R + S.v) : ℕ) : ℤ) = i - S.H by omega] at h2
    rw [this, mul_zero]
  rw [first, second, add_zero, mul_zero, add_zero]

/-- The anchor `eq:late-anchor` after the change of variable. -/
theorem change_anchor [CharZero K] (hΔt : S.t < S.R + S.v) :
    (S.change S.anchorCoeff hΔt).W (S.H + S.Q) = S.W 0 := by
  have hv := S.hv
  have hΔ : 1 ≤ S.R + S.v := by omega
  have hQm := S.hQm
  have hQ := S.hQ
  have haR := S.haR
  have hvb := S.hvb
  have hbp' := S.hbp
  have heb := S.heb
  have aQ : S.X (S.m - S.Q) S.Q ≠ 0 := by
    rw [S.X_skew]
    exact neg_ne_zero.2 S.aQ
  have place : ∀ T : LateCarrier K, T.m = S.m → T.H = S.H → T.e = S.e → T.R = S.R → T.v = S.v →
      T.W (S.H + S.Q) = T.X (S.m - S.Q) (S.Q + (S.R + S.v)) := by
    intro T e1 e2 e3 e4 e5
    unfold W
    rw [e1, e2, e4, e5,
      show (S.m : ℤ) + S.H - (S.H + S.Q) = ((S.m - S.Q : ℕ) : ℤ) by omega,
      show (S.H : ℤ) + S.Q + S.R + S.v - S.H = ((S.Q + (S.R + S.v) : ℕ) : ℤ) by push_cast; ring,
      T.ext_nat _ _ _ (by omega) (by omega)]
  have new : (S.change S.anchorCoeff hΔt).X (S.m - S.Q) (S.Q + (S.R + S.v))
      = S.X (S.m - S.Q) (S.Q + (S.R + S.v)) + S.anchorCoeff * (S.Q * S.X (S.m - S.Q) S.Q) := by
    change substXY (shift S.anchorCoeff (S.R + S.v)) S.X _ _ = _
    rw [substXY_cost S.anchorCoeff hΔ S.X S.X_below _ _ (by omega),
      show S.Q + (S.R + S.v) - (S.R + S.v) = S.Q by omega]
    have first : ((S.m - S.Q - (S.R + S.v) : ℕ) : K)
        * S.X (S.m - S.Q - (S.R + S.v)) (S.Q + (S.R + S.v)) = 0 := by
      by_cases h : S.R + S.v < S.m - S.Q
      swap
      · rw [show S.m - S.Q - (S.R + S.v) = 0 by omega, Nat.cast_zero, zero_mul]
      have : S.X (S.m - S.Q - (S.R + S.v)) (S.Q + (S.R + S.v)) = 0 := by
        by_contra hne
        have hp := (S.a_supp _ _ (by omega) hne).1
        have hbp : S.b ∣ S.p := dvd_trans (dvd_trans S.hbl S.hlP) S.hPp
        apply S.Δ_not_dvd
        have h1 := Nat.dvd_sub (dvd_trans hbp S.hpm) (dvd_trans hbp hp)
        rw [show S.m - (S.m - S.Q - (S.R + S.v)) = S.Q + (S.R + S.v) by omega] at h1
        have h2 := (Nat.dvd_add_right (dvd_trans hbp S.hpQ)).1 h1
        exact_mod_cast h2
      rw [this, mul_zero]
    rw [first, zero_add]
  rw [place (S.change S.anchorCoeff hΔt) rfl rfl rfl rfl rfl, new,
    ← place S rfl rfl rfl rfl rfl, anchorCoeff]
  have : (S.Q : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp
  ring

end LateCarrier

/-- **`lem:late-extension`.**  After a common change of variable of order `Δ = R + v`, taken when
the lag precedes `Δ`, the new list is constant on every unsafe proper date and has the opposite
value on the reflected class.  The change keeps the carrier lists below `Δ`, the lists of `Y`
through `t` and below `Δ`, the value at zero and the regular pairs at the tested grade. -/
theorem late_extension_carrier [CharZero K] (S : LateCarrier K) (hI : S.Inputs) :
    ∃ S' : LateCarrier K, Changed S.X S.Y S'.X S'.Y ∧
      (S'.m = S.m ∧ S'.H = S.H ∧ S'.P = S.P ∧ S'.R = S.R ∧ S'.v = S.v) ∧
      (∀ w < S.R + S.v, ∀ j, S'.xx w j = S.xx w j) ∧
      (∀ z < max (S.R + S.v) (S.t + 1), ∀ y, S'.cC z y = S.cC z y) ∧
      S'.W 0 = S.W 0 ∧
      (∀ i j : ℕ, i + j = S.m + (S.R + S.v) → ¬ S.b ∣ i → ¬ S.b ∣ j → S'.X i j = S.X i j) ∧
      ∀ i : ℤ, 0 < i → i < (S.m : ℤ) + S.H → (S.P : ℤ) ∣ i - S.H →
        S'.W i = S'.W 0 ∧ S'.W ((S.m : ℤ) + S.H - (S.R + S.v - S.H) - i) = -S'.W 0 := by
  have apply : ∀ T : LateCarrier K, ∀ hT : T.Inputs,
      (T.t < T.R + T.v → T.W (T.H + T.Q) = T.W 0) → ∀ i : ℤ, 0 < i → i < (T.m : ℤ) + T.H →
        (T.P : ℤ) ∣ i - T.H →
        T.W i = T.W 0 ∧ T.W ((T.m : ℤ) + T.H - (T.R + T.v - T.H) - i) = -T.W 0 := by
    intro T hT anchor i h1 h2 h3
    have h := (T.late hT).late_extension anchor i ⟨h1, h2, h3⟩
    change T.W i = T.W 0 at h
    exact ⟨h, by rw [T.W_skew, h]⟩
  by_cases hΔt : S.t < S.R + S.v
  swap
  · exact ⟨S, .refl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl,
      fun _ _ _ _ _ => rfl, apply S hI fun h => absurd h hΔt⟩
  set θ := S.anchorCoeff with hθ
  set S' := S.change θ hΔt with hS'
  obtain ⟨b0, bl, lP, bP, H0⟩ := S.small
  have W0 : S'.W 0 = S.W 0 :=
    S.change_W_safe θ hΔt 0 le_rfl (by have := S.hQm; have := S.hQ; omega) (dvd_zero _)
      (Or.inl rfl)
  have cC0 : ∀ y, S'.cC 0 y = S.cC 0 y := S.change_cC θ hΔt 0 (by have := S.hv; omega)
  have hI' : S'.Inputs := by
    refine ⟨fun z z0 zR zd y yd y0 y1 => ?_, ?_, hI.hβ, fun i i0 i1 ib is => ?_⟩
    · have hz : z < S.R := zR
      rw [S.change_cC θ hΔt z (by omega), S.change_cC θ hΔt z (by omega)]
      exact hI.C_step z z0 zR zd y yd y0 y1
    · change (S.j₀ = 0 ∧ ¬ S.P ∣ S.H ∧ S'.cC 0 0 = 0 ∧ _) ∨ (S.j₀ = S.t ∧ _ ∧ _)
      simp only [cC0]
      exact hI.probe
    · have e1 : S'.W i = S.W i := S.change_W_safe θ hΔt i i0.le i1 ib (Or.inr is)
      rw [e1, W0]
      exact hI.safe i i0 i1 ib is
  have anchor : S'.t < S'.R + S'.v → S'.W (S'.H + S'.Q) = S'.W 0 := fun _ => by
    change S'.W (S.H + S.Q) = S'.W 0
    rw [W0]
    exact S.change_anchor hΔt
  exact ⟨S', .step θ (S.R + S.v) (by have := S.hv; omega) .refl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    S.change_xx θ hΔt, (fun z hz => S.change_cC θ hΔt z (by omega)), W0,
    fun _ _ => S.change_X_regular θ hΔt,
    apply S' hI' anchor⟩

/-! ### The data of `lem:late-extension` on matrices are satisfiable -/

namespace LateCarrierWitness

private def xi (u v : ℕ) : ℤ := if u + v = 12 then (if u = 8 then 1 else if u = 4 then -1 else 0) else 0

private def yi (u v : ℕ) : ℤ :=
  if u + v = 14 ∧ 0 < v ∧ v < 14 then (if v % 4 = 0 then 1 else if v % 4 = 2 then -1 else 0) else 0

private def X (u v : ℕ) : ℚ := xi u v

private def Y (u v : ℕ) : ℚ := yi u v

private theorem xi_skew (u v : ℕ) : xi u v = -xi v u := by
  unfold xi
  split_ifs <;> omega

private theorem yi_skew (u v : ℕ) : yi u v = -yi v u := by
  unfold yi
  split_ifs <;> omega

/-- The single split of one convolution of `eq:polarized`. -/
private def one (a b c : ℕ) : ℤ := if c ≤ 14 ∧ 14 ≤ b + c then xi a (b + c - 14) * yi (14 - c) c else 0

private theorem conv1 (a b c : ℕ) : ∑ q ∈ range (b + 1), xi a q * yi (b - q) c = one a b c := by
  unfold one
  split_ifs with h
  · rw [sum_eq_single (b + c - 14)]
    · rw [show b - (b + c - 14) = 14 - c by omega]
    · intro q hq hne
      rw [mem_range] at hq
      unfold yi
      rw [if_neg (by omega), mul_zero]
    · intro hq
      exact absurd (mem_range.2 (by omega)) hq
  · refine sum_eq_zero fun q hq => ?_
    rw [mem_range] at hq
    unfold yi
    rw [if_neg (by omega), mul_zero]

private theorem table : ∀ a < 16, ∀ b < 16, 26 - a - b < 16 → a + b ≤ 26 →
    (one a b (26 - a - b) + one b a (26 - a - b)) + (one b (26 - a - b) a + one (26 - a - b) b a)
      + (one (26 - a - b) a b + one a (26 - a - b) b) = 0 := by
  decide +kernel

private theorem polarized (a : ℕ) (ha : a ≤ 15) (b : ℕ) (hb : b ≤ 15) (c : ℕ) (hc : c ≤ 15) :
    (∑ q ∈ range (b + 1), X a q * Y (b - q) c + ∑ q ∈ range (a + 1), X q b * Y c (a - q))
      + (∑ q ∈ range (c + 1), X b q * Y (c - q) a + ∑ q ∈ range (b + 1), X q c * Y a (b - q))
      + (∑ q ∈ range (a + 1), X c q * Y (a - q) b + ∑ q ∈ range (c + 1), X q a * Y b (c - q))
      = 0 := by
  have second : ∀ a b c : ℕ, ∑ q ∈ range (a + 1), xi q b * yi c (a - q) = one b a c := by
    intro a b c
    rw [← conv1]
    exact sum_congr rfl fun q _ => by rw [xi_skew, yi_skew c]; ring
  have key : (one a b c + one b a c) + (one b c a + one c b a) + (one c a b + one a c b) = 0 := by
    by_cases h : a + b + c = 26
    · have := table a (by omega) b (by omega) (by omega) (by omega)
      rwa [show 26 - a - b = c by omega] at this
    have z : ∀ u v w : ℕ, u + v + w ≠ 26 → one u v w = 0 := by
      intro u v w h
      unfold one xi
      split_ifs <;> first | omega | simp
    rw [z a b c h, z b a c (by omega), z b c a (by omega), z c b a (by omega),
      z c a b (by omega), z a c b (by omega)]
    rfl
  rw [← conv1, ← second, ← conv1, ← second, ← conv1, ← second] at key
  unfold X Y
  exact_mod_cast key

/-- `m = 12`, `H = 2`, `e = 1`, `b = l = t = 2`, `Π = p = Q = 4`, `R = 2`, `v = 1`. -/
def carrier : LateCarrier ℚ where
  m := 12
  H := 2
  e := 1
  b := 2
  l := 2
  P := 4
  p := 4
  t := 2
  Q := 4
  R := 2
  v := 1
  j₀ := 0
  β := 1
  X := X
  Y := Y
  hbl := by norm_num
  hlH := by norm_num
  hlt := by norm_num
  hlP := by norm_num
  hPp := by norm_num
  hpm := by norm_num
  hpQ := by norm_num
  ht := by norm_num
  htl := by norm_num
  hbp := by norm_num
  hQ := by norm_num
  hQm := by norm_num
  hv := by norm_num
  hvb := by norm_num
  heb := by norm_num
  haR := by norm_num
  haR' := by norm_num
  hRe := by norm_num
  hbu := by norm_num
  X_skew u v := by unfold X; rw [xi_skew]; push_cast; rfl
  Y_skew u v := by unfold Y; rw [yi_skew]; push_cast; rfl
  X_row v := by
    have : xi 0 v = 0 := by simp [xi]
    unfold X
    rw [this, Int.cast_zero]
  Y_row v := by
    have : yi 0 v = 0 := by
      unfold yi
      rw [if_neg (by omega)]
    unfold Y
    rw [this, Int.cast_zero]
  polarized := polarized
  X_below i j h := by
    unfold X xi
    rw [if_neg (by omega), Int.cast_zero]
  Y_below i j h := by
    unfold Y yi
    rw [if_neg (by omega), Int.cast_zero]
  a_supp i j h h' := by
    unfold X xi at h'
    rw [if_pos h] at h'
    split_ifs at h' with a b
    · subst a; norm_num
    · subst b; norm_num
    · exact absurd Int.cast_zero h'
  aQ := by norm_num [X, xi]
  X_layers i j h1 h2 h' := by
    unfold X xi at h'
    split_ifs at h' with h a b
    · subst a; omega
    · subst b; omega
    · exact absurd Int.cast_zero h'
    · exact absurd Int.cast_zero h'
  Y_layers i j h1 h2 h' := by
    unfold Y yi at h'
    split_ifs at h' with h a b
    · omega
    · omega
    · exact absurd Int.cast_zero h'
    · exact absurd Int.cast_zero h'

private theorem cC0 (y : ℤ) (h0 : 0 < y) (h1 : y < 14) :
    carrier.cC 0 y = if y % 4 = 0 then 1 else if y % 4 = 2 then -1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = y := ⟨y.toNat, by omega⟩
  unfold LateCarrier.cC
  change carrier.ext Y ((12 : ℤ) + 2 - n) (n + ((0 : ℕ) : ℤ)) = _
  rw [show (12 : ℤ) + 2 - n = ((14 - n : ℕ) : ℤ) by omega, Nat.cast_zero, add_zero,
    carrier.ext_nat _ _ _ (show 14 - n ≤ 12 + 2 + 1 by omega) (show n ≤ 12 + 2 + 1 by omega)]
  unfold Y yi
  rw [if_pos (by omega)]
  have e0 : n % 4 = 0 ↔ (n : ℤ) % 4 = 0 := by omega
  have e2 : n % 4 = 2 ↔ (n : ℤ) % 4 = 2 := by omega
  simp only [e0, e2]
  split_ifs <;> simp

private theorem W_zero (i : ℤ) : carrier.W i = 0 := by
  unfold LateCarrier.W LateCarrier.ext
  split_ifs with h
  swap
  · rfl
  change X _ _ = 0
  unfold X xi
  change _ ∧ _ at h
  have : carrier.m = 12 ∧ carrier.H = 2 ∧ carrier.R = 2 ∧ carrier.v = 1 := ⟨rfl, rfl, rfl, rfl⟩
  rw [if_neg (by omega), Int.cast_zero]

theorem inputs : carrier.Inputs where
  C_step z z0 zR hd _ _ _ _ := by
    exfalso
    change z < 2 at zR
    change (4 : ℤ) ∣ 2 + 1 - (z : ℤ) at hd
    omega
  probe := by
    refine Or.inl ⟨rfl, show ¬ (4 : ℕ) ∣ 2 by norm_num, ?_, fun j h1 h2 h3 => ?_,
      fun i h1 h2 h3 => ?_⟩
    · unfold LateCarrier.cC LateCarrier.ext
      split_ifs with h
      · change Y 14 0 = 0
        norm_num [Y, yi]
      · rfl
    · change j < 14 at h2
      change (4 : ℤ) ∣ j at h3
      rw [cC0 j h1 h2, if_pos (by omega)]
      rfl
    · change i < 14 at h2
      change (4 : ℤ) ∣ i - 2 at h3
      rw [cC0 i h1 h2, if_neg (by omega), if_pos (by omega)]
      rfl
  hβ := one_ne_zero
  safe i _ _ _ _ := by rw [W_zero, W_zero]

end LateCarrierWitness

end SkewExistenceAyb.Layers
