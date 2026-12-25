/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Pure
import SkewExistenceAyb.Layers.Separation

/-!
# The change of variable which anchors the first carrier layer

`lem:whole-layer` from the coefficient matrices.  `Carrier` is the data of
`subsec:higher-choice`: two skew coefficient matrices satisfying `eq:polarized` on the square,
their first diagonals and the profile of the opposite one.  `eq:order-choice` is the coefficient
of `eq:polarized` at total `m + n + r`.  A common change of variable of order `r` anchors the
slice of cost `r` at the carrier minimum `Q`, so that the layers either all vanish through cost
`c` or the first nonzero one is the completion of its strip.
-/

namespace SkewExistenceAyb.Layers

open Finset
open SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {K : Type*} [Field K]

/-! ### The substitution `z ↦ z + θ z^(r+1)` -/

/-- The substitution `z ↦ z + θ z^(r+1)`. -/
noncomputable def shift (θ : K) (r : ℕ) : PowerSeries K :=
  PowerSeries.X + PowerSeries.C θ * PowerSeries.X ^ (r + 1)

theorem shift_eq (θ : K) (r : ℕ) :
    shift θ r = PowerSeries.X * (1 + PowerSeries.C θ * PowerSeries.X ^ r) := by
  unfold shift; ring

theorem constantCoeff_shift (θ : K) (r : ℕ) : PowerSeries.constantCoeff (shift θ r) = 0 := by
  rw [shift_eq, map_mul, PowerSeries.constantCoeff_X, zero_mul]

theorem coeff_shift (θ : K) (r k : ℕ) :
    coeff k (shift θ r) = (if k = 1 then 1 else 0) + if k = r + 1 then θ else 0 := by
  rw [shift, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]

theorem coeff_one_shift (θ : K) {r : ℕ} (hr : 1 ≤ r) : coeff 1 (shift θ r) = 1 := by
  rw [coeff_shift, if_pos rfl, if_neg (by omega), add_zero]

/-- The substitution is the identity below order `r`. -/
theorem powC_shift (θ : K) (r : ℕ) {i p : ℕ} (h : i < p + r) :
    powC (shift θ r) i p = if i = p then 1 else 0 := by
  have dvd : (PowerSeries.X : PowerSeries K) ^ r ∣
      (1 + PowerSeries.C θ * PowerSeries.X ^ r) ^ p - 1 := by
    have := sub_dvd_pow_sub_pow (1 + PowerSeries.C θ * (PowerSeries.X : PowerSeries K) ^ r) 1 p
    rw [one_pow, add_sub_cancel_left] at this
    exact (dvd_mul_left _ _).trans this
  obtain ⟨w, hw⟩ := dvd
  have e : (shift θ r) ^ p = PowerSeries.X ^ p + PowerSeries.X ^ (p + r) * w := by
    rw [shift_eq, mul_pow, sub_eq_iff_eq_add.1 hw, pow_add]
    ring
  rw [powC, e, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul',
    if_neg (show ¬p + r ≤ i by omega), add_zero]

theorem powC_X (i p : ℕ) : powC (PowerSeries.X : PowerSeries K) i p = if i = p then 1 else 0 := by
  rw [powC, PowerSeries.coeff_X_pow]

theorem substXY_X (M : ℕ → ℕ → K) (i j : ℕ) : substXY PowerSeries.X M i j = M i j := by
  unfold substXY
  simp only [powC_X]
  rw [sum_eq_single i, sum_eq_single j]
  · simp
  · intro q _ h; rw [if_neg (Ne.symm h), mul_zero, zero_mul]
  · simp
  · intro p _ h
    exact sum_eq_zero fun q _ => by rw [if_neg (Ne.symm h), zero_mul, zero_mul]
  · simp

theorem substXY_skew (φ : PowerSeries K) (M : ℕ → ℕ → K) (h : ∀ i j, M i j = -M j i) (i j : ℕ) :
    substXY φ M i j = -substXY φ M j i := by
  unfold substXY
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [h p q]
  ring

theorem substXY_row_zero (φ : PowerSeries K) (M : ℕ → ℕ → K) (h : ∀ j, M 0 j = 0) (j : ℕ) :
    substXY φ M 0 j = 0 := by
  unfold substXY
  rw [sum_range_one]
  exact sum_eq_zero fun q _ => by rw [h, mul_zero]

/-! ### The data of `subsec:higher-choice` -/

/-- The coefficient matrices `X`, `Y` of `subsec:higher-choice` on the square of exponents at
most `m + c`: `X` starts at total `m` and `Y` at total `n = m - H`. -/
structure Carrier (K : Type*) [Field K] (d : ℕ) where
  m : ℕ
  H : ℕ
  c : ℕ
  Q : ℕ
  X : ℕ → ℕ → K
  Y : ℕ → ℕ → K
  g : ZMod d → K
  hH : H ≤ m
  hd : H + 2 * c + 3 ≤ d
  hdm : d ∣ m
  hm : 3 * d ≤ m + c
  hQ : 0 < Q
  hQm : 2 * Q ≤ m
  hdQ : d ∣ Q
  X_skew : ∀ i j, X i j = -X j i
  Y_skew : ∀ i j, Y i j = -Y j i
  X_row : ∀ j, X 0 j = 0
  Y_row : ∀ j, Y 0 j = 0
  /-- `eq:polarized`. -/
  polarized : ∀ a ≤ m + c, ∀ b ≤ m + c, ∀ e ≤ m + c,
    (∑ p ∈ range (b + 1), X a p * Y (b - p) e + ∑ p ∈ range (a + 1), X p b * Y e (a - p))
      + (∑ p ∈ range (e + 1), X b p * Y (e - p) a + ∑ p ∈ range (b + 1), X p e * Y a (b - p))
      + (∑ p ∈ range (a + 1), X e p * Y (a - p) b + ∑ p ∈ range (e + 1), X p a * Y b (e - p)) = 0
  X_below : ∀ i j, i + j < m → X i j = 0
  Y_below : ∀ i j, i + j < m - H → Y i j = 0
  a_supp : ∀ i j, i + j = m → X i j ≠ 0 → d ∣ i ∧ Q ≤ i ∧ i ≤ m - Q
  aQ : X Q (m - Q) ≠ 0
  G_eq : ∀ i : ℕ, H < i → i < m → ¬((d : ℤ) ∣ (i : ℤ) - H ∧ d ∣ m - i) → Y (i - H) (m - i) = g i
  g_per : ∀ h : ZMod d, (∀ s, g (s + h) = g s) → h = 0
  g_odd : ∀ s, g ((H : ZMod d) - s) = -g s
  g_blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ H + c → g i = 0

namespace Carrier

variable {d : ℕ} (S : Carrier K d)

/-- A matrix on the square, extended by zero to all integer exponents. -/
def ext (M : ℕ → ℕ → K) (u v : ℤ) : K :=
  if 0 ≤ u ∧ 0 ≤ v ∧ u ≤ S.m + S.c ∧ v ≤ S.m + S.c then M u.toNat v.toNat else 0

theorem ext_nat (M : ℕ → ℕ → K) (u v : ℕ) (hu : u ≤ S.m + S.c) (hv : v ≤ S.m + S.c) :
    S.ext M u v = M u v := by
  unfold ext
  rw [if_pos (by omega), Int.toNat_natCast, Int.toNat_natCast]

theorem ext_skew (M : ℕ → ℕ → K) (h : ∀ i j, M i j = -M j i) (u v : ℤ) :
    S.ext M u v = -S.ext M v u := by
  unfold ext
  by_cases c : 0 ≤ u ∧ 0 ≤ v ∧ u ≤ S.m + S.c ∧ v ≤ S.m + S.c
  · rw [if_pos c, if_pos (by omega), h]
  · rw [if_neg c, if_neg (by omega), neg_zero]

theorem ext_nonpos (M : ℕ → ℕ → K) (skew : ∀ i j, M i j = -M j i) (row : ∀ j, M 0 j = 0)
    (u v : ℤ) (h : u ≤ 0) : S.ext M u v = 0 := by
  unfold ext
  split_ifs with c
  · rw [show u.toNat = 0 by omega, row]
  · rfl

theorem ext_nonpos' (M : ℕ → ℕ → K) (skew : ∀ i j, M i j = -M j i) (row : ∀ j, M 0 j = 0)
    (u v : ℤ) (h : v ≤ 0) : S.ext M u v = 0 := by
  rw [S.ext_skew M skew, S.ext_nonpos M skew row v u h, neg_zero]

/-- The carrier layers of positive cost below `r` vanish. -/
def Lower (r : ℕ) : Prop :=
  ∀ i ≤ S.m + S.c, ∀ j ≤ S.m + S.c, S.m < i + j → i + j < S.m + r → S.X i j = 0

/-- The convolution of `eq:polarized` at cost `r` above the two first diagonals. -/
theorem conv (r : ℕ) (hr : 0 < r) (low : S.Lower r) (a b e : ℕ) (ha : a ≤ S.m + S.c)
    (hb : b ≤ S.m + S.c) (hs : (a : ℤ) + b + e = 2 * S.m - S.H + r) :
    ∑ p ∈ range (b + 1), S.X a p * S.Y (b - p) e =
      (if (a ≤ S.m ∧ S.m - a ≤ b) then S.X a (S.m - a) * S.Y (b - (S.m - a)) e else 0) +
      (if (a ≤ S.m + r ∧ S.m + r - a ≤ b) then
        S.X a (S.m + r - a) * S.Y (b - (S.m + r - a)) e else 0) := by
  have vanish : ∀ p ∈ range (b + 1), ¬(a + p = S.m ∨ a + p = S.m + r) →
      S.X a p * S.Y (b - p) e = 0 := by
    intro p hp h
    rw [mem_range] at hp
    rcases lt_or_ge (a + p) S.m with h1 | h1
    · rw [S.X_below a p h1, zero_mul]
    rcases lt_or_ge (a + p) (S.m + r) with h2 | h2
    · rw [low a ha p (by omega) (by omega) h2, zero_mul]
    have := S.hH
    rw [S.Y_below _ _ (by omega), mul_zero]
  have pick : ∀ t : ℕ, ∑ p ∈ range (b + 1), (if a + p = t then S.X a p * S.Y (b - p) e else 0)
      = if (a ≤ t ∧ t - a ≤ b) then S.X a (t - a) * S.Y (b - (t - a)) e else 0 := by
    intro t
    split_ifs with h
    · rw [sum_eq_single (t - a)]
      · rw [if_pos (by omega)]
      · intro p _ hp; rw [if_neg (by omega)]
      · intro hp; exact absurd (mem_range.2 (by omega)) hp
    · refine sum_eq_zero fun p hp => if_neg fun c => h ?_
      rw [mem_range] at hp
      omega
  rw [← pick S.m, ← pick (S.m + r), ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases h1 : a + p = S.m
  · rw [if_pos h1, if_neg (by omega), add_zero]
  by_cases h2 : a + p = S.m + r
  · rw [if_neg h1, if_pos h2, zero_add]
  rw [if_neg h1, if_neg h2, add_zero]
  exact vanish p hp (by tauto)

/-- The same convolution with integer exponents. -/
theorem conv_ext (r : ℕ) (hr : 0 < r) (low : S.Lower r) (a b e : ℕ) (ha : a ≤ S.m + S.c)
    (hb : b ≤ S.m + S.c) (he : e ≤ S.m + S.c) (hs : (a : ℤ) + b + e = 2 * S.m - S.H + r) :
    ∑ p ∈ range (b + 1), S.X a p * S.Y (b - p) e =
      S.ext S.X a (S.m - a) * S.ext S.Y ((b : ℤ) - (S.m - a)) e +
      S.ext S.X a (S.m + r - a) * S.ext S.Y ((b : ℤ) - (S.m + r - a)) e := by
  have piece : ∀ t : ℕ, t ≤ S.m + r → (t : ℤ) - a ≤ S.m + S.c →
      (if (a ≤ t ∧ t - a ≤ b) then S.X a (t - a) * S.Y (b - (t - a)) e else 0) =
        S.ext S.X a (t - a) * S.ext S.Y ((b : ℤ) - (t - a)) e := by
    intro t _ ht
    split_ifs with h
    · rw [show (t : ℤ) - a = ((t - a : ℕ) : ℤ) by omega,
        show (b : ℤ) - ((t - a : ℕ) : ℤ) = ((b - (t - a) : ℕ) : ℤ) by omega,
        S.ext_nat _ _ _ ha (by omega), S.ext_nat _ _ _ (by omega) he]
    · rcases not_and_or.1 h with h | h
      · have : S.ext S.X a ((t : ℤ) - a) = 0 := by
          unfold ext; rw [if_neg (by omega)]
        rw [this, zero_mul]
      · have : S.ext S.Y ((b : ℤ) - ((t : ℤ) - a)) e = 0 := by
          unfold ext; rw [if_neg (by omega)]
        rw [this, mul_zero]
  rw [S.conv r hr low a b e ha hb hs, piece S.m (by omega) (by omega)]
  congr 1
  by_cases h : (r : ℤ) ≤ S.c + a
  · have := piece (S.m + r) le_rfl (by push_cast; omega)
    push_cast at this
    exact this
  · have z : S.ext S.X a (S.m + r - a) = 0 := by unfold ext; rw [if_neg (by omega)]
    rw [z, zero_mul, if_neg]
    rintro ⟨h1, h2⟩
    omega

/-- The leading carrier list `a_i = X_{i,m-i}`. -/
def aL (i : ℤ) : K := S.ext S.X i (S.m - i)

/-- The opposite list `G_i = Y_{i-H,m-i}`. -/
def oppL (i : ℤ) : K := S.ext S.Y (i - S.H) (S.m - i)

/-- The carrier slice `x_i = X_{m-i,i+r}`. -/
def xL (r : ℕ) (i : ℤ) : K := S.ext S.X (S.m - i) (i + r)

/-- The slice `y_i = Y_{m-i,i+r-H}`. -/
def yL (r : ℕ) (i : ℤ) : K := S.ext S.Y (S.m - i) (i + r - S.H)

/-- The two convolutions of one cyclic term. -/
theorem term (r : ℕ) (hr : 0 < r) (low : S.Lower r) (i j k : ℤ) (hi : -(S.c : ℤ) ≤ i)
    (hi' : i ≤ S.m) (hj : -(S.c : ℤ) ≤ j) (hj' : j ≤ S.m) (hk : -(S.c : ℤ) ≤ k)
    (hk' : k ≤ S.m) (hs : i + j + k = S.m + S.H - r) :
    ∑ p ∈ range ((S.m - k).toNat + 1),
        S.X (S.m - i).toNat p * S.Y ((S.m - k).toNat - p) (S.m - j).toNat
      + ∑ p ∈ range ((S.m - i).toNat + 1),
        S.X p (S.m - k).toNat * S.Y (S.m - j).toNat ((S.m - i).toNat - p)
      = S.oppL j * (S.xL r i + S.xL r k) + S.yL r j * (S.aL i + S.aL k) := by
  have ea : (((S.m - i).toNat : ℕ) : ℤ) = S.m - i := Int.toNat_of_nonneg (by omega)
  have eb : (((S.m - k).toNat : ℕ) : ℤ) = S.m - k := Int.toNat_of_nonneg (by omega)
  have ec : (((S.m - j).toNat : ℕ) : ℤ) = S.m - j := Int.toNat_of_nonneg (by omega)
  have first := S.conv_ext r hr low (S.m - i).toNat (S.m - k).toNat (S.m - j).toNat
    (by omega) (by omega) (by omega) (by omega)
  -- the second convolution is the first for the transposed matrices
  have second : ∑ p ∈ range ((S.m - i).toNat + 1),
        S.X p (S.m - k).toNat * S.Y (S.m - j).toNat ((S.m - i).toNat - p)
      = ∑ p ∈ range ((S.m - i).toNat + 1),
        S.X (S.m - k).toNat p * S.Y ((S.m - i).toNat - p) (S.m - j).toNat :=
    sum_congr rfl fun p _ => by
      rw [S.X_skew p, S.Y_skew (S.m - j).toNat]; ring
  have third := S.conv_ext r hr low (S.m - k).toNat (S.m - i).toNat (S.m - j).toNat
    (by omega) (by omega) (by omega) (by omega)
  rw [second, first, third, ea, eb, ec]
  have s := S.ext_skew S.X S.X_skew
  have t := S.ext_skew S.Y S.Y_skew
  unfold oppL xL yL aL
  rw [show (S.m : ℤ) - (S.m - i) = i by ring, show (S.m : ℤ) - (S.m - k) = k by ring,
    show (S.m : ℤ) + r - (S.m - i) = i + r by ring,
    show (S.m : ℤ) + r - (S.m - k) = k + r by ring,
    show (S.m : ℤ) - k - i = j + r - S.H by omega,
    show (S.m : ℤ) - i - k = j + r - S.H by omega,
    show (S.m : ℤ) - k - (i + r) = j - S.H by omega,
    show (S.m : ℤ) - i - (k + r) = j - S.H by omega,
    s (S.m - i) i, s (S.m - k) k, t (j + r - S.H) (S.m - j), t (j - S.H) (S.m - j)]
  ring

/-- `eq:order-choice`, from `eq:polarized`. -/
theorem order (r : ℕ) (hr : 0 < r) (low : S.Lower r) (i j k : ℤ) (hi : -(S.c : ℤ) ≤ i)
    (hi' : i ≤ S.m) (hj : -(S.c : ℤ) ≤ j) (hj' : j ≤ S.m) (hk : -(S.c : ℤ) ≤ k)
    (hk' : k ≤ S.m) (hs : i + j + k = S.m + S.H - r) :
    (S.xL r i * (S.oppL j + S.oppL k) + S.xL r j * (S.oppL k + S.oppL i)
        + S.xL r k * (S.oppL i + S.oppL j))
      + (S.yL r i * (S.aL j + S.aL k) + S.yL r j * (S.aL k + S.aL i)
        + S.yL r k * (S.aL i + S.aL j)) = 0 := by
  have p := S.polarized (S.m - i).toNat (by omega) (S.m - k).toNat (by omega)
    (S.m - j).toNat (by omega)
  rw [S.term r hr low i j k hi hi' hj hj' hk hk' hs,
    S.term r hr low k i j hk hk' hi hi' hj hj' (by omega),
    S.term r hr low j k i hj hj' hk hk' hi hi' (by omega)] at p
  linear_combination p

/-- The `Layer` of `lem:whole-layer` at cost `r`. -/
def layer (r : ℕ) (hr : 0 < r) (hrc : r ≤ S.c) (low : S.Lower r) : Layer K d where
  m := S.m
  H := S.H
  c := S.c
  r := r
  Q := S.Q
  x := S.xL r
  y := S.yL r
  G := S.oppL
  a := S.aL
  g := S.g
  hr := by exact_mod_cast hr
  hrc := by exact_mod_cast hrc
  hH := by positivity
  hd := by exact_mod_cast S.hd
  hdm := by exact_mod_cast S.hdm
  hm := by exact_mod_cast S.hm
  hQ := by exact_mod_cast S.hQ
  hdQ := by exact_mod_cast S.hdQ
  aQ := by
    have h1 := S.hQm
    unfold aL
    rw [show (S.m : ℤ) - (S.Q : ℤ) = ((S.m - S.Q : ℕ) : ℤ) by omega,
      S.ext_nat _ _ _ (by omega) (by omega)]
    exact S.aQ
  a_supp i h := by
    unfold aL ext at h
    split_ifs at h with c
    swap
    · exact absurd rfl h
    have := S.a_supp _ _ (by omega) h
    have e : (i.toNat : ℤ) = i := Int.toNat_of_nonneg c.1
    have h1 := S.hQm
    refine ⟨?_, by omega, by omega⟩
    rw [← e]
    exact_mod_cast this.1
  G_skew i := by
    unfold oppL
    rw [show (S.m : ℤ) + S.H - i - S.H = S.m - i by ring,
      show (S.m : ℤ) - (S.m + S.H - i) = i - S.H by ring, S.ext_skew S.Y S.Y_skew]
  G_zero i h := S.ext_nonpos _ S.Y_skew S.Y_row _ _ (by omega)
  G_eq i h1 h2 h3 := by
    have h4 := S.hH
    lift i to ℕ using by omega
    have e1 : (i : ℤ) - S.H = ((i - S.H : ℕ) : ℤ) := by omega
    have e2 : (S.m : ℤ) - i = ((S.m - i : ℕ) : ℤ) := by omega
    unfold oppL
    rw [e1, e2, S.ext_nat _ _ _ (by omega) (by omega), S.G_eq i (by omega) (by omega),
      Int.cast_natCast]
    rintro ⟨u, v⟩
    exact h3 ⟨u, by rw [e2]; exact_mod_cast v⟩
  g_per := S.g_per
  g_odd s := by rw [Int.cast_natCast]; exact S.g_odd s
  g_blank := S.g_blank
  x_skew i := by
    unfold xL
    rw [show (S.m : ℤ) - (S.m - r - i) = i + r by ring,
      show (S.m : ℤ) - r - i + r = S.m - i by ring, S.ext_skew S.X S.X_skew]
  x_zero i h := S.ext_nonpos' _ S.X_skew S.X_row _ _ (by omega)
  y_skew i := by
    unfold yL
    rw [show (S.m : ℤ) - (S.m + S.H - r - i) = i + r - S.H by ring,
      show (S.m : ℤ) + S.H - r - i + r - S.H = S.m - i by ring, S.ext_skew S.Y S.Y_skew]
  order i j k h1 h2 h3 h4 h5 h6 hs := S.order r hr low i j k h1 h2 h3 h4 h5 h6 hs

/-! ### The change of variable -/

/-- The data after the common change of variable `z ↦ z + θ z^(r+1)`. -/
noncomputable def change (θ : K) (r : ℕ) (hr : 1 ≤ r) : Carrier K d where
  m := S.m
  H := S.H
  c := S.c
  Q := S.Q
  X := substXY (shift θ r) S.X
  Y := substXY (shift θ r) S.Y
  g := S.g
  hH := S.hH
  hd := S.hd
  hdm := S.hdm
  hm := S.hm
  hQ := S.hQ
  hQm := S.hQm
  hdQ := S.hdQ
  X_skew := substXY_skew _ _ S.X_skew
  Y_skew := substXY_skew _ _ S.Y_skew
  X_row := substXY_row_zero _ _ S.X_row
  Y_row := substXY_row_zero _ _ S.Y_row
  polarized _ ha _ hb _ he :=
    polarized_subst (constantCoeff_shift θ r) S.X S.Y S.polarized ha hb he
  X_below _ _ h := substXY_eq_zero S.X_below h
  Y_below _ _ h := substXY_eq_zero S.Y_below h
  a_supp i j h h' := by
    rw [substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ hr) S.X_below h] at h'
    exact S.a_supp i j h h'
  aQ := by
    have := S.hQm
    rw [substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ hr) S.X_below (by omega)]
    exact S.aQ
  G_eq i h1 h2 h3 := by
    have := S.hH
    rw [substXY_diag (constantCoeff_shift θ r) (coeff_one_shift θ hr) S.Y_below (by omega)]
    exact S.G_eq i h1 h2 h3
  g_per := S.g_per
  g_odd := S.g_odd
  g_blank := S.g_blank

/-- The change of order `r` leaves the totals below `m + r` unchanged. -/
theorem change_low (θ : K) (r : ℕ) (hr : 1 ≤ r) (i j : ℕ) (h : i + j < S.m + r) :
    (S.change θ r hr).X i j = S.X i j := by
  change substXY (shift θ r) S.X i j = S.X i j
  have term : ∀ p ∈ range (i + 1), ∀ q ∈ range (j + 1),
      powC (shift θ r) i p * powC (shift θ r) j q * S.X p q =
        powC PowerSeries.X i p * powC PowerSeries.X j q * S.X p q := by
    intro p hp q hq
    rw [mem_range] at hp hq
    by_cases hpq : p + q < S.m
    · rw [S.X_below p q hpq, mul_zero, mul_zero]
    rw [powC_shift θ r (by omega), powC_shift θ r (by omega), powC_X, powC_X]
  rw [← substXY_X S.X i j]
  exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => term p hp q hq

theorem change_lower (θ : K) (r : ℕ) (hr : 1 ≤ r) (low : S.Lower r) :
    (S.change θ r hr).Lower r := by
  intro i hi j hj h1 h2
  change (S.change θ r hr).m < i + j at h1
  change i + j < (S.change θ r hr).m + r at h2
  have h1 : S.m < i + j := h1
  have h2 : i + j < S.m + r := h2
  rw [S.change_low θ r hr i j h2]
  exact low i hi j hj h1 h2

/-- The fresh coefficient at `(m - q, q + r)`. -/
theorem change_fresh (θ : K) (r : ℕ) (hr : 1 ≤ r) (hrd : r < d) (q : ℕ) (hq : q ≤ S.m)
    (hdq : d ∣ q) :
    (S.change θ r hr).X (S.m - q) (q + r) =
      S.X (S.m - q) (q + r) + θ * q * S.X (S.m - q) q := by
  have hsrc : r ≤ S.m - q → S.X (S.m - q - r) (q + r) = 0 := by
    intro h
    by_contra hne
    have := (S.a_supp _ _ (by omega) hne).1
    have h1 : d ∣ S.m - q := Nat.dvd_sub S.hdm hdq
    have h2 := Nat.dvd_sub h1 this
    rw [show S.m - q - (S.m - q - r) = r by omega] at h2
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  have h := substXY_fresh (constantCoeff_shift θ r) PowerSeries.constantCoeff_X
    (coeff_one_shift θ hr) PowerSeries.coeff_one_X hr (δ := θ)
    (fun k hk => by
      rw [coeff_shift, PowerSeries.coeff_X, if_neg (show k ≠ r + 1 by omega), add_zero])
    (by
      rw [coeff_shift, PowerSeries.coeff_X, if_neg (show r + 1 ≠ 1 by omega), if_pos rfl,
        zero_add]) hq S.X_below hsrc
  rw [substXY_X] at h
  change substXY (shift θ r) S.X (S.m - q) (q + r) = _
  linear_combination h

/-- The multiplier which sets `x_Q = x_0`. -/
noncomputable def anchorCoeff (r : ℕ) : K :=
  (S.X S.m r - S.X (S.m - S.Q) (S.Q + r)) / (S.Q * S.X (S.m - S.Q) S.Q)

/-- After the change of variable of order `r` the slice is anchored at `Q`. -/
theorem anchored [CharZero K] [NeZero d] (r : ℕ) (hr : 0 < r) (hrc : r ≤ S.c) (low : S.Lower r) :
    let S' := S.change (S.anchorCoeff r) r hr
    let L := S'.layer r hr hrc (S.change_lower _ r hr low)
    L.x L.Q = L.strip.lift (L.Q - L.H) := by
  intro S' L
  have hd := S.hd
  have hQm := S.hQm
  have hQ := S.hQ
  have hH := S.hH
  have hm := S.hm
  have hrd : r < d := by omega
  have hQd : d ≤ S.Q := Nat.le_of_dvd hQ S.hdQ
  set θ := S.anchorCoeff r with hθ
  have aQ : S.X (S.m - S.Q) S.Q ≠ 0 := by
    rw [S.X_skew]
    exact neg_ne_zero.2 S.aQ
  have at_Q : S'.X (S.m - S.Q) (S.Q + r) = S.X S.m r := by
    rw [S.change_fresh θ r hr hrd S.Q (by omega) S.hdQ, hθ, anchorCoeff]
    have : (S.Q : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring
  have at_0 : S'.X S.m r = S.X S.m r := by
    have := S.change_fresh θ r hr hrd 0 (by omega) (dvd_zero d)
    simpa using this
  have e1 : L.x L.Q = S'.X (S.m - S.Q) (S.Q + r) := by
    change S'.ext S'.X ((S.m : ℤ) - S.Q) ((S.Q : ℤ) + r) = _
    rw [show (S.m : ℤ) - (S.Q : ℤ) = ((S.m - S.Q : ℕ) : ℤ) by omega, ← Nat.cast_add,
      S'.ext_nat]
    · change S.m - S.Q ≤ S.m + S.c
      omega
    · change S.Q + r ≤ S.m + S.c
      omega
  have e2 : L.x 0 = S'.X S.m r := by
    change S'.ext S'.X ((S.m : ℤ) - 0) (0 + (r : ℤ)) = _
    rw [sub_zero, zero_add, S'.ext_nat]
    · change S.m ≤ S.m + S.c
      omega
    · change r ≤ S.m + S.c
      omega
  have hs : L.strip.s = -(S.H : ℤ) := by
    have b := L.strip.s_bounds
    have c := L.strip.s_cast
    have c0 : (L.strip.A : ZMod d) = ((-(S.H : ℤ) : ℤ) : ZMod d) := by
      change (((S.m : ℤ) - S.H : ℤ) : ZMod d) = _
      rw [Int.cast_sub, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 S.hdm, zero_sub,
        Int.cast_neg]
    rw [c0] at c
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 c.symm
    have b1 : -((S.H : ℤ) + r) ≤ L.strip.s := b.1
    have b2 : L.strip.s < d - ((S.H : ℤ) + r) := b.2
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have hF : L.strip.F (((S.Q : ℤ) - S.H : ℤ) : ZMod d) = L.x 0 := by
    have e : (((S.Q : ℤ) - S.H : ℤ) : ZMod d) = (L.strip.A : ZMod d) := by
      change _ = ((((S.m : ℤ) - S.H : ℤ)) : ZMod d)
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        (ZMod.natCast_eq_zero_iff _ _).2 S.hdm, (ZMod.natCast_eq_zero_iff _ _).2 S.hdQ]
    rw [e, Strip.F_center, hs]
    change L.x (-(S.H : ℤ) + S.H) = _
    rw [neg_add_cancel]
  change L.x S.Q = L.strip.lift ((S.Q : ℤ) - S.H)
  have : L.strip.lift ((S.Q : ℤ) - S.H) = L.strip.F (((S.Q : ℤ) - S.H : ℤ) : ZMod d) := by
    refine if_pos ⟨?_, ?_⟩
    · change -((S.H : ℤ) + r) < (S.Q : ℤ) - S.H
      omega
    · change (S.Q : ℤ) - S.H < (S.m : ℤ) - S.H
      omega
  rw [this, hF, e2, at_0, ← at_Q]
  exact e1

end Carrier

/-- `(X', Y')` is obtained from `(X, Y)` by successive common changes of variable. -/
inductive Changed (X Y : ℕ → ℕ → K) : (ℕ → ℕ → K) → (ℕ → ℕ → K) → Prop
  | refl : Changed X Y X Y
  | step {X' Y' : ℕ → ℕ → K} (θ : K) (r : ℕ) : 1 ≤ r → Changed X Y X' Y' →
      Changed X Y (substXY (shift θ r) X') (substXY (shift θ r) Y')

/-- **`lem:whole-layer`.**  After successive common changes of variable, either every carrier
layer of positive cost through `c` vanishes, or at the first nonzero cost `r` the slice is the
completion of its strip, `X'_{i,m+r-i} = F (-i - H)`, the completion is skew, and it has a proper
period `k` dividing `d` and `H` with `c - r < k` and the two blanks. -/
theorem whole_layer_carrier [CharZero K] {d : ℕ} [NeZero d] (S : Carrier K d) :
    ∃ S' : Carrier K d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧ S'.g = S.g ∧
      Changed S.X S.Y S'.X S'.Y ∧
      (S'.Lower (S.c + 1) ∨
        ∃ (r : ℕ) (hr : 0 < r) (hrc : r ≤ S'.c) (low : S'.Lower r),
          let L := S'.layer r hr hrc low
          (∃ i, -L.r < i ∧ i < L.m ∧ L.x i ≠ 0) ∧
          (∀ i, -L.r < i → i < L.m → L.x i = L.strip.F ((i - L.H : ℤ) : ZMod d)) ∧
          (∀ s, L.strip.F (-(L.r : ZMod d) - s - L.H) = -L.strip.F (s - L.H)) ∧
          ∃ k : ℕ, 1 < k ∧ k < d ∧ k ∣ d ∧ (k : ℤ) ∣ L.H ∧
            (∀ s, L.strip.F (s + k) = L.strip.F s) ∧
            (∀ t : ℕ, (∀ s, L.strip.F (s + t) = L.strip.F s) → k ∣ t) ∧
            L.c - L.r < k ∧
            (∀ i : ℤ, 1 ≤ i → i ≤ L.c - L.r → L.strip.F ((i - L.H : ℤ) : ZMod d) = 0) ∧
            (∀ i : ℤ, -L.c ≤ i → i ≤ -L.r - 1 → L.strip.F ((i - L.H : ℤ) : ZMod d) = 0)) := by
  have main : ∀ n ≤ S.c, ∃ S' : Carrier K d, S'.m = S.m ∧ S'.H = S.H ∧ S'.c = S.c ∧ S'.Q = S.Q ∧
      S'.g = S.g ∧ Changed S.X S.Y S'.X S'.Y ∧
      (S'.Lower (n + 1) ∨
        ∃ (r : ℕ) (hr : 0 < r) (hrc : r ≤ S'.c) (low : S'.Lower r),
          let L := S'.layer r hr hrc low
          L.x L.Q = L.strip.lift (L.Q - L.H) ∧ ∃ i, -L.r < i ∧ i < L.m ∧ L.x i ≠ 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨S, rfl, rfl, rfl, rfl, rfl, .refl, Or.inl fun i _ j _ h1 h2 => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨S₁, e1, e2, e3, e4, e5, ch, h | h⟩ := ih (by omega)
      swap
      · exact ⟨S₁, e1, e2, e3, e4, e5, ch, Or.inr h⟩
      have hr : 0 < n + 1 := by omega
      have hrc : n + 1 ≤ S₁.c := by omega
      set θ := S₁.anchorCoeff (n + 1) with hθ
      set S₂ := S₁.change θ (n + 1) hr with hS₂
      have low : S₂.Lower (n + 1) := S₁.change_lower θ (n + 1) hr h
      have ch₂ : Changed S.X S.Y S₂.X S₂.Y := .step θ (n + 1) hr ch
      refine ⟨S₂, e1, e2, e3, e4, e5, ch₂, ?_⟩
      by_cases nz : ∃ i, -((n + 1 : ℕ) : ℤ) < i ∧ i < (S₂.m : ℤ) ∧ S₂.xL (n + 1) i ≠ 0
      · exact Or.inr ⟨n + 1, hr, hrc, low, S₁.anchored (n + 1) hr hrc h, nz⟩
      left
      intro i hi j hj h1 h2
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h3 | h3
      · exact low i hi j hj h1 (by omega)
      by_cases hi0 : i = 0
      · rw [hi0, S₂.X_row]
      by_cases hj0 : j = 0
      · rw [hj0, S₂.X_skew, S₂.X_row, neg_zero]
      have z : S₂.xL (n + 1) ((S₂.m : ℤ) - i) = 0 := by
        by_contra hz
        exact nz ⟨_, by omega, by omega, hz⟩
      unfold Carrier.xL at z
      rw [show (S₂.m : ℤ) - (S₂.m - i) = (i : ℤ) by ring,
        show (S₂.m : ℤ) - i + ((n + 1 : ℕ) : ℤ) = (j : ℤ) by
          have h4 : i + j = S₂.m + (n + 1) := h3
          omega, S₂.ext_nat _ _ _ hi hj] at z
      exact z
  obtain ⟨S', e1, e2, e3, e4, e5, ch, h | ⟨r, hr, hrc, low, anchor, nz⟩⟩ := main S.c le_rfl
  · exact ⟨S', e1, e2, e3, e4, e5, ch, Or.inl h⟩
  refine ⟨S', e1, e2, e3, e4, e5, ch, Or.inr ⟨r, hr, hrc, low, nz, ?_⟩⟩
  exact whole_layer cyclicSeparation _ anchor nz

/-! ### The data of a coequal pair -/

/-- The coefficient matrices of a coequal pair of span `m + c`, with the first-diagonal data of
`subsec:higher-choice`.  The skewness, the zero rows and `eq:polarized` are `prop:polarization`. -/
noncomputable def Carrier.ofCoequal {F G : Diagram} {d m H c Q : ℕ} (h : Coequal F G (m + c))
    (g : ZMod d → HField) (hH : H ≤ m) (hd : H + 2 * c + 3 ≤ d) (hdm : d ∣ m)
    (hm : 3 * d ≤ m + c) (hQ : 0 < Q) (hQm : 2 * Q ≤ m) (hdQ : d ∣ Q)
    (X_below : ∀ i j, i + j < m → ent h.xM i j = 0)
    (Y_below : ∀ i j, i + j < m - H → ent h.turn.xM i j = 0)
    (a_supp : ∀ i j, i + j = m → ent h.xM i j ≠ 0 → d ∣ i ∧ Q ≤ i ∧ i ≤ m - Q)
    (aQ : ent h.xM Q (m - Q) ≠ 0)
    (G_eq : ∀ i : ℕ, H < i → i < m → ¬((d : ℤ) ∣ (i : ℤ) - H ∧ d ∣ m - i) →
      ent h.turn.xM (i - H) (m - i) = g i)
    (g_per : ∀ t : ZMod d, (∀ s, g (s + t) = g s) → t = 0)
    (g_odd : ∀ s, g ((H : ZMod d) - s) = -g s)
    (g_blank : ∀ i : ℤ, -(c : ℤ) ≤ i → i ≤ H + c → g i = 0) : Carrier HField d where
  m := m
  H := H
  c := c
  Q := Q
  X := ent h.xM
  Y := ent h.turn.xM
  g := g
  hH := hH
  hd := hd
  hdm := hdm
  hm := hm
  hQ := hQ
  hQm := hQm
  hdQ := hdQ
  X_skew := h.ent_skew
  Y_skew := h.turn.ent_skew
  X_row j := by
    unfold ent
    split_ifs
    · exact h.xM_zero_row _
    · rfl
  Y_row j := by
    unfold ent
    split_ifs
    · exact h.turn.xM_zero_row _
    · rfl
  polarized _ ha _ hb _ he := h.polarized ha hb he
  X_below := X_below
  Y_below := Y_below
  a_supp := a_supp
  aQ := aQ
  G_eq := G_eq
  g_per := g_per
  g_odd := g_odd
  g_blank := g_blank

/-! ### The hypotheses of `whole_layer_carrier` are satisfiable with a nonzero layer -/

namespace CarrierWitness

private def aw (i : ℤ) : ℚ := if i = 10 then 1 else if i = 20 then -1 else 0

private def Xz (u v : ℤ) : ℚ :=
  if u + v = 30 then aw u else if u + v = 31 then witness_wx (30 - u) else 0

private def X (u v : ℕ) : ℚ := Xz u v

private def Y (u v : ℕ) : ℚ := if u + v = 30 then witness_wG u else 0

private theorem aw_skew (i : ℤ) : aw (30 - i) = -aw i := by
  unfold aw
  by_cases h1 : i = 10
  · subst h1; norm_num
  by_cases h2 : i = 20
  · subst h2; norm_num
  rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, neg_zero]

private theorem wx_skew (t : ℤ) : witness_wx (29 - t) = -witness_wx t := by
  unfold witness_wx
  by_cases h : -1 < t ∧ t < 30
  · rw [if_pos (by omega), if_pos h]
    split_ifs <;> first | omega | simp
  · rw [if_neg (by omega), if_neg h, neg_zero]

private theorem Xz_skew (u v : ℤ) : Xz u v = -Xz v u := by
  unfold Xz
  rw [add_comm v u]
  by_cases h1 : u + v = 30
  · rw [if_pos h1, if_pos h1, show v = 30 - u by omega, aw_skew, neg_neg]
  by_cases h2 : u + v = 31
  · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2,
      show 30 - v = 29 - (30 - u) by omega, wx_skew, neg_neg]
  rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, neg_zero]

private theorem Y_skew (u v : ℕ) : Y u v = -Y v u := by
  unfold Y
  rw [add_comm v u]
  split_ifs with h
  · rw [show (v : ℤ) = 30 - (u : ℤ) by omega, witness_wG_skew, neg_neg]
  · rw [neg_zero]

private theorem X_zero (u v : ℤ) (h : u = 0) : Xz u v = 0 := by
  subst h
  unfold Xz aw witness_wx
  split_ifs <;> first | rfl | omega

/-- The single split of one convolution of `eq:polarized`. -/
private theorem conv1 (a b e : ℕ) :
    ∑ p ∈ range (b + 1), X a p * Y (b - p) e =
      Xz a ((a : ℤ) + b + e - 30 - a) * witness_wG (30 - (e : ℤ)) := by
  have G0 : ∀ t : ℤ, t ≤ 0 → witness_wG t = 0 := fun t h => by
    unfold witness_wG; rw [if_neg (by omega)]
  by_cases h : e ≤ 30 ∧ 30 ≤ b + e
  · rw [sum_eq_single (b + e - 30)]
    · unfold X Y
      rw [if_pos (by omega),
        show (((b + e - 30 : ℕ)) : ℤ) = (a : ℤ) + b + e - 30 - a by omega,
        show ((b - (b + e - 30) : ℕ) : ℤ) = 30 - (e : ℤ) by omega]
    · intro p hp hne
      rw [mem_range] at hp
      unfold Y
      rw [if_neg (by omega), mul_zero]
    · intro hp
      exact absurd (mem_range.2 (by omega)) hp
  rw [sum_eq_zero]
  swap
  · intro p hp
    rw [mem_range] at hp
    unfold Y
    rw [if_neg (by omega), mul_zero]
  rcases not_and_or.1 h with h | h
  · rw [G0 _ (by omega), mul_zero]
  · by_cases hz : Xz a ((a : ℤ) + b + e - 30 - a) = 0
    · rw [hz, zero_mul]
    exfalso
    apply hz
    unfold Xz aw witness_wx
    split_ifs <;> first | rfl | omega

private theorem term (a b e : ℕ) :
    ∑ p ∈ range (b + 1), X a p * Y (b - p) e + ∑ p ∈ range (a + 1), X p b * Y e (a - p) =
      witness_wG (30 - (e : ℤ)) * (Xz a ((a : ℤ) + b + e - 30 - a)
        + Xz b ((a : ℤ) + b + e - 30 - b)) := by
  have second : ∑ p ∈ range (a + 1), X p b * Y e (a - p)
      = ∑ p ∈ range (a + 1), X b p * Y (a - p) e :=
    sum_congr rfl fun p _ => by
      rw [show X p b = -X b p from Xz_skew _ _, Y_skew e]; ring
  rw [second, conv1, conv1, show (b : ℤ) + a + e = (a : ℤ) + b + e by ring]
  ring

private theorem G_pair (j k : ℤ) (hj : -1 ≤ j) (hk : -1 ≤ k) (h : j + k = 10 ∨ j + k = 20) :
    witness_wG j + witness_wG k = 0 := by
  have low : ∀ s t : ℤ, -1 ≤ s → s ≤ 0 → (s + t = 10 ∨ s + t = 20) →
      witness_wG s + witness_wG t = 0 := by
    intro s t h1 h2 h3
    have z1 : witness_wG s = 0 := by unfold witness_wG; rw [if_neg (by omega)]
    have z2 : witness_wG t = 0 := by
      by_contra hc
      have := witness_wG_support t hc
      unfold witness_wG at hc
      rw [if_pos (by omega)] at hc
      have : (t : ZMod 10) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
      rw [this] at hc
      exact hc (by simp +decide [witness_wg])
    rw [z1, z2, add_zero]
  by_cases hj0 : j ≤ 0
  · exact low j k hj hj0 h
  by_cases hk0 : k ≤ 0
  · rw [add_comm]; exact low k j hk hk0 (by omega)
  have e : (k : ZMod 10) = -(j : ZMod 10) := by
    have : ((j + k : ℤ) : ZMod 10) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    rw [Int.cast_add] at this
    linear_combination this
  unfold witness_wG
  rw [if_pos (by omega : 0 < j ∧ j < 30), if_pos (by omega : 0 < k ∧ k < 30), e, witness_wg_odd,
    add_neg_cancel]

private theorem a_cyclic (i j k : ℤ) (hj : -1 ≤ j) (hk : -1 ≤ k) (hs : i + j + k = 30) :
    aw i * (witness_wG j + witness_wG k) = 0 := by
  by_cases h : aw i = 0
  · rw [h, zero_mul]
  have : i = 10 ∨ i = 20 := by
    unfold aw at h
    split_ifs at h with a b
    · exact Or.inl a
    · exact Or.inr b
    · exact absurd rfl h
  rw [G_pair j k hj hk (by omega), mul_zero]

private theorem x_cyclic (i j k : ℤ) (h1 : -1 ≤ i) (h3 : -1 ≤ j) (h5 : -1 ≤ k)
    (hs : i + j + k = 29) :
    witness_wx i * (witness_wG j + witness_wG k) + witness_wx j * (witness_wG k + witness_wG i)
      + witness_wx k * (witness_wG i + witness_wG j) = 0 := by
  have z : witness_wx (-1) = 0 ∧ witness_wG (-1) = 0 :=
    ⟨by unfold witness_wx; rw [if_neg (by omega)], by unfold witness_wG; rw [if_neg (by omega)]⟩
  by_cases ei : i = -1
  · subst ei
    rw [z.1, z.2]
    linear_combination witness_wx_axis j k h3 h5 (by omega)
  by_cases ej : j = -1
  · subst ej
    rw [z.1, z.2]
    linear_combination witness_wx_axis i k h1 h5 (by omega)
  by_cases ek : k = -1
  · subst ek
    rw [z.1, z.2]
    linear_combination witness_wx_axis i j h1 h3 (by omega)
  linear_combination witness_wx_pair i j k (by omega) (by omega) (by omega) (by omega) hs +
    witness_wx_pair j k i (by omega) (by omega) (by omega) (by omega) (by omega) +
    witness_wx_pair k i j (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem polarized (a : ℕ) (ha : a ≤ 31) (b : ℕ) (hb : b ≤ 31) (e : ℕ) (he : e ≤ 31) :
    (∑ p ∈ range (b + 1), X a p * Y (b - p) e + ∑ p ∈ range (a + 1), X p b * Y e (a - p))
      + (∑ p ∈ range (e + 1), X b p * Y (e - p) a + ∑ p ∈ range (b + 1), X p e * Y a (b - p))
      + (∑ p ∈ range (a + 1), X e p * Y (a - p) b + ∑ p ∈ range (e + 1), X p a * Y b (e - p))
      = 0 := by
  rw [term a b e, term b e a, term e a b,
    show (b : ℤ) + e + a = (a : ℤ) + b + e by ring,
    show (e : ℤ) + a + b = (a : ℤ) + b + e by ring]
  set T : ℤ := (a : ℤ) + b + e with hT
  by_cases h60 : T = 60
  · have c : ∀ t : ℕ, Xz t (T - 30 - t) = -aw (30 - t) := fun t => by
      unfold Xz
      rw [if_pos (by omega), aw_skew, neg_neg]
    rw [c, c, c]
    linear_combination -a_cyclic (30 - a) (30 - e) (30 - b) (by omega) (by omega) (by omega)
      - a_cyclic (30 - e) (30 - b) (30 - a) (by omega) (by omega) (by omega)
      - a_cyclic (30 - b) (30 - a) (30 - e) (by omega) (by omega) (by omega)
  by_cases h61 : T = 61
  · have c : ∀ t : ℕ, Xz t (T - 30 - t) = witness_wx (30 - t) := fun t => by
      unfold Xz
      rw [if_neg (by omega), if_pos (by omega)]
    rw [c, c, c]
    linear_combination x_cyclic (30 - a) (30 - e) (30 - b) (by omega) (by omega) (by omega)
      (by omega)
  have c : ∀ t : ℕ, Xz t (T - 30 - t) = 0 := fun t => by
    unfold Xz
    rw [if_neg (by omega), if_neg (by omega)]
  rw [c, c, c]
  ring

/-- A `Carrier` with a nonzero first layer. -/
def carrier : Carrier ℚ 10 where
  m := 30
  H := 0
  c := 1
  Q := 10
  X := X
  Y := Y
  g := witness_wg
  hH := by norm_num
  hd := by norm_num
  hdm := by norm_num
  hm := by norm_num
  hQ := by norm_num
  hQm := by norm_num
  hdQ := by norm_num
  X_skew _ _ := Xz_skew _ _
  Y_skew := Y_skew
  X_row _ := X_zero _ _ rfl
  Y_row j := by
    unfold Y
    split_ifs
    · unfold witness_wG; rw [if_neg (by omega)]
    · rfl
  polarized := polarized
  X_below i j h := by
    unfold X Xz
    rw [if_neg (by omega), if_neg (by omega)]
  Y_below i j h := by
    unfold Y
    rw [if_neg (by omega)]
  a_supp i j h h' := by
    unfold X Xz at h'
    rw [if_pos (by omega)] at h'
    unfold aw at h'
    split_ifs at h' with a b
    · have : i = 10 := by omega
      subst this; norm_num
    · have : i = 20 := by omega
      subst this; norm_num
    · exact absurd rfl h'
  aQ := by
    change Xz 10 20 ≠ 0
    norm_num [Xz, aw]
  G_eq i h1 h2 _ := by
    change (if (i - 0) + (30 - i) = 30 then witness_wG ((i - 0 : ℕ) : ℤ) else 0) = _
    rw [if_pos (by omega), Nat.sub_zero]
    unfold witness_wG
    rw [if_pos (by omega), Int.cast_natCast]
  g_per h hh := by
    have h2 := hh 2
    revert h2
    unfold witness_wg
    fin_cases h
    all_goals intro h2
    · exact rfl
    all_goals (simp +decide at h2 <;> norm_num at h2)
  g_odd s := by rw [Nat.cast_zero, zero_sub]; exact witness_wg_odd s
  g_blank t h1 h2 := by
    have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl | rfl <;> simp +decide [witness_wg]

/-- The first layer of the witness is nonzero. -/
example : carrier.Lower 1 ∧ carrier.xL 1 0 ≠ 0 := by
  refine ⟨fun i _ j _ h1 h2 => ?_, ?_⟩
  · change 30 < i + j at h1
    change i + j < 30 + 1 at h2
    omega
  · have : carrier.xL 1 0 = Xz 30 1 := by
      change carrier.ext carrier.X ((30 : ℤ) - 0) (0 + ((1 : ℕ) : ℤ)) = _
      rw [show (30 : ℤ) - 0 = ((30 : ℕ) : ℤ) by norm_num, zero_add,
        carrier.ext_nat _ _ _ (show 30 ≤ 30 + 1 by norm_num) (show 1 ≤ 30 + 1 by norm_num)]
      rfl
    rw [this]
    norm_num [Xz, witness_wx]

end CarrierWitness

end SkewExistenceAyb.Layers
