/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.TaylorGap

/-!
# Where the counting circle sits

`zeroCount_Phi_eq` counts the zeros inside any circle the `k`-th Taylor term dominates, and the
Hadamard gap `mlRatio_gap` leaves a whole annulus of admissible radii, from `4r_k` up to
`r_{k+1}/4`.  Which radius to take is decided by what the count has to be compared against: the
Rouché discs of `subsec:Newton-ML` sit at `s_k ≈ (k+1/2)m`, so the circle must land between two
of them.  Taking it at the exact power `((k+1)m)^m` makes that comparison linear.

`facBlock_sq_ge` and `facBlock_sq_le` bracket a block of `m` consecutive integers between the
geometric and the arithmetic mean of its endpoints, and that is what puts `((k+1)m)^m` inside
the admissible annulus:

* `four_mul_mlRatio_le` — `4r_k ≤ ((k+1)m)^m`, from the arithmetic mean of the block;
* `four_mul_pow_le_mlRatio` — `4((k+1)m)^m ≤ r_{k+1}`, from the geometric mean.

So `((k+1)m)^m` is an admissible radius at `θ = 1/4`, and its `m`-th root is `(k+1)m` exactly —
clear of `s_k ≈ (k+1/2)m` below and of `s_{k+1} ≈ (k+3/2)m` above, by a linear comparison with
no root extraction anywhere.
-/

namespace NewtonBoundary

variable {m : ℕ}

/-! ### The circle at `((k+1)m)^m`

Taking the counting circle at an exact power, rather than at the geometric mean of the two
ratios, costs nothing — the Hadamard gap leaves a whole annulus of admissible radii — and buys
the placement outright: `(((k+1)m)^m)^{1/m}` is `(k+1)m` on the nose, which sits between the
two-term zeros `s_k ≈ (k+1/2)m` and `s_{k+1} ≈ (k+3/2)m` by a linear comparison.

The price is a slightly stronger gap hypothesis, `5(k+1) ≤ m` in place of `4(k+1) ≤ m`, and both
sides then come out of Bernoulli's inequality: `((2k+2)/(2k+1))^{2k+1} ≥ 2` below and
`((10k+19)/(10k+10))^{k+1} ≥ 19/10` above, the latter raised to the fifth power, where
`(19/10)^5 > 16`. -/

/-- Squares reflect the order on the naturals. -/
theorem le_of_sq_le_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hcon
  push Not at hcon
  exact absurd h (not_le.mpr (Nat.pow_lt_pow_left hcon (by omega)))

/-- Extending the exponent of a power inequality with a larger base. -/
theorem mul_pow_le_pow_of_le {a b c p q : ℕ} (hab : b ≤ a) (hpq : p ≤ q)
    (h : c * b ^ p ≤ a ^ p) : c * b ^ q ≤ a ^ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  calc c * b ^ (p + d) = (c * b ^ p) * b ^ d := by rw [pow_add]; ring
    _ ≤ a ^ p * a ^ d := Nat.mul_le_mul h (Nat.pow_le_pow_left hab d)
    _ = a ^ (p + d) := (pow_add a p d).symm

theorem pow_mul_comm' (a p q : ℕ) : a ^ (p * q) = (a ^ q) ^ p := by
  rw [Nat.mul_comm, pow_mul]

/-- `19(10k+10)^{k+1} ≤ 10(10k+19)^{k+1}`: Bernoulli at `x = 9/(10(k+1))`. -/
theorem bern_nineteen (k : ℕ) :
    19 * (10 * k + 10) ^ (k + 1) ≤ 10 * (10 * k + 19) ^ (k + 1) := by
  have hk : (0 : ℝ) < 10 * (k : ℝ) + 10 := by positivity
  have hx : (0 : ℝ) < 9 / (10 * (k : ℝ) + 10) := by positivity
  have hbern := one_add_mul_le_pow (a := 9 / (10 * (k : ℝ) + 10)) (by linarith) (k + 1)
  have hval : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (9 / (10 * (k : ℝ) + 10)) = 19 / 10 := by
    push_cast
    field_simp
    ring
  rw [hval] at hbern
  have hrw : (1 : ℝ) + 9 / (10 * (k : ℝ) + 10)
      = (10 * (k : ℝ) + 19) / (10 * (k : ℝ) + 10) := by
    field_simp
    ring
  rw [hrw, div_pow, le_div_iff₀ (by positivity)] at hbern
  have hfin : (19 : ℝ) * (10 * (k : ℝ) + 10) ^ (k + 1)
      ≤ 10 * (10 * (k : ℝ) + 19) ^ (k + 1) := by linarith
  exact_mod_cast hfin

/-- **Below the circle.**  `4r_k ≤ ((k+1)m)^m`, from the arithmetic-mean bound on the block and
`2(2k+1)^{2k+1} ≤ (2k+2)^{2k+1}` raised to the fourth power. -/
theorem four_mul_mlRatio_le (hm : 1 ≤ m) {k : ℕ} (hmk : 5 * (k + 1) ≤ m) :
    4 * mlRatio m k ≤ ((k + 1) * m) ^ m := by
  have hb : 16 * (2 * k + 1) ^ (4 * (2 * k + 1)) ≤ (2 * k + 2) ^ (4 * (2 * k + 1)) := by
    have h2 : 2 * (2 * k + 1) ^ (2 * k + 1) ≤ (2 * k + 2) ^ (2 * k + 1) := by
      have := two_mul_pow_le (2 * k)
      simpa using this
    rw [pow_mul_comm' (2 * k + 1) 4 (2 * k + 1), pow_mul_comm' (2 * k + 2) 4 (2 * k + 1)]
    calc 16 * ((2 * k + 1) ^ (2 * k + 1)) ^ 4 = (2 * (2 * k + 1) ^ (2 * k + 1)) ^ 4 := by ring
      _ ≤ ((2 * k + 2) ^ (2 * k + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
  have hbase : 16 * (2 * k + 1) ^ (2 * m) ≤ (2 * k + 2) ^ (2 * m) :=
    mul_pow_le_pow_of_le (by omega) (by omega) hb
  have hsq : 4 ^ m * mlRatio m k ^ 2 ≤ ((2 * k + 1) * m - 1) ^ (2 * m) := by
    have hfb := facBlock_sq_le (k * m) m hm
    have he : 2 * (k * m) + m - 1 = (2 * k + 1) * m - 1 := by ring_nf
    rw [he] at hfb
    rw [mlRatio]; exact hfb
  have hfour : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  have hstep : 16 * (4 ^ m * mlRatio m k ^ 2) ≤ 4 ^ m * ((k + 1) * m) ^ (2 * m) := by
    calc 16 * (4 ^ m * mlRatio m k ^ 2)
        ≤ 16 * ((2 * k + 1) * m - 1) ^ (2 * m) := Nat.mul_le_mul_left _ hsq
      _ ≤ 16 * ((2 * k + 1) * m) ^ (2 * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 16 * (2 * k + 1) ^ (2 * m) * m ^ (2 * m) := by rw [mul_pow]; ring
      _ ≤ (2 * k + 2) ^ (2 * m) * m ^ (2 * m) := Nat.mul_le_mul_right _ hbase
      _ = 2 ^ (2 * m) * ((k + 1) * m) ^ (2 * m) := by
          rw [mul_pow, show (2 * k + 2) = 2 * (k + 1) from by ring, mul_pow]
          ring
      _ = 4 ^ m * ((k + 1) * m) ^ (2 * m) := by rw [hfour]
  have h4 : 0 < 4 ^ m := pow_pos (by omega) m
  have h2 : 16 * mlRatio m k ^ 2 ≤ ((k + 1) * m) ^ (2 * m) := by
    refine Nat.le_of_mul_le_mul_left ?_ h4
    calc 4 ^ m * (16 * mlRatio m k ^ 2) = 16 * (4 ^ m * mlRatio m k ^ 2) := by ring
      _ ≤ 4 ^ m * ((k + 1) * m) ^ (2 * m) := hstep
  refine le_of_sq_le_sq ?_
  calc (4 * mlRatio m k) ^ 2 = 16 * mlRatio m k ^ 2 := by ring
    _ ≤ ((k + 1) * m) ^ (2 * m) := h2
    _ = (((k + 1) * m) ^ m) ^ 2 := pow_mul_comm' ((k + 1) * m) 2 m

/-- **Above the circle.**  `4((k+1)m)^m ≤ r_{k+1}`, from the geometric-mean bound on the block
and `19(10k+10)^{k+1} ≤ 10(10k+19)^{k+1}` raised to the fifth power. -/
theorem four_mul_pow_le_mlRatio (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hmk : 5 * (k + 1) ≤ m) :
    4 * ((k + 1) * m) ^ m ≤ mlRatio m (k + 1) := by
  have hm10 : 10 ≤ m := by omega
  have hb5 : 16 * (10 * k + 10) ^ (5 * (k + 1)) ≤ (10 * k + 19) ^ (5 * (k + 1)) := by
    have h := bern_nineteen k
    have hpow : (19 * (10 * k + 10) ^ (k + 1)) ^ 5 ≤ (10 * (10 * k + 19) ^ (k + 1)) ^ 5 :=
      Nat.pow_le_pow_left h 5
    rw [mul_pow, mul_pow] at hpow
    have hnum : (19 : ℕ) ^ 5 = 2476099 := by norm_num
    have hden : (10 : ℕ) ^ 5 = 100000 := by norm_num
    rw [hnum, hden] at hpow
    rw [pow_mul_comm' (10 * k + 10) 5 (k + 1), pow_mul_comm' (10 * k + 19) 5 (k + 1)]
    have h100 : 0 < 100000 := by norm_num
    refine Nat.le_of_mul_le_mul_left ?_ h100
    calc 100000 * (16 * ((10 * k + 10) ^ (k + 1)) ^ 5)
        = 1600000 * ((10 * k + 10) ^ (k + 1)) ^ 5 := by ring
      _ ≤ 2476099 * ((10 * k + 10) ^ (k + 1)) ^ 5 :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 100000 * ((10 * k + 19) ^ (k + 1)) ^ 5 := hpow
  have hbase : 16 * (10 * k + 10) ^ m ≤ (10 * k + 19) ^ m :=
    mul_pow_le_pow_of_le (by omega) (by omega) hb5
  have hXY : (10 * k + 19) * (((k + 1) * m) ^ 2)
      ≤ (10 * k + 10) * ((k + 1) * m * ((k + 2) * m - 1)) := by
    have h1 : (10 * k + 19) * m ≤ 10 * ((k + 2) * m - 1) := by
      have hkm : 10 ≤ (k + 2) * m := by nlinarith [hm10]
      have he : 10 * ((k + 2) * m - 1) = 10 * ((k + 2) * m) - 10 := by omega
      have h2 : 10 * ((k + 2) * m) = (10 * k + 20) * m := by ring
      have h3 : (10 * k + 20) * m = (10 * k + 19) * m + m := by ring
      omega
    calc (10 * k + 19) * (((k + 1) * m) ^ 2)
        = ((10 * k + 19) * m) * ((k + 1) * ((k + 1) * m)) := by ring
      _ ≤ (10 * ((k + 2) * m - 1)) * ((k + 1) * ((k + 1) * m)) := Nat.mul_le_mul_right _ h1
      _ = (10 * k + 10) * ((k + 1) * m * ((k + 2) * m - 1)) := by ring
  have hXYm : 16 * (((k + 1) * m) ^ 2) ^ m ≤ ((k + 1) * m * ((k + 2) * m - 1)) ^ m := by
    set X : ℕ := ((k + 1) * m) ^ 2 with hX
    set Y : ℕ := (k + 1) * m * ((k + 2) * m - 1) with hY
    have hpow : ((10 * k + 19) * X) ^ m ≤ ((10 * k + 10) * Y) ^ m :=
      Nat.pow_le_pow_left hXY m
    rw [mul_pow, mul_pow] at hpow
    have hb0 : 0 < (10 * k + 10) ^ m := pow_pos (by omega) m
    refine Nat.le_of_mul_le_mul_left ?_ hb0
    calc (10 * k + 10) ^ m * (16 * X ^ m)
        = (16 * (10 * k + 10) ^ m) * X ^ m := by ring
      _ ≤ (10 * k + 19) ^ m * X ^ m := Nat.mul_le_mul_right _ hbase
      _ ≤ (10 * k + 10) ^ m * Y ^ m := hpow
  have hge : ((k + 1) * m * ((k + 2) * m - 1)) ^ m ≤ mlRatio m (k + 1) ^ 2 := by
    have hfb := facBlock_sq_ge ((k + 1) * m) m hm
    have he : (k + 1) * m + m - 1 = (k + 2) * m - 1 := by ring_nf
    rw [he] at hfb
    rw [mlRatio]; exact hfb
  refine le_of_sq_le_sq ?_
  calc (4 * ((k + 1) * m) ^ m) ^ 2 = 16 * (((k + 1) * m) ^ m) ^ 2 := by ring
    _ = 16 * (((k + 1) * m) ^ 2) ^ m := by
        congr 1
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ ((k + 1) * m * ((k + 2) * m - 1)) ^ m := hXYm
    _ ≤ mlRatio m (k + 1) ^ 2 := hge

end NewtonBoundary
