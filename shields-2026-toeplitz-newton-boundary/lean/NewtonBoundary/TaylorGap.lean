/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.FactorialBlock
import NewtonBoundary.PhiEntire
import Shields.Analysis.Complex.DominantCoeff

/-!
# Counting the zeros of `Φ_m` off its Taylor coefficients

The two-term asymptotic of `subsec:Newton-ML` localizes the zeros of `Φ_m` only once the `m-2`
subdominant exponentials of `eq:root-unity-ML` have died away, which takes `s ≳ m^2\log m`.  The
first zero sits at `s ≈ 4m/e`, so an initial segment of order `m\log m` discs is out of that
estimate's reach, and no termwise bound recovers it: at `s_k` the subdominant terms are
simultaneously near a zero of their own cosine and then alternate in sign, so the true remainder
falls far below the triangle inequality.

The series settles that segment instead.  `Φ_m(λ) = Σ(-1)^n c_nλ^n` with
`c_n = (m-1)!/((n+1)m-1)!`, and consecutive coefficients stand in the ratio
`r_n = c_{n-1}/c_n = ∏_{i<m}(nm+i)`, a block of `m` consecutive integers.  `facBlock_gap` makes
those ratios grow by a factor of `16` at each step as long as `4(k+1) ≤ m`, and a factor that
large is a Hadamard gap: on a circle between `r_k` and `r_{k+1}` the single term `c_kλ^k`
outweighs the whole rest of the series, so `Φ_m` has exactly `k` zeros inside it.

## Main results

* `mlCoeff_eq_mul_succ` — `c_n = r_{n+1}c_{n+1}`, the ratio identity.
* `mlRatio_mono`, `mlRatio_gap` — the ratios increase, and separate by `16` below `m/4`.
* `zeroCount_Phi_eq` — the count: exactly `k` zeros inside a circle the `k`-th term dominates.
-/

open Metric Filter

namespace NewtonBoundary

variable {m : ℕ}

/-- `c_n = (m-1)!/((n+1)m-1)!`, the modulus of the `n`-th Taylor coefficient of `Φ_m`. -/
noncomputable def mlCoeff (m n : ℕ) : ℝ :=
  (Nat.factorial (m - 1) : ℝ) / (Nat.factorial ((n + 1) * m - 1) : ℝ)

/-- `r_n = c_{n-1}/c_n`, the block of `m` consecutive integers starting at `nm`. -/
def mlRatio (m n : ℕ) : ℕ := facBlock (n * m) m

theorem mlCoeff_pos (m n : ℕ) : 0 < mlCoeff m n :=
  div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem one_le_mul (hm : 1 ≤ m) (n : ℕ) : 1 ≤ (n + 1) * m :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem mlRatio_pos (hm : 1 ≤ m) (n : ℕ) : 0 < mlRatio m (n + 1) := by
  simp only [mlRatio, facBlock]
  refine Finset.prod_pos fun i _ => ?_
  have := one_le_mul hm n
  omega

/-- **The ratio identity.**  `c_n = r_{n+1}c_{n+1}`: dividing the two factorials leaves the block
of `m` consecutive integers from `(n+1)m`. -/
theorem mlCoeff_eq_mul_succ (hm : 1 ≤ m) (n : ℕ) :
    mlCoeff m n = (mlRatio m (n + 1) : ℝ) * mlCoeff m (n + 1) := by
  have h1 : 1 ≤ (n + 1) * m := one_le_mul hm n
  have hexp : (n + 1 + 1) * m = (n + 1) * m + m := by ring
  have hb : (n + 1) * m - 1 + m = (n + 1 + 1) * m - 1 := by rw [hexp]; omega
  have hb1 : (n + 1) * m - 1 + 1 = (n + 1) * m := by omega
  have hfac := factorial_eq_mul_facBlock ((n + 1) * m - 1) m
  rw [hb, hb1] at hfac
  have hcast : (Nat.factorial ((n + 1 + 1) * m - 1) : ℝ)
      = (Nat.factorial ((n + 1) * m - 1) : ℝ) * (facBlock ((n + 1) * m) m : ℝ) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ℝ)) hfac
  have hne1 : (Nat.factorial ((n + 1) * m - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hne2 : (facBlock ((n + 1) * m) m : ℝ) ≠ 0 := by
    have := mlRatio_pos hm n
    rw [mlRatio] at this
    exact_mod_cast this.ne'
  rw [mlCoeff, mlCoeff, mlRatio, hcast]
  field_simp

/-- The ratios increase: a later block is termwise larger. -/
theorem mlRatio_le_succ (m n : ℕ) : mlRatio m n ≤ mlRatio m (n + 1) := by
  simp only [mlRatio, facBlock]
  refine Finset.prod_le_prod fun i _ => ?_
  have : n * m ≤ (n + 1) * m := Nat.mul_le_mul_right m (by omega)
  omega

theorem mlRatio_mono (m : ℕ) {n n' : ℕ} (h : n ≤ n') : mlRatio m n ≤ mlRatio m n' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
      refine le_trans ih ?_
      have : n + (d + 1) = (n + d) + 1 := by omega
      rw [this]
      exact mlRatio_le_succ m (n + d)

/-- `2(k+1)^{k+1} ≤ (k+2)^{k+1}`, the Bernoulli step behind the gap. -/
theorem two_mul_pow_le (k : ℕ) : 2 * (k + 1) ^ (k + 1) ≤ (k + 2) ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : ((k : ℝ) + 1) ≠ 0 := ne_of_gt hk
  have hinv : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hneg : (-2 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by linarith
  have hbern := one_add_mul_le_pow hneg (k + 1)
  have hval : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 2 := by
    push_cast; field_simp; ring
  rw [hval] at hbern
  have hrw : (1 : ℝ) + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    field_simp; ring
  rw [hrw, div_pow, le_div_iff₀ (by positivity)] at hbern
  have : (2 : ℝ) * ((k : ℝ) + 1) ^ (k + 1) ≤ ((k : ℝ) + 2) ^ (k + 1) := by linarith
  exact_mod_cast this

/-- **The Hadamard gap.**  Below `m/4` consecutive ratios separate by a factor of `16`. -/
theorem mlRatio_gap (hm : 1 ≤ m) {k : ℕ} (h : 4 * (k + 1) ≤ m) :
    16 * mlRatio m k ≤ mlRatio m (k + 1) := by
  have hpow : 16 * (k + 1) ^ m ≤ (k + 2) ^ m := by
    obtain ⟨t, ht⟩ : ∃ t, m = 4 * (k + 1) + t := ⟨m - 4 * (k + 1), by omega⟩
    subst ht
    have e1 : (k + 1) ^ (4 * (k + 1)) = ((k + 1) ^ (k + 1)) ^ 4 := by
      rw [mul_comm, pow_mul]
    have e2 : (k + 2) ^ (4 * (k + 1)) = ((k + 2) ^ (k + 1)) ^ 4 := by
      rw [mul_comm, pow_mul]
    have h4 : 16 * ((k + 1) ^ (k + 1)) ^ 4 ≤ ((k + 2) ^ (k + 1)) ^ 4 := by
      have hb := two_mul_pow_le k
      calc 16 * ((k + 1) ^ (k + 1)) ^ 4 = (2 * (k + 1) ^ (k + 1)) ^ 4 := by ring
        _ ≤ ((k + 2) ^ (k + 1)) ^ 4 := Nat.pow_le_pow_left hb 4
    have hts : (k + 1) ^ t ≤ (k + 2) ^ t := Nat.pow_le_pow_left (by omega) t
    have hA : (k + 1) ^ (4 * (k + 1) + t) = ((k + 1) ^ (k + 1)) ^ 4 * (k + 1) ^ t := by
      rw [← e1, ← pow_add]
    have hB : (k + 2) ^ (4 * (k + 1) + t) = ((k + 2) ^ (k + 1)) ^ 4 * (k + 2) ^ t := by
      rw [← e2, ← pow_add]
    calc 16 * (k + 1) ^ (4 * (k + 1) + t)
        = 16 * ((k + 1) ^ (k + 1)) ^ 4 * (k + 1) ^ t := by rw [hA]; ring
      _ ≤ ((k + 2) ^ (k + 1)) ^ 4 * (k + 2) ^ t := Nat.mul_le_mul h4 hts
      _ = (k + 2) ^ (4 * (k + 1) + t) := hB.symm
  have hgap := facBlock_gap (n := k) (m := m)
  have hkpos : 0 < (k + 1) ^ m := pow_pos (by omega) m
  have hmul : 16 * ((k + 1) ^ m * mlRatio m k) ≤ (k + 1) ^ m * mlRatio m (k + 1) := by
    calc 16 * ((k + 1) ^ m * mlRatio m k) = (16 * (k + 1) ^ m) * facBlock (k * m) m := by
          rw [mlRatio]; ring
      _ ≤ (k + 2) ^ m * facBlock (k * m) m := Nat.mul_le_mul_right _ hpow
      _ ≤ (k + 1) ^ m * facBlock ((k + 1) * m) m := hgap
      _ = (k + 1) ^ m * mlRatio m (k + 1) := by rw [mlRatio]
  refine Nat.le_of_mul_le_mul_left ?_ hkpos
  calc (k + 1) ^ m * (16 * mlRatio m k) = 16 * ((k + 1) ^ m * mlRatio m k) := by ring
    _ ≤ (k + 1) ^ m * mlRatio m (k + 1) := hmul

/-! ### The series -/

/-- `eq:Phi-m` with the coefficients named. -/
theorem Phi_eq_tsum (hm : 1 ≤ m) (lam : ℂ) :
    Phi m lam = ∑' n : ℕ, ((-1 : ℂ)) ^ n * (mlCoeff m n : ℝ) * lam ^ n := by
  rw [Phi, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hmul : m * j + m = (j + 1) * m := by ring
  have hidx : m * j + m - 1 = (j + 1) * m - 1 := by omega
  rw [hidx, mlCoeff]
  have hne : (Nat.factorial ((j + 1) * m - 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  rw [neg_pow]
  field_simp

/-- The coefficient series converges absolutely on every disc. -/
theorem summable_mlCoeff (hm : 1 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun n : ℕ => mlCoeff m n * R ^ n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mlCoeff_pos m n).le (pow_nonneg hR n))
    (fun n => ?_) ((Real.summable_pow_div_factorial R).mul_left (Nat.factorial (m - 1) : ℝ))
  have h1 : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  have h2 : (n + 1) * m = n * m + m := by ring
  have hj : n ≤ (n + 1) * m - 1 := by omega
  have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial ((n + 1) * m - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hposn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc mlCoeff m n * R ^ n
      = (Nat.factorial (m - 1) : ℝ) * (R ^ n / (Nat.factorial ((n + 1) * m - 1) : ℝ)) := by
        rw [mlCoeff]; ring
    _ ≤ (Nat.factorial (m - 1) : ℝ) * (R ^ n / (Nat.factorial n : ℝ)) := by
        have hrn : (0 : ℝ) ≤ R ^ n := pow_nonneg hR n
        have hfpos : (0 : ℝ) ≤ (Nat.factorial (m - 1) : ℝ) := by positivity
        gcongr

/-! ### The count -/

/-- **The zero count from a dominant coefficient.**  On a circle where the `k`-th term of the
Taylor series outweighs all the others, `Φ_m` has exactly `k` zeros inside. -/
theorem zeroCount_Phi_eq (hm : 1 ≤ m) {R θ : ℝ} {k : ℕ} (hR : 0 < R)
    (hθ0 : 0 < θ) (hθ : 3 * θ < 1)
    (hup : R ≤ θ * (mlRatio m (k + 1) : ℝ))
    (hdown : ∀ n, n < k → (mlRatio m (n + 1) : ℝ) ≤ θ * R) :
    Shields.zeroCount (Phi m) 0 R = k := by
  have hθ1 : θ < 1 := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hbase : 0 < mlCoeff m k * R ^ k := mul_pos (mlCoeff_pos m k) (pow_pos hR k)
  have hA : ∀ n, k ≤ n → mlCoeff m (n + 1) * R ≤ θ * mlCoeff m n := by
    intro n hn
    have hrle : (mlRatio m (k + 1) : ℝ) ≤ (mlRatio m (n + 1) : ℝ) := by
      exact_mod_cast mlRatio_mono m (by omega : k + 1 ≤ n + 1)
    have hRle : R ≤ θ * (mlRatio m (n + 1) : ℝ) := by nlinarith
    have hid := mlCoeff_eq_mul_succ hm n
    nlinarith [mlCoeff_pos m (n + 1)]
  have hB : ∀ n, n < k → mlCoeff m n ≤ θ * R * mlCoeff m (n + 1) := by
    intro n hn
    have hid := mlCoeff_eq_mul_succ hm n
    nlinarith [mlCoeff_pos m (n + 1), hdown n hn]
  have htail := Shields.tsum_ite_le_of_geometric (c := mlCoeff m) (R := R) (θ := θ) (k := k)
    (fun n => mlCoeff_pos m n) hR hθ0 hθ1 (summable_mlCoeff hm R hR.le) hA hB
  have hanal : AnalyticOnNhd ℂ (Phi m) (closedBall 0 R) :=
    fun z _ => (differentiable_Phi hm).analyticAt z
  have hane : ((-1 : ℂ) ^ k * (mlCoeff m k : ℝ)) ≠ 0 := by
    refine mul_ne_zero (by simp) ?_
    exact_mod_cast (mlCoeff_pos m k).ne'
  have hnorm : ‖((-1 : ℂ) ^ k * (mlCoeff m k : ℝ))‖ = mlCoeff m k := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mlCoeff_pos m k)]
  refine Shields.zeroCount_eq_of_tsum_lt (B := 2 * θ / (1 - θ) * (mlCoeff m k * R ^ k))
    hR hane hanal ?_ ?_
  · intro z hz
    have hzn : ‖z‖ = R := by simpa using mem_sphere_zero_iff_norm.mp hz
    have hnt : ∀ n : ℕ, ‖((-1 : ℂ)) ^ n * (mlCoeff m n : ℝ) * z ^ n‖ = mlCoeff m n * R ^ n := by
      intro n
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mlCoeff_pos m n), hzn]
    have hts : Summable fun n : ℕ => ((-1 : ℂ)) ^ n * (mlCoeff m n : ℝ) * z ^ n := by
      refine Summable.of_norm ((summable_mlCoeff hm R hR.le).congr fun n => (hnt n).symm)
    have hsplit : Phi m z - ((-1 : ℂ) ^ k * (mlCoeff m k : ℝ)) * z ^ k
        = ∑' n, (if n = k then 0
            else ((-1 : ℂ)) ^ n * (mlCoeff m n : ℝ) * z ^ n) := by
      rw [Phi_eq_tsum hm z, hts.tsum_eq_add_tsum_ite k]
      ring
    have hitenorm : ∀ n : ℕ,
        ‖(if n = k then 0 else ((-1 : ℂ)) ^ n * (mlCoeff m n : ℝ) * z ^ n)‖
          = (if n = k then 0 else mlCoeff m n * R ^ n) := by
      intro n
      by_cases h : n = k
      · rw [ite_eq_left h, ite_eq_left h, norm_zero]
      · rw [ite_eq_right h, ite_eq_right h, hnt n]
    have hsummite : Summable fun n : ℕ => (if n = k then 0 else mlCoeff m n * R ^ n) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_mlCoeff hm R hR.le)
      · by_cases h : n = k
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact mul_nonneg (mlCoeff_pos m n).le (pow_nonneg hR.le n)
      · by_cases h : n = k
        · rw [ite_eq_left h]; exact mul_nonneg (mlCoeff_pos m n).le (pow_nonneg hR.le n)
        · rw [ite_eq_right h]
    rw [hsplit]
    refine le_trans (norm_tsum_le_tsum_norm (hsummite.congr fun n => (hitenorm n).symm)) ?_
    refine le_trans (le_of_eq (tsum_congr hitenorm)) htail
  · rw [hnorm]
    have hfrac : 2 * θ / (1 - θ) < 1 := by rw [div_lt_one h1θ]; linarith
    calc 2 * θ / (1 - θ) * (mlCoeff m k * R ^ k) < 1 * (mlCoeff m k * R ^ k) :=
          mul_lt_mul_of_pos_right hfrac hbase
      _ = mlCoeff m k * R ^ k := one_mul _

end NewtonBoundary
