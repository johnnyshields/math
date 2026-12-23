/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib

/-!
# The tail is geometric *relative to the leading term*

`ClusterResidue.norm_cluster_tail_geom_of_order` bounds the tail of §6
`thm:exterior-cluster` (iii) of `../shields-2026-exterior-sinc-hierarchies.tex` by

  `(k!)² · residueSlotBound^k · ((1 + C(s₀/R)^{n+k})^k - 1)`,

and `PencilCoefficients.det_staircase_cluster_pencil` puts the leading term beside it as an
identity on `D_{n,k}(p)`.  Neither is yet the asymptotic `𝒜_k𝔯_k^{-n}(1 + O(q^n))`, because the
two carry *different scales*: the tail's bound is built from the smallest selected modulus `s₀`,
the leading term from the product of all of them.  The comparison that reconciles them is this
module.

Two steps, both elementary and both quantitative:

* `one_add_pow_sub_one_le` — `(1+x)^k - 1 ≤ (2^k-1)x` for `0 ≤ x ≤ 1`, so the tail's bracket is
  linear in the geometric factor rather than merely bounded by it.
* `relative_tail_bound` — the scales then reconcile, with ratio
  `q = (s/s₀)^k·(s₀/R)`.  That is below `1` exactly when `s^k < s₀^{k-1}R`, which is the modulus
  gap once the cluster is tight (`s ≈ s₀`), and it is the honest hypothesis: a cluster whose
  spread exceeds the gap has no geometric relative error, and the paper's `q < 1` is asserting
  the gap dominates the spread.

Nothing here mentions a determinant.  The point is that the remaining work in
`thm:exterior-cluster`'s asymptotic is *supplying* `s₀`, `s`, `R` from §4's geometry, not
performing this comparison.

## Main results

* `one_add_pow_sub_one_le` — the bracket is linear in the geometric factor.
* `relative_tail_bound` — **the tail is `O(q^n)` relative to the leading scale**.
* `relative_tail_ratio_tight` — and `q < 1` for a tight cluster inside the contour.

Sorry-free.
-/

namespace ExtSinc

/-- `(1+x)^k - 1 ≤ (2^k - 1)x` for `0 ≤ x ≤ 1`: every binomial term past the first carries at
least one factor of `x`, and `x^j ≤ x`. -/
theorem one_add_pow_sub_one_le (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ k - 1 ≤ (2 ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hprev : (1 + x) ^ k ≤ 1 + (2 ^ k - 1) * x := by linarith [ih]
    have hx1' : (0 : ℝ) ≤ 1 + x := by linarith
    calc (1 + x) ^ (k + 1) - 1 = (1 + x) * (1 + x) ^ k - 1 := by ring
      _ ≤ (1 + x) * (1 + (2 ^ k - 1) * x) - 1 :=
          by nlinarith [mul_le_mul_of_nonneg_left hprev hx1']
      _ = (2 ^ k - 1) * x + x + (2 ^ k - 1) * x * x := by ring
      _ ≤ (2 ^ k - 1) * x + x + (2 ^ k - 1) * x := by
          nlinarith [mul_nonneg (mul_nonneg hpow hx0) (by linarith : (0 : ℝ) ≤ 1 - x)]
      _ = (2 ^ (k + 1) - 1) * x := by ring

/-- **The tail is geometric relative to the leading scale.**  The tail's bound carries `s₀^{-n-k}`
per slot and the leading term carries `∏_i‖a_i‖^{-n} ≥ s^{-kn}`; the two reconcile at ratio
`q = (s/s₀)^k(s₀/R)`, with a constant free of `n`.

The hypotheses are exactly the shapes `ClusterResidue` produces: `hT` is
`norm_cluster_tail_geom_of_order`'s bound with the slot constant absorbed into `A`, `hL` is the
lower bound on the leading scale from `‖a_i‖ ≤ s`, and `hx` is the geometric factor staying below
`1`. -/
theorem relative_tail_bound {k n : ℕ} {s s₀ R A Cg : ℝ} {T L : ℕ → ℝ}
    (hs₀ : 0 < s₀) (hs : 0 < s) (hR : 0 < R) (hA : 0 ≤ A) (hCg : 0 ≤ Cg)
    (hT : T n ≤ A * ((s₀ ^ (n + k)) ^ k)⁻¹ * ((1 + Cg * (s₀ / R) ^ (n + k)) ^ k - 1))
    (hx : Cg * (s₀ / R) ^ (n + k) ≤ 1)
    (hL : ((s ^ (k * n)) : ℝ)⁻¹ ≤ L n) :
    T n ≤ (A * ((s₀ ^ k) ^ k)⁻¹ * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k))
        * ((s / s₀) ^ k * (s₀ / R)) ^ n * L n := by
  have hs₀' : s₀ ≠ 0 := ne_of_gt hs₀
  have hs' : s ≠ 0 := ne_of_gt hs
  have hR' : R ≠ 0 := ne_of_gt hR
  have hgeo : (0 : ℝ) ≤ Cg * (s₀ / R) ^ (n + k) := by positivity
  have hscale : (0 : ℝ) ≤ A * ((s₀ ^ (n + k)) ^ k)⁻¹ := by positivity
  -- The bracket is linear in the geometric factor.
  have hbr : (1 + Cg * (s₀ / R) ^ (n + k)) ^ k - 1
      ≤ (2 ^ k - 1) * (Cg * (s₀ / R) ^ (n + k)) := one_add_pow_sub_one_le k hgeo hx
  have hstep : T n ≤ A * ((s₀ ^ (n + k)) ^ k)⁻¹ * ((2 ^ k - 1) * (Cg * (s₀ / R) ^ (n + k))) :=
    hT.trans (mul_le_mul_of_nonneg_left hbr hscale)
  -- The two scales reconcile exactly.
  have hK : (0 : ℝ) ≤ A * ((s₀ ^ k) ^ k)⁻¹ * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k) := by
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ k - 1 := by linarith
    positivity
  have hid : A * ((s₀ ^ (n + k)) ^ k)⁻¹ * ((2 ^ k - 1) * (Cg * (s₀ / R) ^ (n + k)))
      = (A * ((s₀ ^ k) ^ k)⁻¹ * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k))
        * ((s / s₀) ^ k * (s₀ / R)) ^ n * ((s ^ (k * n)) : ℝ)⁻¹ := by
    have e1 : ((s₀ ^ (n + k)) ^ k) = s₀ ^ (k * n) * s₀ ^ (k * k) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    have e2 : ((s / s₀) ^ k * (s₀ / R)) ^ n
        = s ^ (k * n) / s₀ ^ (k * n) * (s₀ / R) ^ n := by
      rw [mul_pow, ← pow_mul, div_pow]
    have e3 : (s₀ / R) ^ (n + k) = (s₀ / R) ^ n * (s₀ / R) ^ k := pow_add _ _ _
    have e4 : ((s₀ ^ k) ^ k) = s₀ ^ (k * k) := (pow_mul s₀ k k).symm
    rw [e1, e2, e3, e4]
    field_simp
  have hq : (0 : ℝ) ≤ ((s / s₀) ^ k * (s₀ / R)) ^ n := by positivity
  calc T n ≤ A * ((s₀ ^ (n + k)) ^ k)⁻¹ * ((2 ^ k - 1) * (Cg * (s₀ / R) ^ (n + k))) := hstep
    _ = (A * ((s₀ ^ k) ^ k)⁻¹ * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k))
        * ((s / s₀) ^ k * (s₀ / R)) ^ n * ((s ^ (k * n)) : ℝ)⁻¹ := hid
    _ ≤ (A * ((s₀ ^ k) ^ k)⁻¹ * ((2 ^ k - 1) * Cg * (s₀ / R) ^ k))
        * ((s / s₀) ^ k * (s₀ / R)) ^ n * L n :=
        mul_le_mul_of_nonneg_left hL (mul_nonneg hK hq)

/-- The usable form: with a tight cluster (`s = s₀`) the ratio is `s₀/R`, below `1` exactly when
the cluster sits strictly inside the outer contour. -/
theorem relative_tail_ratio_tight {k : ℕ} {s₀ R : ℝ} (hs₀ : 0 < s₀) (hs₀R : s₀ < R) :
    ((s₀ / s₀) ^ k * (s₀ / R)) < 1 := by
  rw [div_self (ne_of_gt hs₀), one_pow, one_mul, div_lt_one (lt_trans hs₀ hs₀R)]
  exact hs₀R

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.one_add_pow_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms one_add_pow_sub_one_le

/--
info: 'ExtSinc.relative_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms relative_tail_bound

end ExtSinc
