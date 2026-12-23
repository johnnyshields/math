/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.TrueProfile

/-!
# `eq:staircase-sinc` from the edge packet

§7 `thm:hierarchy` of `../shields-2026-exterior-sinc-hierarchies.tex` derives
\[
  \frac{D_{n,k}(p_r-\lambda/n^2)}{D_{n,k}(p_r)}
    =\operatorname{sinc}\bigl(\pi\sqrt{\lambda/\mathcal C_r}\bigr)+O_K(n^{-1})
\]
from `lem:edge-packet`, which writes
\[
  D_{n,k}(p)=C_E(p)\,\Pi_E(p)^{-n}\bigl(\mathcal Q_n(p)+\mathcal E_n(p)\bigr)
\]
with `C_E, Π_E` holomorphic and nonvanishing at `p_r`, and from `lem:weighted-divdiff`, which is
the sinc limit for `𝒬_n` — proved here as `TrueProfile.tendsto_morseProfileEdgeRatio`, from a
quadratic critical point, with nothing about the profile assumed.

This module carries the passage between them, which is the step the paper states as "holomorphy of
`log C_E` and `log Π_E` at `p_r` gives
`C_E(p)Π_E(p)^{-n}/(C_E(p_r)Π_E(p_r)^{-n}) = 1 + O_K(n^{-1})`".  The whole of it is one observation
about the `n`-th power:

* A factor **analytic and nonvanishing** at `p_r` deviates from its value there by `O(‖p - p_r‖)`,
  so at the edge scale `p = p_r - λ/n²` it deviates by `O(n^{-2})`; raising that to the `n`-th
  power multiplies the deviation by only `n`, leaving `1 + O(n^{-1})`.  The bound is
  `(1+K/n²)^n ≤ exp(K/n)`, so no logarithm and no branch choice enters — which matters, because
  the paper's own phrasing goes through `log Π_E` and would need a branch.

Everything else is bookkeeping: the prefactor `C_E` converges by continuity alone, and the error
term is quotiented against the critical size, which is the form `eq:edge-packet-error` supplies.

The statement is **pointwise in `λ`**, matching `tendsto_morseProfileEdgeRatio`, which is
pointwise too.  The constants below are uniform over bounded `λ`, so this is not what obstructs a
locally uniform version; the profile limit is.  `Hurwitz.eventually_zero_count` consumes a
uniform hypothesis, so the phase count of `eq:staircase-shifted-edge` still waits on that.

## Main results

* `norm_pow_sub_one_le` — `‖a^n - 1‖ ≤ (1+‖a-1‖)^n - 1`, by induction.
* `tendsto_pow_of_analyticAt` — **the `n`-th power of a nonvanishing analytic factor at the edge
  scale tends to `1`**.
* `tendsto_edgePacketRatio` — **`eq:staircase-sinc`**, from the `lem:edge-packet` decomposition
  and the profile's own limit.

Sorry-free.
-/

open Filter Topology

namespace ExtSinc

/-! ### The `n`-th power at the edge scale -/

/-- `‖a^n - 1‖ ≤ (1+‖a-1‖)^n - 1`, by induction on `n`: `a^{n+1}-1 = a(a^n-1) + (a-1)`. -/
theorem norm_pow_sub_one_le (a : ℂ) (n : ℕ) : ‖a ^ n - 1‖ ≤ (1 + ‖a - 1‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : ‖a‖ ≤ 1 + ‖a - 1‖ := by
      calc ‖a‖ = ‖(a - 1) + 1‖ := by ring_nf
        _ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 1 + ‖a - 1‖ := by simp [add_comm]
    have hstep : a ^ (n + 1) - 1 = a * (a ^ n - 1) + (a - 1) := by ring
    have hnn : (0 : ℝ) ≤ (1 + ‖a - 1‖) ^ n - 1 := by
      have : (1 : ℝ) ≤ (1 + ‖a - 1‖) ^ n :=
        one_le_pow₀ (by linarith [norm_nonneg (a - 1)])
      linarith
    calc ‖a ^ (n + 1) - 1‖ = ‖a * (a ^ n - 1) + (a - 1)‖ := by rw [hstep]
      _ ≤ ‖a‖ * ‖a ^ n - 1‖ + ‖a - 1‖ := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul]
      _ ≤ (1 + ‖a - 1‖) * ((1 + ‖a - 1‖) ^ n - 1) + ‖a - 1‖ := by
          have := mul_le_mul ha ih (norm_nonneg _) (by positivity)
          linarith
      _ = (1 + ‖a - 1‖) ^ (n + 1) - 1 := by ring

/-- **A nonvanishing analytic factor survives the `n`-th power at the edge scale.**  If `g` is
analytic at `0` with `g 0 = 1`, then `g(-λ/n²)^n → 1`.

Analyticity gives `‖g z - 1‖ = O(‖z‖)`, so the deviation at `z = -λ/n²` is `O(n^{-2})`, and
`(1+K/n²)^n ≤ exp(K/n)` bounds what the `n`-th power does to it.  This is the paper's
"holomorphy of `log Π_E` at `p_r` gives `1 + O_K(n^{-1})`" without the logarithm, hence without a
branch choice. -/
theorem tendsto_pow_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg1 : g 0 = 1)
    (lam : ℝ) : Tendsto (fun n : ℕ => (g (-(lam / (n : ℝ) ^ 2) : ℝ)) ^ n) atTop (𝓝 1) := by
  -- the linear bound near the origin
  obtain ⟨C, hC0, hCbd⟩ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z - 1‖ ≤ C * ‖z‖ := by
    have hd : HasDerivAt g (deriv g 0) 0 := hg.differentiableAt.hasDerivAt
    have hO : (fun z => g z - g 0) =O[𝓝 (0 : ℂ)] fun z => z - 0 := hd.isBigO_sub
    obtain ⟨C, hCb⟩ := hO.isBigOWith
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
    filter_upwards [hCb.bound] with z hz
    rw [hg1, sub_zero] at hz
    exact le_trans hz (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- the edge points enter every neighborhood of the origin
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.congr fun n => one_div _
  have ht : Tendsto (fun n : ℕ => lam / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => lam * ((n : ℝ))⁻¹ ^ 2) atTop (𝓝 (lam * 0 ^ 2)) :=
      (hinv.pow 2).const_mul lam
    rw [show lam * (0 : ℝ) ^ 2 = 0 by ring] at h2
    exact h2.congr fun n => by rw [div_eq_mul_inv, inv_pow]
  have htneg : Tendsto (fun n : ℕ => -(lam / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using ht.neg
  have hz : Tendsto (fun n : ℕ => ((-(lam / (n : ℝ) ^ 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp htneg
  -- assemble
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (?_ : Tendsto (fun n : ℕ => Real.exp (C * |lam| / n) - 1) atTop (𝓝 0))
  · filter_upwards [hz.eventually hCbd, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    set a : ℂ := g ((-(lam / (n : ℝ) ^ 2) : ℝ) : ℂ) with ha
    have hnorm : ‖((-(lam / (n : ℝ) ^ 2) : ℝ) : ℂ)‖ = |lam| / (n : ℝ) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div]
      congr 1
      exact abs_of_nonneg (by positivity)
    have hb : ‖a - 1‖ ≤ C * (|lam| / (n : ℝ) ^ 2) := by
      rw [← hnorm]; exact hn
    have hpow := norm_pow_sub_one_le a n
    have hmono : (1 + ‖a - 1‖) ^ n ≤ Real.exp (C * |lam| / n) := by
      have h1 : (1 + ‖a - 1‖) ≤ Real.exp (C * (|lam| / (n : ℝ) ^ 2)) := by
        refine le_trans (by linarith) (Real.add_one_le_exp _)
      have h2 : (1 + ‖a - 1‖) ^ n ≤ (Real.exp (C * (|lam| / (n : ℝ) ^ 2))) ^ n :=
        pow_le_pow_left₀ (by linarith [norm_nonneg (a - 1)]) h1 n
      refine le_trans h2 (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    calc ‖(g ((-(lam / (n : ℝ) ^ 2) : ℝ) : ℂ)) ^ n - 1‖ ≤ (1 + ‖a - 1‖) ^ n - 1 := hpow
      _ ≤ Real.exp (C * |lam| / n) - 1 := by linarith
  · have hq : Tendsto (fun n : ℕ => C * |lam| / (n : ℝ)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => C * |lam| * ((n : ℝ))⁻¹) atTop (𝓝 (C * |lam| * 0)) :=
        hinv.const_mul (C * |lam|)
      rw [mul_zero] at h3
      exact h3.congr fun n => by rw [div_eq_mul_inv]
    have h4 : Tendsto (fun n : ℕ => Real.exp (C * |lam| / (n : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hq
    simpa using h4.sub_const 1

/-! ### `eq:staircase-sinc` -/

/-- **`eq:staircase-sinc`, from the `lem:edge-packet` decomposition.**  With

    D n p = A p · (B p)^{-n} · (𝒬 n p + ℰ n p),

`A, B` analytic and nonvanishing at `p_r`, and the profile's own edge ratio `𝒬` tending to `S` —
which is `lem:weighted-divdiff`, i.e. `TrueProfile.tendsto_morseProfileEdgeRatio` at
`S = sinc(π√(λ/𝒞_r))` — the staircase ratio tends to the same `S`.

The three factors are handled separately and none of them is deep: `A` by continuity, `B^{-n}` by
`tendsto_pow_of_analyticAt`, and the error by dividing through by the critical size, which is
what `eq:edge-packet-error` bounds it against. -/
theorem tendsto_edgePacketRatio {A B : ℂ → ℂ} {Qs Qc Es Ec : ℕ → ℂ} {pr lam : ℝ} {S : ℂ}
    (hA : AnalyticAt ℂ A (pr : ℂ)) (hA0 : A (pr : ℂ) ≠ 0)
    (hB : AnalyticAt ℂ B (pr : ℂ)) (hB0 : B (pr : ℂ) ≠ 0)
    (hQc : ∀ᶠ n in atTop, Qc n ≠ 0)
    (hQ : Tendsto (fun n => Qs n / Qc n) atTop (𝓝 S))
    (hEs : Tendsto (fun n => Es n / Qc n) atTop (𝓝 0))
    (hEc : Tendsto (fun n => Ec n / Qc n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
        (A (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ)
            * (B (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ))⁻¹ ^ n * (Qs n + Es n))
          / (A (pr : ℂ) * (B (pr : ℂ))⁻¹ ^ n * (Qc n + Ec n)))
      atTop (𝓝 S) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.congr fun n => one_div _
  have ht : Tendsto (fun n : ℕ => lam / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => lam * ((n : ℝ))⁻¹ ^ 2) atTop (𝓝 (lam * 0 ^ 2)) :=
      (hinv.pow 2).const_mul lam
    rw [show lam * (0 : ℝ) ^ 2 = 0 by ring] at h2
    exact h2.congr fun n => by rw [div_eq_mul_inv, inv_pow]
  have hshift : ∀ n : ℕ,
      (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ) = (pr : ℂ) + ((-(lam / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro n
    push_cast
    ring
  -- the prefactor, by continuity
  have hpc : Tendsto (fun n : ℕ => (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ)) atTop (𝓝 (pr : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => (pr - lam / (n : ℝ) ^ 2 : ℝ)) atTop (𝓝 pr) := by
      simpa using tendsto_const_nhds.sub ht
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto pr).comp h1
  have hAt : Tendsto (fun n : ℕ => A (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ) / A (pr : ℂ))
      atTop (𝓝 1) := by
    have hcomp : Tendsto (fun n : ℕ => A (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ)) atTop
        (𝓝 (A (pr : ℂ))) := hA.continuousAt.tendsto.comp hpc
    have := hcomp.div_const (A (pr : ℂ))
    rwa [div_self hA0] at this
  -- the `n`-th power, by the analytic bound
  have hBt : Tendsto (fun n : ℕ =>
      ((B (pr : ℂ)) / (B (((pr - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ))) ^ n) atTop (𝓝 1) := by
    have haff : AnalyticAt ℂ (fun z : ℂ => (pr : ℂ) + z) 0 := analyticAt_const.add analyticAt_id
    have hB' : AnalyticAt ℂ B ((fun z : ℂ => (pr : ℂ) + z) 0) := by simpa using hB
    have hden : AnalyticAt ℂ (fun z : ℂ => B ((pr : ℂ) + z)) 0 := by
      simpa [Function.comp_def] using hB'.comp haff
    have hden0 : (fun z : ℂ => B ((pr : ℂ) + z)) 0 ≠ 0 := by simpa using hB0
    have hga : AnalyticAt ℂ (fun z : ℂ => B (pr : ℂ) / B ((pr : ℂ) + z)) 0 :=
      analyticAt_const.div hden hden0
    have hg1 : (fun z : ℂ => B (pr : ℂ) / B ((pr : ℂ) + z)) 0 = 1 := by
      simp [div_self hB0]
    have hpow := tendsto_pow_of_analyticAt hga hg1 lam
    refine hpow.congr fun n => ?_
    rw [← hshift n]
  -- the packet ratio, after dividing through by the critical size
  have hRt : Tendsto (fun n : ℕ => (Qs n + Es n) / (Qc n + Ec n)) atTop (𝓝 S) := by
    have hnum : Tendsto (fun n : ℕ => Qs n / Qc n + Es n / Qc n) atTop (𝓝 (S + 0)) := hQ.add hEs
    have hden : Tendsto (fun n : ℕ => 1 + Ec n / Qc n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hEc
    have hq := hnum.div hden (by norm_num)
    rw [add_zero, add_zero, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hQc] with n hn
    have hd : (1 : ℂ) + Ec n / Qc n = (Qc n + Ec n) / Qc n := by field_simp
    change (Qs n / Qc n + Es n / Qc n) / (1 + Ec n / Qc n) = (Qs n + Es n) / (Qc n + Ec n)
    rw [← add_div, hd, div_div_div_cancel_right₀ hn]
  -- and the product
  have hprod := (hAt.mul hBt).mul hRt
  rw [one_mul, one_mul] at hprod
  refine hprod.congr fun n => ?_
  have hsplit : ∀ a b c d e f : ℂ, a * b * c / (d * e * f) = a / d * (b / e) * (c / f) := by
    intro a b c d e f
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hsplit, ← div_pow, inv_div_inv]

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.norm_pow_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_pow_sub_one_le

/--
info: 'ExtSinc.tendsto_pow_of_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_pow_of_analyticAt

/--
info: 'ExtSinc.tendsto_edgePacketRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_edgePacketRatio

end ExtSinc
