/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.TheoremA
import EdreiClass.SchoenbergSumPole

/-!
# From the Newton ratio to the even-part growth bound

`NewtonRatio d` --- `(n+1) d_0 d_{n+1} \le d_1 d_n` --- forces the coefficients to decay at least
as fast as `d_1^n/n!`, so a symbol satisfying it grows no faster than `\exp(d_1 r)` on the
positive axis.  That is an order-one bound, and `EvenPartGrowth` asks only for order below three,
so the gap between the two is wide rather than tight.

This file closes it.  `evenPartGrowth_of_newtonRatio` produces the bound at `\sigma = 1` from
`NewtonRatio` and nonnegative coefficients alone, and `theoremA_of_newtonRatio` chains it through
`theoremA_of_evenPartGrowth`.  Both directions of the estimate are needed and both are cheap: the
even part is bounded above by twice the whole series because the coefficients are nonnegative, and
below by `2 d_0 = 2` because every term it keeps is nonnegative --- so the logarithm is trapped
between `\log 2` and `\log 2 + d_1 r` and never approaches `-\infty`, which is what an `IsBigO`
statement about a logarithm has to rule out.

The factorial bound is proved here rather than reused: `factorial_mul_le_of_newtonRatio` carries a
strict positivity hypothesis on every coefficient, and a symbol as ordinary as `\exp(0 \cdot z)`,
whose sequence is `(1,0,0,\dots)`, does not satisfy it.  Nonnegativity is what the statement needs
and is what a Pólya-frequency symbol supplies.

What this does **not** do is discharge `NewtonRatio`.  A finite Pólya-frequency symbol satisfies it
unconditionally (`newtonRatio_coeff_of_isFinitePFPoly`) and the property passes to coefficientwise
limits (`newtonRatio_of_tendsto`), so the chain reaching Theorem A is exactly as strong as whatever
supplies finite Pólya-frequency approximants to an infinite symbol.  Nothing here supplies them.

Sorry-free.

## Main results

* `EdreiClass.le_pow_div_factorial_of_newtonRatio` -- `d_n \le d_1^n/n!`
* `EdreiClass.tsum_le_exp_of_newtonRatio` -- the order-one growth bound on the positive axis
* `EdreiClass.evenPartGrowth_of_newtonRatio` -- the `EvenPartGrowth` estimate at `\sigma = 1`
* `EdreiClass.theoremA_of_newtonRatio` -- Theorem A from the Newton ratio

## Tags

Newton inequality, growth, order, Polya frequency
-/

open Filter Asymptotics
open scoped Topology

namespace EdreiClass

variable {d : ℕ → ℝ}

/-! ### The factorial bound, with nonnegativity in place of strict positivity -/

/-- **The Newton ratio forces factorial decay.**  `d_n \le d_1^n/n!` whenever the coefficients are
nonnegative and `d_0 = 1`. -/
theorem le_pow_div_factorial_of_newtonRatio (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 1)
    (h : NewtonRatio d) (n : ℕ) : d n ≤ d 1 ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [hd0]
  | succ n ih =>
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : ((n : ℝ) + 1) * d (n + 1) ≤ d 1 * d n := by
      have := h n
      rwa [hd0, one_mul] at this
    have hd1 : 0 ≤ d 1 := hd 1
    calc d (n + 1) = (((n : ℝ) + 1) * d (n + 1)) / ((n : ℝ) + 1) := by field_simp
      _ ≤ (d 1 * d n) / ((n : ℝ) + 1) := by gcongr
      _ ≤ (d 1 * (d 1 ^ n / (n.factorial : ℝ))) / ((n : ℝ) + 1) := by
          gcongr
      _ = d 1 ^ (n + 1) / ((n.factorial : ℝ) * ((n : ℝ) + 1)) := by
          rw [pow_succ]
          field_simp
      _ = d 1 ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          congr 1
          rw [Nat.factorial_succ]
          push_cast
          ring

/-! ### The order-one growth bound -/

/-- **A symbol with the Newton ratio grows no faster than `\exp(d_1 r)`.** -/
theorem tsum_le_exp_of_newtonRatio (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 1) (h : NewtonRatio d)
    {r : ℝ} (hr : 0 ≤ r) : ∑' n : ℕ, d n * r ^ n ≤ Real.exp (d 1 * r) := by
  refine Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (hd n) (pow_nonneg hr n)) fun N => ?_
  have hd1 : 0 ≤ d 1 := hd 1
  have hterm : ∀ n ∈ Finset.range N,
      d n * r ^ n ≤ (d 1 * r) ^ n / (n.factorial : ℝ) := by
    intro n _
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    calc d n * r ^ n ≤ (d 1 ^ n / (n.factorial : ℝ)) * r ^ n := by
          gcongr
          exact le_pow_div_factorial_of_newtonRatio hd hd0 h n
      _ = (d 1 * r) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring
  calc ∑ n ∈ Finset.range N, d n * r ^ n
      ≤ ∑ n ∈ Finset.range N, (d 1 * r) ^ n / (n.factorial : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ Real.exp (d 1 * r) := Real.sum_le_exp_of_nonneg (by positivity) N

/-! ### The even part, trapped between two exponentials -/

variable {f : ℂ → ℂ}

/-- **The even part is at least `2`.**  Every surviving term is nonnegative and the constant one
is `2 d_0`. -/
theorem two_le_evenPart_re (hdf : IsCoeffOf d f) (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 1)
    {r : ℝ} (hr : 0 ≤ r) : 2 ≤ (f (r : ℂ) + f (-(r : ℂ))).re := by
  have hsum : HasSum (fun n => d n * r ^ n + d n * (-r) ^ n)
      ((f (r : ℂ)).re + (f ((-r : ℝ) : ℂ)).re) :=
    (hdf.hasSum_real r).add (hdf.hasSum_real (-r))
  have hnn : ∀ n : ℕ, 0 ≤ d n * r ^ n + d n * (-r) ^ n := by
    intro n
    rcases Nat.even_or_odd n with he | ho
    · have : (-r) ^ n = r ^ n := he.neg_pow r
      rw [this]
      have : 0 ≤ d n * r ^ n := mul_nonneg (hd n) (pow_nonneg hr n)
      linarith
    · have : (-r) ^ n = -r ^ n := ho.neg_pow r
      rw [this]
      ring_nf
      exact le_refl 0
  have h0 := le_hasSum hsum 0 fun j _ => hnn j
  have hcast : ((-r : ℝ) : ℂ) = -(r : ℂ) := by push_cast; ring
  rw [hcast] at hsum h0
  rw [Complex.add_re]
  simp only [hd0] at h0
  norm_num at h0 ⊢
  linarith [h0]

/-- **The even part is at most twice the value on the positive axis.**  Nonnegative coefficients
put the maximum modulus of the series on the positive axis. -/
theorem norm_evenPart_le_two_mul (hdf : IsCoeffOf d f) (hd : ∀ n, 0 ≤ d n)
    {r : ℝ} (hr : 0 ≤ r) : ‖f (r : ℂ) + f (-(r : ℂ))‖ ≤ 2 * (f (r : ℂ)).re := by
  have hnr : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have h1 : ‖f (r : ℂ)‖ ≤ (f ((‖(r : ℂ)‖ : ℝ) : ℂ)).re := hdf.norm_le_re hd _
  have h2 : ‖f (-(r : ℂ))‖ ≤ (f ((‖(-(r : ℂ))‖ : ℝ) : ℂ)).re := hdf.norm_le_re hd _
  rw [hnr] at h1
  rw [norm_neg, hnr] at h2
  calc ‖f (r : ℂ) + f (-(r : ℂ))‖ ≤ ‖f (r : ℂ)‖ + ‖f (-(r : ℂ))‖ := norm_add_le _ _
    _ ≤ (f (r : ℂ)).re + (f (r : ℂ)).re := add_le_add h1 h2
    _ = 2 * (f (r : ℂ)).re := by ring

/-- The value on the positive axis is the real series, hence bounded by the exponential. -/
theorem re_le_exp_of_newtonRatio (hdf : IsCoeffOf d f) (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 1)
    (h : NewtonRatio d) {r : ℝ} (hr : 0 ≤ r) : (f (r : ℂ)).re ≤ Real.exp (d 1 * r) := by
  rw [← (hdf.hasSum_real r).tsum_eq]
  exact tsum_le_exp_of_newtonRatio hd hd0 h hr

/-! ### The growth bound -/

/-- **`EvenPartGrowth`'s estimate, at `\sigma = 1`, from the Newton ratio.**

The logarithm is trapped: at least `\log 2` because the even part is at least `2`, and at most
`\log 2 + d_1 r` because the whole series is at most `\exp(d_1 r)`.  Both bounds are needed --- an
`IsBigO` statement about a logarithm fails if the argument approaches `0`, and it is the lower
bound that rules that out. -/
theorem isBigO_log_evenPart_of_newtonRatio (hdf : IsCoeffOf d f) (hd : ∀ n, 0 ≤ d n)
    (hd0 : d 0 = 1) (h : NewtonRatio d) :
    (fun r : ℝ => Real.log ‖f (r : ℂ) + f (-(r : ℂ))‖) =O[atTop] fun r : ℝ => r ^ (1 : ℝ) := by
  have hd1 : 0 ≤ d 1 := hd 1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine IsBigO.of_bound (Real.log 2 + d 1) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr : (0 : ℝ) ≤ r := le_trans zero_le_one hr1
  set w : ℂ := f (r : ℂ) + f (-(r : ℂ)) with hw
  have hlow : (2 : ℝ) ≤ ‖w‖ :=
    le_trans (two_le_evenPart_re hdf hd hd0 hr) (Complex.re_le_norm w)
  have hupp : ‖w‖ ≤ 2 * Real.exp (d 1 * r) := by
    refine le_trans (norm_evenPart_le_two_mul hdf hd hr) ?_
    have := re_le_exp_of_newtonRatio hdf hd hd0 h hr
    linarith
  have hpos : (0 : ℝ) < ‖w‖ := lt_of_lt_of_le (by norm_num) hlow
  have hlog_lo : Real.log 2 ≤ Real.log ‖w‖ := Real.log_le_log (by norm_num) hlow
  have hlog_hi : Real.log ‖w‖ ≤ Real.log 2 + d 1 * r := by
    have := Real.log_le_log hpos hupp
    rwa [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at this
  have hnormr : ‖(r : ℝ) ^ (1 : ℝ)‖ = r := by
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [Real.norm_eq_abs, hnormr, abs_of_nonneg (le_trans hlog2 hlog_lo)]
  calc Real.log ‖w‖ ≤ Real.log 2 + d 1 * r := hlog_hi
    _ ≤ Real.log 2 * r + d 1 * r := by nlinarith
    _ = (Real.log 2 + d 1) * r := by ring

/-- **The even-part growth hypothesis follows from the Newton ratio.** -/
theorem evenPartGrowth_of_newtonRatio
    (h : ∀ e : ℕ → ℝ, IsPF e → e 0 = 1 → NewtonRatio e) : EvenPartGrowth := by
  intro e g _ _ hpf he0 hef
  refine ⟨1, zero_le_one, by norm_num, ?_⟩
  exact isBigO_log_evenPart_of_newtonRatio hef hpf.nonneg he0 (h e hpf he0)

/-- **Theorem A from the Newton ratio.**  The chain is
`NewtonRatio → EvenPartGrowth → OddPartLinear → TheoremA`, with no localization of zeros
anywhere in it. -/
theorem theoremA_of_newtonRatio
    (h : ∀ e : ℕ → ℝ, IsPF e → e 0 = 1 → NewtonRatio e) : TheoremA :=
  theoremA_of_evenPartGrowth (evenPartGrowth_of_newtonRatio h)

/-! ### Axiom guards -/

section AxiomCheck

/-- info: 'EdreiClass.le_pow_div_factorial_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_pow_div_factorial_of_newtonRatio

/-- info: 'EdreiClass.tsum_le_exp_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsum_le_exp_of_newtonRatio

/-- info: 'EdreiClass.two_le_evenPart_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_le_evenPart_re

/-- info: 'EdreiClass.norm_evenPart_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_evenPart_le_two_mul

/-- info: 'EdreiClass.isBigO_log_evenPart_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isBigO_log_evenPart_of_newtonRatio

/-- info: 'EdreiClass.evenPartGrowth_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evenPartGrowth_of_newtonRatio

/-- info: 'EdreiClass.theoremA_of_newtonRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremA_of_newtonRatio

end AxiomCheck

end EdreiClass
