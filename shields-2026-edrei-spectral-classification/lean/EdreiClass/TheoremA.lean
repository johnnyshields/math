/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PFSymbol
import Shields.Analysis.Analytic.EntirePowerSeries
import Shields.Analysis.Complex.ValueDistribution.OddPart
import Shields.Analysis.Complex.LinearGrowth

/-!
# Edrei's Theorem A

Aissen--Schoenberg--Whitney's Theorem 1 puts a totally positive symbol in the form
`e^{φ(z)}∏(1 + α z)/∏(1 - β z)` with `φ` **some** entire function.  Edrei's Theorem A closes the
classification by forcing `φ` down to `γz` with `γ ≥ 0`: if `exp(g)` generates a Pólya-frequency
sequence and `g` is entire with `g 0 = 0`, then `g z = γ z`.

The classical proof splits `g` into its odd part `σ` and its even part `ε` and runs in two stages.
The first is deep --- Edrei gets `σ` linear from a theorem of Nevanlinna about an entire function
omitting `0` whose `(-1)`-points have finite exponent of convergence, which is a corollary of the
second main theorem of value distribution, and Mathlib carries only the *first* main theorem
(`Mathlib/Analysis/Complex/ValueDistribution/FirstMainTheorem.lean`).  **The second stage is
elementary, and it is what this module proves.**

`eq_linear_of_odd_eq` is that stage, in full.  Both `exp(g z)` and `exp(-g(-z))` have nonnegative
coefficients --- the second by Aissen--Schoenberg--Whitney's Lemma 1, which is `IsPF.reciprocal` ---
so each dominates its own circle by its value on the positive axis, their product on the axis is
`exp(2σ(r))`, and each factor is at least `1` because the constant term is.  Hence

    Re g(z) ≤ 2σ(‖z‖),

and once `σ` is linear that majorant is linear, which `Shields.eq_deriv_mul_of_re_le` reads as
linearity of `g`.  The sign `γ ≥ 0` falls out of the same majorant read at `z = -1`.

* `IsCoeffOf` --- `d` is the Taylor coefficient sequence of `f`, on the whole plane.
* `IsCoeffOf.one_le_re`, `IsCoeffOf.norm_le_re` --- the two facts nonnegative coefficients give.
* `eq_linear_of_odd_eq` --- the elementary stage, unconditional.
* `recipSeq`, `isCoeffOf_recipSeq` --- the coefficients of `1/D(-z)` really expand `1/f(-z)` on the
  whole plane, so total positivity of `d` alone supplies the second sequence.
* `OddPartLinear` --- the missing analytic input, named, with `TheoremA` and
  `theoremA_of_oddPartLinear` written against it.  It is assumed nowhere else in the development.
* `IsPF.evenSub` --- the even-index subsequence is again a Pólya-frequency sequence, which is where
  the classical proof reads the `(-1)`-points from.
* `isPF_expCoeff` --- non-vacuity: `exp(γz)` really does generate a Pólya-frequency sequence, as the
  coefficientwise limit of the binomial approximants `(1 + γz/M)^M`.
* `not_isPF_of_cubic_head` --- teeth: the coefficients of `exp(z + z³)` fail one `2×2` minor.

Sorry-free.
-/

open Complex Filter Topology
open scoped NNReal

namespace EdreiClass

variable {d e : ℕ → ℝ} {f : ℂ → ℂ}

/-! ### Coefficient sequences of entire functions -/

/-- **`d` is the Taylor coefficient sequence of `f`**, with the expansion valid on the whole
plane. -/
def IsCoeffOf (d : ℕ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, HasSum (fun n => (d n : ℂ) * z ^ n) (f z)

private theorem coeff_ofReal (d : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    ((d n : ℂ) * (r : ℂ) ^ n) = ((d n * r ^ n : ℝ) : ℂ) := by push_cast; ring

/-- On the real axis the expansion is a real series. -/
theorem IsCoeffOf.hasSum_real (h : IsCoeffOf d f) (r : ℝ) :
    HasSum (fun n => d n * r ^ n) (f r).re := by
  have h' := ((Complex.hasSum_iff _ _).1 (h (r : ℂ))).1
  have hfun : (fun n : ℕ => ((d n : ℂ) * (r : ℂ) ^ n).re) = fun n : ℕ => d n * r ^ n := by
    funext n; rw [coeff_ofReal, Complex.ofReal_re]
  rwa [hfun] at h'

/-- On the real axis the expansion is real, so the value is. -/
theorem IsCoeffOf.im_eq_zero (h : IsCoeffOf d f) (r : ℝ) : (f r).im = 0 := by
  have h' := ((Complex.hasSum_iff _ _).1 (h (r : ℂ))).2
  have hfun : (fun n : ℕ => ((d n : ℂ) * (r : ℂ) ^ n).im) = fun _ : ℕ => (0 : ℝ) := by
    funext n; rw [coeff_ofReal, Complex.ofReal_im]
  rw [hfun] at h'
  exact (hasSum_zero.unique h').symm

/-- With nonnegative coefficients and constant term `1`, the value on the nonnegative axis is at
least `1`. -/
theorem IsCoeffOf.one_le_re (h : IsCoeffOf d f) (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 1)
    {r : ℝ} (hr : 0 ≤ r) : 1 ≤ (f r).re := by
  have := le_hasSum (h.hasSum_real r) 0 fun j _ => mul_nonneg (hd j) (pow_nonneg hr j)
  simpa [hd0] using this

/-- **The maximum modulus of a series with nonnegative coefficients sits on the positive axis.** -/
theorem IsCoeffOf.norm_le_re (h : IsCoeffOf d f) (hd : ∀ n, 0 ≤ d n) (z : ℂ) :
    ‖f z‖ ≤ (f (‖z‖ : ℂ)).re := by
  refine (h z).norm_le_of_bounded (h.hasSum_real ‖z‖) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd n)]

/-! ### The elementary stage -/

/-- **Edrei's Theorem A, once the odd part is known to be linear.**

The two coefficient sequences are those of `exp(g z)` and of `1/exp(g(-z)) = exp(-g(-z))`; total
positivity supplies the nonnegativity of both, the second through Aissen--Schoenberg--Whitney's
Lemma 1.  Their values at a point `r ≥ 0` multiply to `exp(g(r) - g(-r))`, which the hypothesis
makes `exp(2γr)`; each is at least `1`, so each is at most `exp(2γr)`, and the first dominates
`‖exp(g z)‖` on `‖z‖ = r`. -/
theorem eq_linear_of_odd_eq {g : ℂ → ℂ} {γ : ℝ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hd : ∀ n, 0 ≤ d n) (hd0 : d 0 = 1)
    (hdf : IsCoeffOf d fun z => Complex.exp (g z))
    (he : ∀ n, 0 ≤ e n) (he0 : e 0 = 1)
    (hef : IsCoeffOf e fun z => Complex.exp (-g (-z)))
    (hodd : ∀ z, g z - g (-z) = 2 * (γ : ℂ) * z) :
    (0 ≤ γ) ∧ ∀ z, g z = (γ : ℂ) * z := by
  -- the value on the nonnegative axis is bounded by the exponential of the odd part
  have key : ∀ r : ℝ, 0 ≤ r → (Complex.exp (g r)).re ≤ Real.exp (2 * γ * r) := by
    intro r hr
    set A := (Complex.exp (g (r : ℂ))).re with hA
    set B := (Complex.exp (-g (-(r : ℂ)))).re with hB
    have hA1 : 1 ≤ A := hdf.one_le_re hd hd0 hr
    have hB1 : 1 ≤ B := hef.one_le_re he he0 hr
    have hAeq : Complex.exp (g (r : ℂ)) = (A : ℂ) := by
      apply Complex.ext <;> simp [hA, hdf.im_eq_zero r]
    have hBeq : Complex.exp (-g (-(r : ℂ))) = (B : ℂ) := by
      apply Complex.ext <;> simp [hB, hef.im_eq_zero r]
    have hsum : g (r : ℂ) + -g (-(r : ℂ)) = ((2 * γ * r : ℝ) : ℂ) := by
      have h := hodd (r : ℂ)
      push_cast
      linear_combination h
    have hprod : (A : ℂ) * (B : ℂ) = ((Real.exp (2 * γ * r) : ℝ) : ℂ) := by
      rw [← hAeq, ← hBeq, ← Complex.exp_add, hsum, ← Complex.ofReal_exp]
    have hprod' : A * B = Real.exp (2 * γ * r) := by exact_mod_cast hprod
    nlinarith [Real.exp_pos (2 * γ * r)]
  -- the real-part majorant, in its sharp form
  have hre0 : ∀ z : ℂ, (g z).re ≤ 2 * γ * ‖z‖ := by
    intro z
    refine Real.exp_le_exp.1 ?_
    calc Real.exp (g z).re = ‖Complex.exp (g z)‖ := (Complex.norm_exp _).symm
      _ ≤ (Complex.exp (g (‖z‖ : ℂ))).re := hdf.norm_le_re hd z
      _ ≤ Real.exp (2 * γ * ‖z‖) := key ‖z‖ (norm_nonneg z)
  have hre : ∀ z : ℂ, (g z).re ≤ |2 * γ| * ‖z‖ + 1 := by
    intro z
    have h1 : 2 * γ * ‖z‖ ≤ |2 * γ| * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self (2 * γ)) (norm_nonneg z)
    linarith [hre0 z]
  -- Borel--Carathéodory, then Liouville
  have hlin := Shields.eq_deriv_mul_of_re_le hg hg0 (abs_nonneg (2 * γ)) one_pos hre
  have hc : deriv g 0 = (γ : ℂ) := by
    have h1 := hodd 1
    rw [hlin 1, hlin (-1)] at h1
    have h2 : deriv g 0 * 2 = (γ : ℂ) * 2 := by linear_combination h1
    exact mul_right_cancel₀ two_ne_zero h2
  refine ⟨?_, fun z => by rw [hlin z, hc]⟩
  -- the sign, from the same majorant at `z = -1`
  have hneg := hre0 (-1)
  rw [hlin (-1), hc] at hneg
  have hre1 : ((γ : ℂ) * (-1)).re = -γ := by simp
  rw [hre1] at hneg
  simp only [norm_neg, norm_one, mul_one] at hneg
  linarith

/-! ### The missing input, named

Everything above is unconditional.  What is not proved is the first stage: that the odd part of `g`
is linear.  It is stated here so that its consumer is written against one proposition rather than a
hypothesis scattered through the development, exactly as `FiniteASW` was before it was discharged.
-/

/-- **The analytic input Edrei's Theorem A still needs**: the odd part of `g` is linear.

Edrei's route reads the `(-1)`-points of `exp(g(z) - g(-z))` off the even-index subsequence of the
symbol --- itself a Pólya-frequency sequence, `IsPF.evenSub` below --- finds they have exponent of
convergence at most `2`, and concludes from Nevanlinna's theorem that the order of that exponential
is at most `2`, hence that its odd exponent is linear.  The second main theorem is
absent from the pinned Mathlib and **is not needed**: for a function that omits a value, the order
bound follows from the first main theorem and a counting estimate.  What the reduction leaves is a
summability statement about those `(-1)`-points, which is a Pólya-frequency fact rather than an
analytic one --- `Shields.oddPart_eq_of_summable` is the analytic half, discharged.

`scripts/check_theorem_a.py` measures that the exponent of convergence of the `(-1)`-points of
`exp(2σ)` for a polynomial `σ` of degree `d` is exactly `d`, so the bound "order at most `2`" does
say `d ≤ 2` and no less. -/
def OddPartLinear : Prop :=
  ∀ (d : ℕ → ℝ) (g : ℂ → ℂ), Differentiable ℂ g → g 0 = 0 → IsPF d → d 0 = 1 →
    IsCoeffOf d (fun z => Complex.exp (g z)) →
    ∃ γ : ℝ, ∀ z, g z - g (-z) = 2 * (γ : ℂ) * z

/-- **The remaining input, in its weakest measured form.**

A growth bound on the *even part* along the positive real axis --- and nothing at all about where
its zeros are.  Since the even part has nonnegative coefficients its maximum modulus on a circle is
its value on the axis, so Jensen turns this bound into the summability
`Shields.oddPart_eq_of_hasSum_of_growth` consumes.

The ceiling `σ < 3` is sharp: `2cosh(z³)` has nonnegative coefficients, `log F(r) ~ r³`, and the
corresponding sum diverges logarithmically.  The case this is applied to sits at `σ = 1`. -/
def EvenPartGrowth : Prop :=
  ∀ (d : ℕ → ℝ) (g : ℂ → ℂ), Differentiable ℂ g → g 0 = 0 → IsPF d → d 0 = 1 →
    IsCoeffOf d (fun z => Complex.exp (g z)) →
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 3 ∧
      (fun r : ℝ => Real.log ‖Complex.exp (g (r : ℂ)) + Complex.exp (g (-(r : ℂ)))‖)
        =O[Filter.atTop] fun r : ℝ => r ^ σ

/-- **The odd-part reduction follows from the growth bound alone**, with no localization of the
zeros anywhere in the chain. -/
theorem oddPartLinear_of_evenPartGrowth (h : EvenPartGrowth) : OddPartLinear := by
  intro d g hg hg0 hpf hd0 hdf
  obtain ⟨σ, hσ, hσ3, hgrowth⟩ := h d g hg hg0 hpf hd0 hdf
  exact Shields.oddPart_eq_of_hasSum_of_growth hσ hσ3 hg hg0 hpf.nonneg hdf hgrowth

/-- **Edrei's Theorem A**, in the form the Schoenberg--Edrei classification consumes: total
positivity of the coefficient sequence is the only hypothesis on it. -/
def TheoremA : Prop :=
  ∀ (d : ℕ → ℝ) (g : ℂ → ℂ), Differentiable ℂ g → g 0 = 0 → IsPF d → d 0 = 1 →
    IsCoeffOf d (fun z => Complex.exp (g z)) →
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ z, g z = (γ : ℂ) * z

/-! ### The reciprocal sequence, as an expansion on the whole plane

Aissen--Schoenberg--Whitney's Lemma 1 makes the coefficients of `1/D(-z)` a Pólya-frequency
sequence, which is a statement about the *formal* reciprocal.  What Theorem A consumes is the
*analytic* statement, that the same series expands `1/f(-z)` at every point.  The formal side gives
it on a small ball --- the geometric bound `e_n ≤ e_1^n` and one Cauchy product --- and
zero-freeness of `f` carries it to the plane, `Shields.hasSum_of_entire_of_hasSum_ball`.
-/

/-- The coefficient sequence of `1/D(-z)`. -/
noncomputable def recipSeq (d : ℕ → ℝ) (n : ℕ) : ℝ := (-1) ^ n * invCoeff d n

theorem recipSeq_zero (hd0 : d 0 = 1) : recipSeq d 0 = 1 := by
  rw [recipSeq, pow_zero, one_mul]
  have hconv := convCoeff_invCoeff (d := d) hd0 0
  rw [Shields.convCoeff] at hconv
  simpa [hd0] using hconv

theorem isPF_recipSeq (h : IsPF d) (hd0 : d 0 = 1) : IsPF (recipSeq d) := h.reciprocal hd0

theorem recipSeq_nonneg (h : IsPF d) (hd0 : d 0 = 1) (n : ℕ) : 0 ≤ recipSeq d n :=
  h.invCoeff_sign hd0 n

/-- **The reciprocal series expands `1/f(-z)` on the whole plane.**

The Cauchy product of the reflected symbol with the reciprocal sequence is `δ₀`
(`convCoeff_neg_invCoeff`), so the two series are reciprocal wherever both converge absolutely ---
which the geometric bound `e_n ≤ e_1^n` guarantees near the origin.  `f` being zero-free makes
`1/f(-z)` entire, and a power series representing an entire function near the origin represents it
everywhere. -/
theorem isCoeffOf_recipSeq (hpf : IsPF d) (hd0 : d 0 = 1)
    (hdf : IsCoeffOf d f) (hfd : Differentiable ℂ f) (hfne : ∀ z, f z ≠ 0) :
    IsCoeffOf (recipSeq d) (fun z => (f (-z))⁻¹) := by
  set e := recipSeq d with he_def
  have he : IsPF e := isPF_recipSeq hpf hd0
  have he0 : e 0 = 1 := recipSeq_zero hd0
  have hen : ∀ n, 0 ≤ e n := fun n => recipSeq_nonneg hpf hd0 n
  have he1 : 0 ≤ e 1 := hen 1
  set r : ℝ≥0 := ⟨1 / (e 1 + 1), by positivity⟩ with hr_def
  have hrc : ((r : ℝ≥0) : ℝ) = 1 / (e 1 + 1) := rfl
  have hr0 : 0 < r := by
    rw [← NNReal.coe_pos, hrc]
    positivity
  have hre1 : (r : ℝ) * e 1 < 1 := by
    rw [hrc, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  -- the reciprocal is entire
  have hF : Differentiable ℂ fun z => (f (-z))⁻¹ :=
    (hfd.comp differentiable_neg).inv fun z => hfne _
  -- the geometric coefficient bound
  have hbd : ∀ n, ‖((e n : ℝ) : ℂ)‖ * (r : ℝ) ^ n ≤ 1 := by
    intro n
    have h1 : ‖((e n : ℝ) : ℂ)‖ = e n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hen n)]
    rw [h1]
    calc e n * (r : ℝ) ^ n ≤ e 1 ^ n * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (he.le_pow he0 n) (by positivity)
      _ = (e 1 * (r : ℝ)) ^ n := by rw [mul_pow]
      _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  -- the expansion near the origin
  have hlocal : ∀ z : ℂ, ‖z‖ < (r : ℝ) →
      HasSum (fun n => ((e n : ℝ) : ℂ) * z ^ n) ((f (-z))⁻¹) := by
    intro z hz
    have hzr : ‖z‖ * e 1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz.le he1) hre1
    have hsumE : Summable fun n => ‖((e n : ℝ) : ℂ) * z ^ n‖ := he.summable_norm he0 hzr
    have hsumD : Summable fun n => ‖((((-1) ^ n * d n : ℝ)) : ℂ) * z ^ n‖ := by
      have hreal : Summable fun n => d n * ‖z‖ ^ n := (hdf.hasSum_real ‖z‖).summable
      refine hreal.congr fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
      simp only [abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hpf.nonneg n)]
    have hD : HasSum (fun n => ((((-1) ^ n * d n : ℝ)) : ℂ) * z ^ n) (f (-z)) := by
      have hs := hdf (-z)
      have hfun : (fun n : ℕ => (d n : ℂ) * (-z) ^ n)
          = fun n : ℕ => ((((-1) ^ n * d n : ℝ)) : ℂ) * z ^ n := by
        funext n
        rw [neg_pow]
        push_cast
        ring
      rwa [hfun] at hs
    have hE : HasSum (fun n => ((e n : ℝ) : ℂ) * z ^ n) (∑' n, ((e n : ℝ) : ℂ) * z ^ n) :=
      (Summable.of_norm hsumE).hasSum
    -- the Cauchy product is `δ₀`
    have hinner : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (((((-1) ^ k * d k : ℝ)) : ℂ) * z ^ k) * (((e (n - k) : ℝ) : ℂ) * z ^ (n - k))
        = if n = 0 then (1 : ℂ) else 0 := by
      intro n
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (((((-1) ^ k * d k : ℝ)) : ℂ) * z ^ k) * (((e (n - k) : ℝ) : ℂ) * z ^ (n - k))
          = (((((-1) ^ k * d k) * e (n - k) : ℝ)) : ℂ) * z ^ n := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hzz : z ^ k * z ^ (n - k) = z ^ n := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_mul_mul_comm, hzz]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum : ∑ k ∈ Finset.range (n + 1), (((((-1) ^ k * d k) * e (n - k) : ℝ)) : ℂ)
          = (((if n = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum]
        congr 1
        have hrefl := Finset.sum_range_reflect
          (fun k => ((-1) ^ k * d k) * e (n - k)) (n + 1)
        rw [← hrefl, ← convCoeff_neg_invCoeff (d := d) hd0 n, Shields.convCoeff]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        congr 2
        omega
      rw [hsum]
      by_cases hn : n = 0
      · subst hn
        norm_num
      · rw [ite_eq_right hn, ite_eq_right hn]
        push_cast
        ring
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsumD hsumE
    rw [tsum_congr hinner, hD.tsum_eq] at hprod
    have hone : (∑' n : ℕ, if n = 0 then (1 : ℂ) else 0) = 1 := by simp
    rw [hone] at hprod
    have hne : f (-z) ≠ 0 := hfne _
    have hval : (∑' n, ((e n : ℝ) : ℂ) * z ^ n) = (f (-z))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
    rwa [hval] at hE
  intro z
  exact Shields.hasSum_of_entire_of_hasSum_ball hF hr0 hbd hlocal z

/-- **Theorem A given the odd-part reduction**, with total positivity of `d` as the only hypothesis
on the coefficients: the reciprocal sequence is supplied rather than assumed. -/
theorem exists_eq_linear_of_oddPartLinear (h : OddPartLinear) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hpf : IsPF d) (hd0 : d 0 = 1)
    (hdf : IsCoeffOf d fun z => Complex.exp (g z)) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ z, g z = (γ : ℂ) * z := by
  obtain ⟨γ, hodd⟩ := h d g hg hg0 hpf hd0 hdf
  have hfd : Differentiable ℂ fun z => Complex.exp (g z) := Complex.differentiable_exp.comp hg
  have hfne : ∀ z, Complex.exp (g z) ≠ 0 := fun z => Complex.exp_ne_zero _
  have hrec := isCoeffOf_recipSeq hpf hd0 hdf hfd hfne
  have hfun : (fun z : ℂ => (Complex.exp (g (-z)))⁻¹) = fun z : ℂ => Complex.exp (-g (-z)) := by
    funext z
    rw [Complex.exp_neg]
  rw [hfun] at hrec
  obtain ⟨hγ, hlin⟩ := eq_linear_of_odd_eq hg hg0 hpf.nonneg hd0 hdf
    (recipSeq_nonneg hpf hd0) (recipSeq_zero hd0) hrec hodd
  exact ⟨γ, hγ, hlin⟩

/-- **Theorem A follows from the odd-part reduction and nothing else.** -/
theorem theoremA_of_oddPartLinear (h : OddPartLinear) : TheoremA :=
  fun _ _ hg hg0 hpf hd0 hdf => exists_eq_linear_of_oddPartLinear h hg hg0 hpf hd0 hdf


/-- **Edrei's Theorem A from the growth bound alone.**  The whole analytic side is discharged; what
remains is a statement about the coefficients of a Pólya-frequency sequence. -/
theorem theoremA_of_evenPartGrowth (h : EvenPartGrowth) : TheoremA :=
  theoremA_of_oddPartLinear (oddPartLinear_of_evenPartGrowth h)

/-! ### The even-index subsequence

The first move of both Edrei's and Karlin's proofs, and elementary: the Toeplitz matrix of the
even-index subsequence is the submatrix of the original on even rows and even columns, so each of
its minors *is* a minor of the original.
-/

/-- **The even-index subsequence of a Pólya-frequency sequence is one.** -/
theorem IsPF.evenSub (h : IsPF d) : IsPF (fun n => d (2 * n)) := by
  intro r n F G hFm hGm
  have hF : StrictMono F := Shields.mem_increasingSelections.mp hFm
  have hG : StrictMono G := Shields.mem_increasingSelections.mp hGm
  have hdouble : ∀ i : Fin n, 2 * (i : ℕ) < 2 * n := fun i => by omega
  set F' : Fin r → Fin (2 * n) := fun i => ⟨2 * (F i : ℕ), hdouble (F i)⟩ with hF'
  set G' : Fin r → Fin (2 * n) := fun i => ⟨2 * (G i : ℕ), hdouble (G i)⟩ with hG'
  have hF'mono : StrictMono F' := fun i j hij => by
    have := hF hij
    simp only [hF', Fin.lt_def] at *
    omega
  have hG'mono : StrictMono G' := fun i j hij => by
    have := hG hij
    simp only [hG', Fin.lt_def] at *
    omega
  have hsub : ((Shields.toeplitzLower (fun n => d (2 * n)) n).submatrix F G)
      = ((Shields.toeplitzLower d (2 * n)).submatrix F' G') := by
    ext i j
    simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply, hF', hG']
    by_cases hle : (G j : ℕ) ≤ (F i : ℕ)
    · rw [ite_eq_left hle, ite_eq_left (by omega : 2 * (G j : ℕ) ≤ 2 * (F i : ℕ))]
      congr 1
      omega
    · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ 2 * (G j : ℕ) ≤ 2 * (F i : ℕ))]
  rw [hsub]
  exact h r (2 * n) F' G' (Shields.mem_increasingSelections.mpr hF'mono)
    (Shields.mem_increasingSelections.mpr hG'mono)

/-! ### Non-vacuity: `exp(γz)` is a Pólya-frequency sequence

Total positivity is a closed condition on the coefficients, and the binomial approximants
`(1 + γz/M)^M` are Pólya-frequency sequences with all their roots at `-M/γ`.
-/

/-- Total positivity survives a coefficientwise limit: a minor is a polynomial in finitely many
entries. -/
theorem isPF_of_tendsto {D : ℕ → ℕ → ℝ} (hD : ∀ k, IsPF (D k))
    (hlim : ∀ m, Tendsto (fun k => D k m) atTop (𝓝 (d m))) : IsPF d := by
  intro r n F G hF hG
  have hentry : ∀ i j : Fin r,
      Tendsto (fun k => ((Shields.toeplitzLower (D k) n).submatrix F G) i j) atTop
        (𝓝 (((Shields.toeplitzLower d n).submatrix F G) i j)) := by
    intro i j
    simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
    by_cases hle : (G j : ℕ) ≤ (F i : ℕ)
    · simpa only [ite_eq_left hle] using hlim ((F i : ℕ) - (G j : ℕ))
    · simp only [ite_eq_right hle]
      exact tendsto_const_nhds
  have hconv : Tendsto (fun k => ((Shields.toeplitzLower (D k) n).submatrix F G).det) atTop
      (𝓝 (((Shields.toeplitzLower d n).submatrix F G).det)) := by
    simp only [Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ => ?_
    exact Tendsto.const_smul (tendsto_finsetProd _ fun i _ => hentry _ _) _
  exact ge_of_tendsto' hconv fun k => hD k r n F G hF hG

/-- One convolution step against a root factor. -/
private theorem convCoeff_rootFactor_succ (y : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    Shields.convCoeff (fun k => if k = 0 then (1 : ℝ) else if k = 1 then y else 0) b (n + 1)
      = b (n + 1) + y * b n := by
  rw [Shields.convCoeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have hz : ∑ m ∈ Finset.range n,
      (if n + 1 - m = 0 then (1 : ℝ) else if n + 1 - m = 1 then y else 0) * b m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [hz, Nat.sub_self, ite_eq_left rfl]
  rw [show n + 1 - n = 1 by omega, ite_eq_right one_ne_zero, ite_eq_left rfl]
  ring

/-- The coefficients of `(1 + y z)^M`. -/
theorem rootProdCoeff_replicate (y : ℝ) (M : ℕ) :
    ∀ n : ℕ, Shields.rootProdCoeff (List.replicate M y) n = (M.choose n : ℝ) * y ^ n := by
  induction M with
  | zero =>
      intro n
      cases n with
      | zero => simp [Shields.rootProdCoeff]
      | succ k => simp [Shields.rootProdCoeff]
  | succ M ih =>
      intro n
      rw [List.replicate_succ]
      cases n with
      | zero =>
          change Shields.convCoeff _ _ 0 = _
          rw [Shields.convCoeff]
          simp [ih 0]
      | succ k =>
          change Shields.convCoeff _ _ (k + 1) = _
          rw [convCoeff_rootFactor_succ, ih (k + 1), ih k, Nat.choose_succ_succ' M k]
          push_cast
          ring

/-- The binomial coefficient against the corresponding power. -/
theorem tendsto_choose_div_pow (n : ℕ) :
    Tendsto (fun M : ℕ => (M.choose n : ℝ) / (M : ℝ) ^ n) atTop (𝓝 (1 / n.factorial)) := by
  induction n with
  | zero => simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero,
      Nat.factorial_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self]
            exact tendsto_const_nhds
  | succ n ih =>
      have hsub : Tendsto (fun M : ℕ => ((M - n : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
        have heq : (fun M : ℕ => 1 - (n : ℝ) / (M : ℝ)) =ᶠ[atTop]
            fun M : ℕ => ((M - n : ℕ) : ℝ) / (M : ℝ) := by
          filter_upwards [eventually_ge_atTop (n + 1)] with M hM
          have hMn : n ≤ M := by omega
          have hM0 : (M : ℝ) ≠ 0 := by
            have hMpos : 0 < M := by omega
            positivity
          rw [Nat.cast_sub hMn]
          field_simp
        refine Tendsto.congr' heq ?_
        simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
      have hstep : (fun M : ℕ =>
            ((M.choose n : ℝ) / (M : ℝ) ^ n) * (((M - n : ℕ) : ℝ) / (M : ℝ)) / ((n : ℝ) + 1))
          =ᶠ[atTop] fun M : ℕ => (M.choose (n + 1) : ℝ) / (M : ℝ) ^ (n + 1) := by
        filter_upwards [eventually_ge_atTop (n + 1)] with M hM
        have hMpos : 0 < M := by omega
        have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
        have hpow : (0 : ℝ) < (M : ℝ) ^ n := by positivity
        have hc : (M.choose (n + 1) : ℝ) * ((n : ℝ) + 1)
            = (M.choose n : ℝ) * ((M - n : ℕ) : ℝ) := by
          have := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq M n)
          push_cast at this
          linear_combination this
        rw [div_mul_div_comm, div_div, pow_succ,
          div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (-((M : ℝ) ^ n * (M : ℝ))) * hc
      refine Tendsto.congr' hstep ?_
      have hval : (1 : ℝ) / (n + 1).factorial = 1 / n.factorial * 1 / ((n : ℝ) + 1) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [hval]
      exact (ih.mul hsub).div_const _

/-- **`exp(γz)` generates a Pólya-frequency sequence** for `γ ≥ 0`.

The Toeplitz matrix of `γⁿ/n!` is the coefficientwise limit of those of the binomial approximants
`(1 + γz/M)^M`, whose roots are all at `-M/γ` and which are therefore Pólya-frequency sequences by
`isPF_rootProdCoeff`.  This inhabits Theorem A's conclusion at every `γ`. -/
theorem isPF_expCoeff {γ : ℝ} (hγ : 0 ≤ γ) : IsPF (fun n => γ ^ n / n.factorial) := by
  refine isPF_of_tendsto (D := fun M => Shields.rootProdCoeff (List.replicate M (γ / M))) ?_ ?_
  · intro M
    refine isPF_rootProdCoeff fun y hy => ?_
    rw [List.eq_of_mem_replicate hy]
    positivity
  · intro m
    have hfun : ∀ M : ℕ, Shields.rootProdCoeff (List.replicate M (γ / M)) m
        = γ ^ m * ((M.choose m : ℝ) / (M : ℝ) ^ m) := by
      intro M
      rw [rootProdCoeff_replicate, div_pow]
      ring
    simp only [hfun]
    have := (tendsto_choose_div_pow m).const_mul (γ ^ m)
    convert this using 2
    rw [mul_one_div]

/-! ### Teeth -/

/-- **A cubic exponent is refuted.**  A symbol whose degree-`1`, `2` and `3` coefficients are those
of `exp(z + z³)` fails log-concavity: `(1/2)² - 1 · (7/6) = -11/12`.  The three values are computed
exactly in `scripts/check_theorem_a.py`, where the same script records that the detection depth
grows without bound as the cubic coefficient falls, so no single minor serves every case. -/
theorem not_isPF_of_cubic_head (h1 : d 1 = 1) (h2 : d 2 = 1 / 2) (h3 : d 3 = 7 / 6) :
    ¬ IsPF d := by
  intro h
  have := h.log_concave 1
  rw [h1, h2, h3] at this
  norm_num at this

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.eq_linear_of_odd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_linear_of_odd_eq

/-- info: 'EdreiClass.oddPartLinear_of_evenPartGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms oddPartLinear_of_evenPartGrowth

/-- info: 'EdreiClass.theoremA_of_evenPartGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremA_of_evenPartGrowth

/-- info: 'EdreiClass.theoremA_of_oddPartLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theoremA_of_oddPartLinear

/-- info: 'EdreiClass.isCoeffOf_recipSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isCoeffOf_recipSeq

/-- info: 'EdreiClass.exists_eq_linear_of_oddPartLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_eq_linear_of_oddPartLinear

/-- info: 'Shields.hasSum_of_entire_of_hasSum_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.hasSum_of_entire_of_hasSum_ball

/-- info: 'Shields.eq_deriv_mul_of_re_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Shields.eq_deriv_mul_of_re_le

/-- info: 'EdreiClass.IsPF.evenSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IsPF.evenSub

/-- info: 'EdreiClass.isPF_expCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isPF_expCoeff

/-- info: 'EdreiClass.not_isPF_of_cubic_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_isPF_of_cubic_head

end EdreiClass
