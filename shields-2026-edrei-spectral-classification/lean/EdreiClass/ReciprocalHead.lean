/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.PadeTable
import EdreiClass.SchoenbergSumBound

/-!
# The Laguerre head in the reciprocal coordinate

For a normalized symbol `f(z) = \sum a_n z^n`, `a_0 = 1`, the reciprocal series

`g(z) = 1/f(-z) = \sum h_n z^n`,  `h_n = A_1^{(n)}`

(Edrei's Observation I, `toeplitzA_invCoeff`) carries the Laguerre head in the form
`2 h_2 \ge h_1^2`.  This file builds that coordinate: the head dictionary, the sense in which
`g` is zero-free, the holomorphic logarithm `g = e^{G}` it supports near the origin, and the
resulting reading of the head as a second derivative.

The head dictionary is an identity, not a transform: `h_1 = a_1` and `h_2 = a_1^2 - a_0 a_2`, so

`2 h_2 - h_1^2 = a_1^2 - 2 a_0 a_2`

is the same polynomial in the same coefficients.  What the reciprocal coordinate adds is the
logarithm: on a disc around the origin `g` is nonvanishing, so `g = e^{G}` with `G(0) = 0`, and

`G'(0) = h_1`,  `G''(0) = 2 h_2 - h_1^2`,

which reads the head inequality as the sign of the second derivative of the logarithm of a
zero-free function (`iteratedDeriv_two_log_eq`, `laguerre_iff_iteratedDeriv_log`).

## The pole bookkeeping

Zero-freeness of `g` is not entirety of `g`, and the two are separated by the zeros of `f`:
`g` is holomorphic exactly off the reflected zero set of `f`, and it blows up at each point of
that set (`tendsto_norm_recipFun_atTop`).  So `g` is entire only when `f` is zero-free, and in
general the logarithm lives on a disc rather than on the plane.

## The boundary

`cyclicSymbol` is `(1+z)(1+z^2)`: a polynomial, hence entire, with nonnegative coefficients,
whose reciprocal coefficients `1,1,0,0,1,1,0,0,\dots` are all nonnegative -- so `g` is
holomorphic, zero-free and nonnegative-coefficient on its disc -- and whose head is
`2 h_2 - h_1^2 = -1`.  Zero-freeness of `g` together with the whole of Observation I therefore
does not give the head inequality; minors outside that row have to be spent.

## Main results

* `EdreiClass.recipSeq_one`, `EdreiClass.recipSeq_two` -- the head dictionary
* `EdreiClass.two_recipSeq_two_sub_sq` -- `2 h_2 - h_1^2 = a_1^2 - 2 a_0 a_2`
* `EdreiClass.laguerre_recipSeq` -- the head changes sign under `f \mapsto 1/f(-z)`
* `EdreiClass.tendsto_norm_recipFun_atTop` -- the reciprocal blows up at a reflected zero
* `EdreiClass.exists_log_of_hasFPowerSeriesAt` -- the holomorphic logarithm and its two head
  derivatives
* `EdreiClass.exists_log_recipSeq`, `EdreiClass.exists_log_recipFun` -- the same on `1/f(-z)`
* `EdreiClass.laguerre_iff_iteratedDeriv_log` -- the head inequality as `G''(0) \ge 0`
* `EdreiClass.laguerre_of_tendsto` -- the head under coefficientwise limits
* `EdreiClass.recipSeq_cyclicSymbol`, `EdreiClass.exists_entire_recipNonneg_violating_laguerre` --
  the boundary witness, and `EdreiClass.not_isPF_cyclicSymbol` for the minor that rejects it

## Tags

Laguerre inequality, Polya frequency, reciprocal series, holomorphic logarithm
-/

open Complex Filter Metric Nat Topology

namespace EdreiClass

variable {d : ℕ → ℝ}

/-! ### The head dictionary -/

/-- The reciprocal's quadratic coefficient: `h_2 = a_1^2 - a_2`.  The convolution identity at
degree two reads `d_2 i_0 + d_1 i_1 + d_0 i_2 = 0`, and the first two inverse coefficients are
`1` and `-d_1`. -/
theorem recipSeq_two (hd0 : d 0 = 1) : recipSeq d 2 = d 1 ^ 2 - d 2 := by
  have h := convCoeff_invCoeff (d := d) hd0 2
  rw [Shields.convCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  rw [invCoeff_zero hd0, invCoeff_one hd0] at h
  norm_num [hd0] at h
  rw [recipSeq]
  norm_num
  linarith

/-- **The head in the reciprocal coordinate is the head in the coefficient coordinate.**
`2 h_2 - h_1^2 = a_1^2 - 2 a_0 a_2`: the two coordinates are the same polynomial in the same
coefficients, not a transform of one another. -/
theorem two_recipSeq_two_sub_sq (hd0 : d 0 = 1) :
    2 * recipSeq d 2 - recipSeq d 1 ^ 2 = d 1 ^ 2 - 2 * d 0 * d 2 := by
  rw [recipSeq_one hd0, recipSeq_two hd0, hd0]
  ring

/-- **The head changes sign under the reciprocal.**  The Laguerre head of `1/f(-z)` is minus the
Laguerre head of `f`, so the head inequality for a symbol is the reversed head inequality for its
reciprocal.  On the Edrei form this is the exchange of `\alpha` and `\beta`. -/
theorem laguerre_recipSeq (hd0 : d 0 = 1) :
    recipSeq d 1 ^ 2 - 2 * recipSeq d 0 * recipSeq d 2 = -(d 1 ^ 2 - 2 * d 0 * d 2) := by
  rw [recipSeq_one hd0, recipSeq_two hd0, recipSeq_zero hd0, hd0]
  ring

/-! ### Zero-freeness, and the pole it hides -/

/-- The reciprocal function `g(z) = 1/f(-z)`. -/
noncomputable def recipFun (f : ℂ → ℂ) (z : ℂ) : ℂ := (f (-z))⁻¹

/-- **The reciprocal is zero-free wherever the symbol is finite.**  A value of `g` is an inverse,
so it vanishes only where `f(-z)` would have to be infinite.  For an entire `f` that is nowhere,
which is the whole of what entirety supplies here. -/
theorem recipFun_ne_zero {f : ℂ → ℂ} {z : ℂ} (h : f (-z) ≠ 0) : recipFun f z ≠ 0 :=
  inv_ne_zero h

/-- The reciprocal inverts the reflected symbol. -/
theorem recipFun_mul {f : ℂ → ℂ} {z : ℂ} (h : f (-z) ≠ 0) : recipFun f z * f (-z) = 1 :=
  inv_mul_cancel₀ h

/-- The reciprocal is holomorphic off the reflected zero set of `f`. -/
theorem differentiableAt_recipFun {f : ℂ → ℂ} {z : ℂ} (hf : Differentiable ℂ f)
    (h : f (-z) ≠ 0) : DifferentiableAt ℂ (recipFun f) z :=
  ((hf (-z)).comp z differentiable_neg.differentiableAt).inv h

/-- **The reciprocal blows up at a reflected zero.**  This is the bookkeeping the informal
sentence "a zero of `g` needs `f(-z) = \infty`" hides: zero-freeness of `g` costs nothing, and it
is paid for by a pole.  Consequently `g` is entire only when `f` is zero-free; when `f` has a
zero, `g` is holomorphic on a disc and no further. -/
theorem tendsto_norm_recipFun_atTop {f : ℂ → ℂ} {w : ℂ} (hc : ContinuousAt f (-w))
    (hw : f (-w) = 0) :
    Tendsto (fun z => ‖recipFun f z‖) (𝓝[{z | f (-z) ≠ 0}] w) atTop := by
  have hcomp : ContinuousAt (fun z => f (-z)) w := hc.comp (continuousAt_neg (x := w))
  have h0 : Tendsto (fun z => f (-z)) (𝓝[{z | f (-z) ≠ 0}] w) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(hw ▸ hcomp.tendsto).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall
      fun z hz => hz⟩
  exact tendsto_norm_inv_nhdsNE_zero_atTop.comp h0

/-- The filter in `tendsto_norm_recipFun_atTop` is not trivial: the zeros of a nonzero analytic
function are isolated, so points where `g` is defined accumulate at the reflected zero. -/
theorem neBot_nhdsWithin_ne_zero {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ (fun z => f (-z)) w)
    (hne : ¬ ∀ᶠ z in 𝓝 w, f (-z) = 0) : (𝓝[{z | f (-z) ≠ 0}] w).NeBot := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd h hne
  · refine Filter.neBot_of_le (f := 𝓝[≠] w) ?_
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr h)

/-! ### The holomorphic logarithm, and the head as a second derivative -/

/-- The `n`-th derivative at the origin of a scalar power series is `n!` times its `n`-th
coefficient. -/
theorem iteratedDeriv_zero_ofScalars {g : ℂ → ℂ} {c : ℕ → ℂ}
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0) (n : ℕ) :
    iteratedDeriv n g 0 = n ! * c n := by
  obtain ⟨r, hr⟩ := hg
  have h := hr.factorial_smul (1 : ℂ) n
  rw [FormalMultilinearSeries.ofScalars_apply_eq] at h
  simp only [one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h]

/-- **The holomorphic logarithm of a normalized power series, and its two head derivatives.**

A scalar power series with constant term `1` is nonvanishing near the origin, so it has a
holomorphic logarithm `G` there with `G(0) = 0`.  Its first two derivatives at the origin are the
head of the series:

`G'(0) = c_1`,  `G''(0) = 2 c_2 - c_1^2`.

Applied to `g = 1/f(-z)` this says the target `2 h_2 \ge h_1^2` is exactly `G''(0) \ge 0`. -/
theorem exists_log_of_hasFPowerSeriesAt {g : ℂ → ℂ} {c : ℕ → ℂ}
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0) (hc0 : c 0 = 1) :
    ∃ (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ G 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, Complex.exp (G z) = g z) ∧
      (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ G z) ∧
      deriv G 0 = c 1 ∧ iteratedDeriv 2 G 0 = 2 * c 2 - c 1 ^ 2 := by
  have hA : AnalyticAt ℂ g 0 := hg.analyticAt
  have hg0 : g 0 = 1 := by
    have := iteratedDeriv_zero_ofScalars hg 0
    rw [iteratedDeriv_zero, Nat.factorial_zero, hc0] at this
    simpa using this
  have hg1 : deriv g 0 = c 1 := by
    have := iteratedDeriv_zero_ofScalars hg 1
    rw [iteratedDeriv_one, Nat.factorial_one] at this
    simpa using this
  have hg2 : deriv (deriv g) 0 = 2 * c 2 := by
    have := iteratedDeriv_zero_ofScalars hg 2
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [this]
    norm_num [Nat.factorial]
  -- a ball on which `g` is analytic and lands in the slit plane
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ g z ∧ g z ∈ slitPlane := by
    refine (hA.eventually_analyticAt).and ?_
    exact hA.continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds (by rw [hg0]; exact one_mem_slitPlane))
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.mp hmem
  refine ⟨r, fun z => Complex.log (g z), hr0,
    by change Complex.log (g 0) = 0; rw [hg0, Complex.log_one], ?_, ?_, ?_, ?_⟩
  · exact fun z hz => Complex.exp_log (slitPlane_ne_zero (hr z hz).2)
  · exact fun z hz => ((hr z hz).1.differentiableAt).clog (hr z hz).2
  -- the derivative of the logarithm, on the ball
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := by simpa using hr0
    have := (((hr 0 h0).1.differentiableAt).hasDerivAt.clog (hr 0 h0).2).deriv
    rw [this, hg1, hg0, div_one]
  · have hball : ∀ z ∈ ball (0 : ℂ) r, deriv (fun w => Complex.log (g w)) z = deriv g z / g z :=
      fun z hz => (((hr z hz).1.differentiableAt).hasDerivAt.clog (hr z hz).2).deriv
    have heq : deriv (fun w => Complex.log (g w)) =ᶠ[𝓝 (0 : ℂ)] fun z => deriv g z / g z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr0] with z hz using hball z hz
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := by simpa using hr0
    have hd : HasDerivAt (fun z => deriv g z / g z)
        ((deriv (deriv g) 0 * g 0 - deriv g 0 * deriv g 0) / g 0 ^ 2) 0 :=
      ((hA.deriv).differentiableAt.hasDerivAt).div
        ((hr 0 h0).1.differentiableAt.hasDerivAt) (by rw [hg0]; exact one_ne_zero)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq,
      hd.deriv, hg0, hg1, hg2]
    ring

/-- The real head, as a complex cast. -/
theorem head_cast (hd0 : d 0 = 1) :
    2 * (recipSeq d 2 : ℂ) - (recipSeq d 1 : ℂ) ^ 2 = ((d 1 ^ 2 - 2 * d 0 * d 2 : ℝ) : ℂ) := by
  have h : (2 * (recipSeq d 2 : ℂ) - (recipSeq d 1 : ℂ) ^ 2)
      = ((2 * recipSeq d 2 - recipSeq d 1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, two_recipSeq_two_sub_sq hd0]

/-- **The head as a second derivative, on the reciprocal series.**  Wherever the reciprocal
coefficients expand a function near the origin, that function has a holomorphic logarithm `G`
there with `G(0) = 0`, `G'(0) = a_1`, and `G''(0)` the Laguerre head `a_1^2 - 2 a_0 a_2`. -/
theorem exists_log_recipSeq {g : ℂ → ℂ} (hd0 : d 0 = 1)
    (hg : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℂ fun n => (recipSeq d n : ℂ)) 0) :
    ∃ (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ G 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, Complex.exp (G z) = g z) ∧
      (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ G z) ∧
      deriv G 0 = (d 1 : ℂ) ∧
      iteratedDeriv 2 G 0 = ((d 1 ^ 2 - 2 * d 0 * d 2 : ℝ) : ℂ) := by
  obtain ⟨r, G, hr, hG0, hexp, hdiff, h1, h2⟩ :=
    exists_log_of_hasFPowerSeriesAt hg (by rw [recipSeq_zero hd0]; norm_num)
  exact ⟨r, G, hr, hG0, hexp, hdiff, by rw [h1, recipSeq_one hd0], by rw [h2, head_cast hd0]⟩

/-- **The logarithm of the reciprocal of a zero-free entire symbol.**  For a Pólya-frequency
symbol that is entire and zero-free, `1/f(-z)` is entire and zero-free, and the second derivative
at the origin of its logarithm is the Laguerre head `a_1^2 - 2 a_0 a_2`. -/
theorem exists_log_recipFun (hpf : IsPF d) (hd0 : d 0 = 1) {f : ℂ → ℂ}
    (hdf : IsCoeffOf d f) (hfd : Differentiable ℂ f) (hfne : ∀ z, f z ≠ 0) :
    ∃ (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ G 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, Complex.exp (G z) = recipFun f z) ∧
      (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ G z) ∧
      deriv G 0 = (d 1 : ℂ) ∧
      iteratedDeriv 2 G 0 = ((d 1 ^ 2 - 2 * d 0 * d 2 : ℝ) : ℂ) :=
  exists_log_recipSeq hd0 (isCoeffOf_recipSeq hpf hd0 hdf hfd hfne).hasFPowerSeriesAt

/-- **The head inequality, read on the logarithm.**  With `G` a holomorphic logarithm of the
reciprocal series near the origin, `a_1^2 \ge 2 a_0 a_2` holds if and only if `G''(0)` is a
nonnegative real.  This is the target `2 h_2 \ge h_1^2` in its second-derivative form. -/
theorem laguerre_iff_iteratedDeriv_log {G : ℂ → ℂ}
    (hG2 : iteratedDeriv 2 G 0 = ((d 1 ^ 2 - 2 * d 0 * d 2 : ℝ) : ℂ)) :
    2 * d 0 * d 2 ≤ d 1 ^ 2 ↔ 0 ≤ (iteratedDeriv 2 G 0).re := by
  rw [hG2, Complex.ofReal_re]
  constructor <;> intro h <;> linarith

/-! ### The head under coefficientwise limits

The head is a polynomial in three coefficients, so it survives any limit along which those three
converge.  This is the weakest hypothesis under which the finite case reaches an infinite symbol:
locally uniform convergence is not needed, and neither is convergence of the whole coefficient
sequence. -/

/-- **The head inequality passes to a coefficientwise limit, and only three coefficients are
involved.**  Composed with the finite case, this says exactly what an approximation argument has
to deliver: the head of the symbol as a limit of heads of finite Pólya-frequency symbols. -/
theorem laguerre_of_tendsto {a : ℕ → ℕ → ℝ}
    (ha : ∀ k, 2 * a k 0 * a k 2 ≤ a k 1 ^ 2)
    (h0 : Tendsto (fun k => a k 0) atTop (nhds (d 0)))
    (h1 : Tendsto (fun k => a k 1) atTop (nhds (d 1)))
    (h2 : Tendsto (fun k => a k 2) atTop (nhds (d 2))) :
    2 * d 0 * d 2 ≤ d 1 ^ 2 :=
  le_of_tendsto_of_tendsto' (((tendsto_const_nhds.mul h0).mul h2)) (h1.pow 2) ha

/-! ### The boundary: zero-freeness and Observation I are not enough

`(1+z)(1+z^2)` is a polynomial, hence entire, with nonnegative coefficients, and **every** one of
its reciprocal coefficients is nonnegative -- so `1/f(-z)` is holomorphic, zero-free and
nonnegative-coefficient on its disc, which is the whole of what zero-freeness and Observation I
supply -- while its head is `-1`.  The minors outside the row `A_1^{(n)}` therefore carry the
content of the head inequality; here the first of them to reject the symbol is of size three. -/

/-- The symbol `(1+z)(1+z^2) = 1 + z + z^2 + z^3`. -/
def cyclicSymbol (n : ℕ) : ℝ := if n ≤ 3 then 1 else 0

/-- The convolution inverse of `cyclicSymbol`: period four, `1, -1, 0, 0`. -/
def cyclicInv (n : ℕ) : ℝ := if n % 4 = 0 then 1 else if n % 4 = 1 then -1 else 0

/-- The reciprocal coefficients of `cyclicSymbol`: period four, `1, 1, 0, 0`. -/
def cyclicRecip (n : ℕ) : ℝ := if n % 4 ≤ 1 then 1 else 0

theorem cyclicSymbol_zero : cyclicSymbol 0 = 1 := by norm_num [cyclicSymbol]

theorem cyclicSymbol_nonneg (n : ℕ) : 0 ≤ cyclicSymbol n := by
  unfold cyclicSymbol; split <;> norm_num

theorem cyclicRecip_nonneg (n : ℕ) : 0 ≤ cyclicRecip n := by
  unfold cyclicRecip; split <;> norm_num

/-- The symbol is a polynomial, so the function it expands is entire. -/
theorem cyclicSymbol_eq_zero {n : ℕ} (h : 3 < n) : cyclicSymbol n = 0 := by
  unfold cyclicSymbol; rw [ite_eq_right (by omega)]

/-- Four consecutive values of the convolution inverse sum to zero. -/
theorem cyclicInv_add_four (k : ℕ) :
    cyclicInv k + cyclicInv (k + 1) + cyclicInv (k + 2) + cyclicInv (k + 3) = 0 := by
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    simp [cyclicInv, Nat.add_mod, h]

/-- `cyclicInv` is the convolution inverse of `cyclicSymbol`. -/
theorem convCoeff_cyclic (n : ℕ) :
    Shields.convCoeff cyclicSymbol cyclicInv n = if n = 0 then 1 else 0 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;>
      norm_num [Shields.convCoeff, Finset.sum_range_succ, cyclicSymbol, cyclicInv]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [ite_eq_right (by omega), Shields.convCoeff, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ k + 4 + 1)]
    have hlow : ∑ m ∈ Finset.Ico 0 (k + 1), cyclicSymbol (k + 4 - m) * cyclicInv m = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [cyclicSymbol_eq_zero (by have := (Finset.mem_Ico.mp hm).2; omega), zero_mul]
    rw [hlow, zero_add, Finset.sum_Ico_eq_sum_range, show k + 4 + 1 - (k + 1) = 4 from by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    rw [show k + 4 - (k + 1 + 0) = 3 from by omega, show k + 4 - (k + 1 + 1) = 2 from by omega,
      show k + 4 - (k + 1 + 2) = 1 from by omega, show k + 4 - (k + 1 + 3) = 0 from by omega,
      show k + 1 + 0 = k + 1 from by omega, show k + 1 + 1 = k + 2 from by omega,
      show k + 1 + 2 = k + 3 from by omega, show k + 1 + 3 = k + 4 from by omega]
    have h4 := cyclicInv_add_four (k + 1)
    rw [show k + 1 + 1 = k + 2 from by omega, show k + 1 + 2 = k + 3 from by omega,
      show k + 1 + 3 = k + 4 from by omega] at h4
    norm_num [cyclicSymbol]
    linarith

theorem invCoeff_cyclicSymbol (n : ℕ) : invCoeff cyclicSymbol n = cyclicInv n :=
  (eq_invCoeff_of_convCoeff cyclicSymbol_zero convCoeff_cyclic n).symm

/-- **Every reciprocal coefficient of `(1+z)(1+z^2)` is nonnegative**: they are `1,1,0,0`
repeating.  So Observation I holds in full for this symbol. -/
theorem recipSeq_cyclicSymbol (n : ℕ) : recipSeq cyclicSymbol n = cyclicRecip n := by
  rw [recipSeq, invCoeff_cyclicSymbol]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [(Nat.even_iff.mpr (by omega : n % 2 = 0)).neg_one_pow]
    simp [cyclicInv, cyclicRecip, h]
  · rw [(Nat.odd_iff.mpr (by omega : n % 2 = 1)).neg_one_pow]
    simp [cyclicInv, cyclicRecip, h]
  · simp [cyclicInv, cyclicRecip, h]
  · simp [cyclicInv, cyclicRecip, h]

theorem recipSeq_cyclicSymbol_nonneg (n : ℕ) : 0 ≤ recipSeq cyclicSymbol n := by
  rw [recipSeq_cyclicSymbol]; exact cyclicRecip_nonneg n

/-- **The head of `(1+z)(1+z^2)` is `-1`.** -/
theorem laguerre_cyclicSymbol :
    2 * recipSeq cyclicSymbol 2 - recipSeq cyclicSymbol 1 ^ 2 = -1 := by
  rw [recipSeq_cyclicSymbol, recipSeq_cyclicSymbol]
  norm_num [cyclicRecip]

/-- **The boundary witness.**  There is a normalized symbol with nonnegative coefficients, zero
beyond degree three -- so the function it expands is entire -- whose reciprocal coefficients are
all nonnegative, and which violates the head inequality.  Zero-freeness of `1/f(-z)` together with
the whole of Observation I therefore does not give `2 h_2 \ge h_1^2`. -/
theorem exists_entire_recipNonneg_violating_laguerre :
    ∃ d : ℕ → ℝ, d 0 = 1 ∧ (∀ n, 0 ≤ d n) ∧ (∀ n, 3 < n → d n = 0) ∧
      (∀ n, 0 ≤ recipSeq d n) ∧ 2 * recipSeq d 2 < recipSeq d 1 ^ 2 :=
  ⟨cyclicSymbol, cyclicSymbol_zero, cyclicSymbol_nonneg, fun _ h => cyclicSymbol_eq_zero h,
    recipSeq_cyclicSymbol_nonneg, by linarith [laguerre_cyclicSymbol]⟩

/-- **What rejects the witness is a minor of size three.**  The symbol is log-concave and its whole
`A_1^{(n)}` row is nonnegative; the minor on rows `\{1,2,4\}` and columns `\{0,1,2\}` is `-1`. -/
theorem not_isPF_cyclicSymbol : ¬ IsPF cyclicSymbol := by
  intro h
  have hf : StrictMono (![1, 2, 4] : Fin 3 → Fin 5) := by decide
  have hg : StrictMono (![0, 1, 2] : Fin 3 → Fin 5) := by decide
  have hdet := h 3 5 _ _ (Shields.mem_increasingSelections.mpr hf)
    (Shields.mem_increasingSelections.mpr hg)
  rw [Matrix.det_fin_three] at hdet
  norm_num [Matrix.submatrix_apply, Shields.toeplitzLower_apply, cyclicSymbol,
    show (![1, 2, 4] : Fin 3 → Fin 5) 2 = 4 from rfl,
    show (![0, 1, 2] : Fin 3 → Fin 5) 2 = 2 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, show ((2 : Fin 5) : ℕ) = 2 from rfl] at hdet

/-! ### What the head asks of the parameters

On a finite product `\prod(1 + t_j z)` the head is the power sum `\sum t_j^2`, so it is the real
parts of the squared parameters that decide the sign.  For a conjugate pair the contribution is
`2\operatorname{Re}(t^2) = 2(\operatorname{Re}t^2 - \operatorname{Im}t^2)`, nonnegative exactly
on the closed cone `|\operatorname{Im}t| \le |\operatorname{Re}t|` -- the zeros `-1/t` within
`\pi/4` of the negative ray.  That cone is strictly larger than the ray itself, and the head
vanishes on its boundary, so the criterion is sharp: a limiting argument has to place the zeros in
a cone, and does not have to place them on the ray. -/

/-- **The head of a conjugate pair of parameters.**  `(1 + tz)(1 + \bar t z)` has real
coefficients, and its head is `2\operatorname{Re}(t^2)`. -/
theorem head_conjPair (t : ℂ) :
    (t + (starRingEnd ℂ) t) ^ 2 - 2 * 1 * (t * (starRingEnd ℂ) t)
      = ((2 * (t ^ 2).re : ℝ) : ℂ) := by
  have h : (t + (starRingEnd ℂ) t) ^ 2 - 2 * 1 * (t * (starRingEnd ℂ) t)
      = t ^ 2 + (starRingEnd ℂ) (t ^ 2) := by
    rw [map_pow]; ring
  rw [h, Complex.add_conj]

/-- **The cone the head asks for.**  A conjugate pair contributes a nonnegative head exactly when
its parameter lies in the closed cone `|\operatorname{Im}t| \le |\operatorname{Re}t|`, which is
the half-angle `\pi/4` about the real axis. -/
theorem head_conjPair_nonneg_iff (t : ℂ) : 0 ≤ 2 * (t ^ 2).re ↔ |t.im| ≤ |t.re| := by
  rw [pow_two, Complex.mul_re]
  constructor <;> intro h <;>
    nlinarith [abs_nonneg t.im, abs_nonneg t.re, sq_abs t.im, sq_abs t.re]

/-- The witness read off its parameters: `(1+z)(1+z^2) = (1+z)(1+iz)(1-iz)`, the real parameter
contributing `1` and the conjugate pair at `\pm i` contributing `2\operatorname{Re}(i^2) = -2`.
The pair sits outside the cone, and that is the whole of the failure. -/
theorem head_cyclicSymbol_parameters :
    (1 : ℝ) + 2 * ((Complex.I) ^ 2).re = -1 ∧ ¬ |(Complex.I).im| ≤ |(Complex.I).re| :=
  ⟨by norm_num [Complex.I_sq], by simp⟩

end EdreiClass

/-! ### Axiom footprint -/

section AxiomCheck

/-- info: 'EdreiClass.two_recipSeq_two_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.two_recipSeq_two_sub_sq

/-- info: 'EdreiClass.laguerre_recipSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.laguerre_recipSeq

/-- info: 'EdreiClass.tendsto_norm_recipFun_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.tendsto_norm_recipFun_atTop

/-- info: 'EdreiClass.exists_log_of_hasFPowerSeriesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.exists_log_of_hasFPowerSeriesAt

/-- info: 'EdreiClass.exists_log_recipFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.exists_log_recipFun

/-- info: 'EdreiClass.laguerre_iff_iteratedDeriv_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.laguerre_iff_iteratedDeriv_log

/-- info: 'EdreiClass.laguerre_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.laguerre_of_tendsto

/-- info: 'EdreiClass.recipSeq_cyclicSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.recipSeq_cyclicSymbol

/-- info: 'EdreiClass.exists_entire_recipNonneg_violating_laguerre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.exists_entire_recipNonneg_violating_laguerre

/-- info: 'EdreiClass.not_isPF_cyclicSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.not_isPF_cyclicSymbol

/-- info: 'EdreiClass.head_conjPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.head_conjPair

/-- info: 'EdreiClass.head_conjPair_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdreiClass.head_conjPair_nonneg_iff

end AxiomCheck
