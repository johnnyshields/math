/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.FiniteLaguerre
import EdreiClass.PadeTable
import Shields.RingTheory.Symmetric.NewtonMultiset

/-!
# The Laguerre inequality at the origin, past the finite case

`FiniteLaguerre` proves `a_1^2 \ge 2 a_0 a_2` for a *finite* Pólya-frequency symbol, where the
parameters are available with no analytic input.  This module carries that inequality to symbols
that are not polynomials, and fixes what an infinite symbol must supply on top of total positivity
before the inequality can hold at all.

## What total positivity alone cannot give

The reciprocal `1/D(-z)` of a totally positive symbol is again totally positive
(`IsPF.reciprocal`, Aissen--Schoenberg--Whitney's Lemma 1) and again normalized, and on it the
Laguerre expression is **exactly negated**: `laguerre_recipSeq` reads
`h_1^2 - 2 h_0 h_2 = -(a_1^2 - 2 a_0 a_2)` from the first three convolution identities.  So the
class `IsPF d ∧ d 0 = 1` carries an involution under which the target changes sign, and a proof of
the target from those hypotheses alone would force `a_1^2 = 2 a_0 a_2` for *every* totally
positive symbol (`laguerre_eq_of_forall_isPF`).  The geometric symbol `1/(1-z)` refutes that in
one line (`not_forall_laguerre_of_isPF`), so the target is **unprovable from total positivity and
normalization alone** --- not because the available minors are too few, but because no property
invariant under the reciprocal involution can decide a quantity that involution negates.  Entirety
is what breaks the symmetry: the involution exchanges the zeros of the symbol with its poles.

## What the limit passage gives

`laguerre_nonneg_of_isNegRayLimit` is the inequality for every locally uniform limit of
polynomials with all roots on the closed negative ray, and
`laguerre_nonneg_of_isFinitePFPolyLimit` is the same for a limit of finite Pólya-frequency
symbols.  The approximants need not be truncations of the symbol --- and must not be taken to be,
since a truncation of a Pólya-frequency sequence need not be one.

What the slack is *for* is the second-order Schoenberg--Edrei bound:
`sum_inv_norm_sq_le_laguerre_of_isNegRayLimit` gives `∑‖xᵢ‖⁻² ≤ f'(0)^2 - f(0)f''(0)` over every
finite set of zeros, one order above `SchoenbergSumBound`'s `∑‖xᵢ‖⁻¹ ≤ f'(0)`, with the same
hypotheses and no summability assumed.  The inequality above is its `S = ∅` case.

* `nonnegRay` --- the closed nonnegative real ray, and its closure properties.
* `laguerre_eq_ofReal_sum_inv_norm_sq`, `sum_inv_norm_sq_le_laguerre_of_rootsInNegRay` --- on a
  negative-ray polynomial the Laguerre expression is `\sum\|r\|^{-2}` over the zeros, exactly, and
  therefore dominates the same sum over any finite subset of them.
* `laguerreAtZero` --- the Laguerre expression `f'(0)^2 - f(0) f''(0)`.
* `laguerreAtZero_mem_nonnegRay_of_isNegRayLimit` --- it is a nonnegative real in the limit class.
* `laguerre_nonneg_of_isNegRayLimit`, `laguerre_nonneg_of_isFinitePFPolyLimit` --- the inequality
  in the symbol's own coefficients.
* `sum_inv_norm_sq_le_laguerre_of_isNegRayLimit`, `sum_inv_norm_sq_le_coeff_of_isNegRayLimit` ---
  the second-order Schoenberg--Edrei bound, `\sum\|x_i\|^{-2} \le a_1^2 - 2 a_0 a_2`.
* `laguerre_recipSeq`, `laguerre_eq_of_forall_isPF`, `not_forall_laguerre_of_isPF` --- the
  reciprocal involution and the obstruction it certifies.
* `newton3_eq_sum_cube_prod_one_add`, `sum_inv_norm_cube_le_newtonThree_of_isNegRayLimit` --- the
  third rung, `\sum\|x_i\|^{-3} \le a_1^3 - 3a_0a_1a_2 + 3a_0^2a_3`.
* `newton3_recipSeq`, `newton_parity_geometric` --- the involution **fixes** the third rung where
  it negates the second, so the obstruction is parity-selective.
* `psum_neg_inv_roots_eq_ofReal`, `esymm_neg_inv_roots_eq_coeff` --- every rung at the polynomial
  level: `\sum\|r\|^{-k}` is the `k`-th power sum of the Edrei parameters and the coefficients are
  their elementary symmetric functions, so `Shields.psum_eq_mul_esymm_sub_sum` gives the recursion
  at every `k`.  Only the analytic half is proved one `k` at a time.

Sorry-free.
-/

open Filter Metric Polynomial Set Topology

namespace EdreiClass

/-! ### The nonnegative ray

The target is a real inequality read off a complex-analytic limit, so the limit passage needs the
set of nonnegative reals inside `ℂ` and the fact that it is closed. -/

/-- **The closed nonnegative real ray** in `ℂ`. -/
def nonnegRay : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}

theorem isClosed_nonnegRay : IsClosed nonnegRay := by
  have h : nonnegRay = (Complex.im ⁻¹' {0}) ∩ (Complex.re ⁻¹' Ici 0) := by
    ext z; simp [nonnegRay]
  rw [h]
  exact (isClosed_singleton.preimage Complex.continuous_im).inter
    (isClosed_Ici.preimage Complex.continuous_re)

theorem ofReal_mem_nonnegRay {t : ℝ} (ht : 0 ≤ t) : (t : ℂ) ∈ nonnegRay :=
  ⟨Complex.ofReal_im t, by rwa [Complex.ofReal_re]⟩

/-! ### The Laguerre expression -/

/-- **The Laguerre expression at the origin**, `f'(0)^2 - f(0) f''(0)`.  On a symbol with Taylor
coefficients `a_n` it is `a_1^2 - 2 a_0 a_2`. -/
noncomputable def laguerreAtZero (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv 1 f 0 ^ 2 - iteratedDeriv 0 f 0 * iteratedDeriv 2 f 0

theorem laguerreAtZero_eval (p : Polynomial ℂ) :
    laguerreAtZero (fun z => p.eval z) = p.coeff 1 ^ 2 - 2 * p.coeff 0 * p.coeff 2 := by
  rw [laguerreAtZero, NoEscapeCoeff.iteratedDeriv_eval_zero, NoEscapeCoeff.iteratedDeriv_eval_zero,
    NoEscapeCoeff.iteratedDeriv_eval_zero]
  norm_num [Nat.factorial]
  ring

/-! ### The Laguerre expression counts the zeros, quadratically

`SchoenbergSumBound`'s `coeff_one_re_eq_sum_inv_norm` reads the linear coefficient of a normalized
negative-ray polynomial as `∑‖r‖⁻¹` over its zeros with multiplicity.  The Laguerre expression is
the second-order companion: it is `∑‖r‖⁻²`, exactly, and the inequality of this module is that
identity read through a limit. -/

/-- **The Laguerre expression is the sum of the squared reciprocal moduli of the zeros.**  For a
polynomial with all zeros on the closed negative ray and normalized at the origin,
`p_1^2 - 2 p_0 p_2` is real and counts the zeros with multiplicity. -/
theorem laguerre_eq_ofReal_sum_inv_norm_sq {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1) :
    q.coeff 1 ^ 2 - 2 * q.coeff 0 * q.coeff 2
      = (((q.roots.map fun r => (‖r‖⁻¹) ^ 2).sum : ℝ) : ℂ) := by
  have hne : ∀ r ∈ q.roots, r ≠ 0 := by
    intro r hr hr0
    have hev : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hr0, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hev
    exact one_ne_zero hev
  have hstep : ∀ r ∈ q.roots, (-r⁻¹) ^ 2 = ((((‖r‖⁻¹) ^ 2 : ℝ)) : ℂ) := by
    intro r hr
    rw [neg_inv_eq_inv_norm_of_mem_negRay (hray r (Polynomial.isRoot_of_mem_roots hr)) (hne r hr)]
    push_cast
    ring
  have hid : q.coeff 1 ^ 2 - 2 * q.coeff 0 * q.coeff 2
      = ((q.roots.map fun r => -r⁻¹).map fun t => t ^ 2).sum := by
    conv_lhs => rw [eq_prod_one_add_roots_of_splits (IsAlgClosed.splits q) h0]
    exact laguerre_eq_sum_sq_prod_one_add _
  calc q.coeff 1 ^ 2 - 2 * q.coeff 0 * q.coeff 2
      = (q.roots.map fun r => (-r⁻¹) ^ 2).sum := by rw [hid, Multiset.map_map]; rfl
    _ = (q.roots.map fun r => ((((‖r‖⁻¹) ^ 2 : ℝ)) : ℂ)).sum := by
          rw [Multiset.map_congr rfl hstep]
    _ = (((q.roots.map fun r => ((‖r‖⁻¹) ^ 2 : ℝ)).sum : ℝ) : ℂ) := by
          rw [show (q.roots.map fun r => ((((‖r‖⁻¹) ^ 2 : ℝ)) : ℂ))
            = (q.roots.map fun r => ((‖r‖⁻¹) ^ 2 : ℝ)).map (fun t : ℝ => (t : ℂ)) by
              rw [Multiset.map_map]; rfl]
          exact sum_map_ofReal _

/-- **The polynomial bound.**  Any finite set of zeros of a normalized negative-ray polynomial
satisfies `∑‖y‖⁻² ≤ p_1^2 - 2 p_0 p_2`.  This is the second-order companion of
`sum_inv_norm_le_coeff_one_of_rootsInNegRay`. -/
theorem sum_inv_norm_sq_le_laguerre_of_rootsInNegRay {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1)
    {T : Finset ℂ} (hT : ∀ y ∈ T, q.eval y = 0) :
    ∑ y ∈ T, (‖y‖⁻¹) ^ 2 ≤ (q.coeff 1 ^ 2 - 2 * q.coeff 0 * q.coeff 2).re := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  rw [laguerre_eq_ofReal_sum_inv_norm_sq hray h0, Complex.ofReal_re]
  have hsub : T ⊆ q.roots.toFinset := fun y hy =>
    Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hq0, hT y hy⟩)
  calc ∑ y ∈ T, (‖y‖⁻¹) ^ 2
      ≤ ∑ y ∈ q.roots.toFinset, (‖y‖⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by positivity
    _ ≤ (q.roots.map fun r => (‖r‖⁻¹) ^ 2).sum :=
        sum_toFinset_le_sum_multiset fun y => by positivity

/-- The identity without the normalization, through the ratio by `p_0^2`.  The zeros do not move
under the rescaling, so the right-hand side is unchanged. -/
theorem laguerre_div_eq_ofReal_sum_inv_norm_sq {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 ≠ 0) :
    laguerreAtZero (fun z => q.eval z) / (q.eval 0) ^ 2
      = (((q.roots.map fun r => (‖r‖⁻¹) ^ 2).sum : ℝ) : ℂ) := by
  set c : ℂ := q.coeff 0 with hc
  set P : Polynomial ℂ := Polynomial.C c⁻¹ * q with hP
  have hPray : RootsInNegRay P := by
    intro z hz
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h (inv_ne_zero h0)
    · exact hray z h
  have hPc : ∀ k, P.coeff k = c⁻¹ * q.coeff k := fun k => by
    rw [hP, Polynomial.coeff_C_mul]
  have hP0 : P.coeff 0 = 1 := by rw [hPc 0, ← hc, inv_mul_cancel₀ h0]
  have hroots : P.roots = q.roots := by
    rw [hP, Polynomial.roots_C_mul _ (inv_ne_zero h0)]
  have hkey := laguerre_eq_ofReal_sum_inv_norm_sq hPray hP0
  rw [hroots, hPc 0, hPc 1, hPc 2] at hkey
  rw [laguerreAtZero_eval, ← Polynomial.coeff_zero_eq_eval_zero, ← hc]
  rw [← hkey]
  field_simp
  ring

/-- **The Laguerre expression of an approximant, normalized by its value at the origin, is a
nonnegative real.**  The normalization is what makes the statement independent of the
approximant's leading coefficient, which the limit does not control. -/
theorem laguerre_div_mem_nonnegRay {p : Polynomial ℂ} (hray : RootsInNegRay p)
    (hp0 : p.eval 0 ≠ 0) :
    laguerreAtZero (fun z => p.eval z) / (p.eval 0) ^ 2 ∈ nonnegRay := by
  have h0 : p.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  rw [laguerre_div_eq_ofReal_sum_inv_norm_sq hray h0]
  refine ofReal_mem_nonnegRay ?_
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
  positivity

/-! ### The limit passage -/

/-- **The Laguerre expression of a negative-ray limit is a nonnegative real.**  The approximants'
Laguerre expressions are nonnegative reals once divided by their values at the origin, those
values tend to `1`, and the nonnegative ray is closed. -/
theorem laguerreAtZero_mem_nonnegRay_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) : laguerreAtZero f ∈ nonnegRay := by
  obtain ⟨p, hray, hconv⟩ := hf
  have hFd : ∀ n, Differentiable ℂ fun z => (p n).eval z := fun n => by fun_prop
  have hloc : TendstoLocallyUniformlyOn (fun n z => (p n).eval z) f atTop (ball (0 : ℂ) 1) :=
    hconv.tendstoLocallyUniformlyOn.mono (subset_univ _)
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hm : ∀ m, Tendsto (fun n => iteratedDeriv m (fun z => (p n).eval z) 0) atTop
      (𝓝 (iteratedDeriv m f 0)) := fun m =>
    (tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball hFd hloc m).tendsto_at hzero
  have hL : Tendsto (fun n => laguerreAtZero (fun z => (p n).eval z)) atTop
      (𝓝 (laguerreAtZero f)) := ((hm 1).pow 2).sub ((hm 0).mul (hm 2))
  have h0 : Tendsto (fun n => (p n).eval 0) atTop (𝓝 1) := by
    have h := hm 0
    simp only [iteratedDeriv_zero] at h
    rwa [hf0] at h
  have hne : ∀ᶠ n in atTop, (p n).eval 0 ≠ 0 := h0.eventually_ne one_ne_zero
  have hdiv : Tendsto (fun n => laguerreAtZero (fun z => (p n).eval z) / ((p n).eval 0) ^ 2)
      atTop (𝓝 (laguerreAtZero f)) := by
    have h := hL.div (h0.pow 2) (by norm_num)
    rwa [one_pow, div_one] at h
  refine isClosed_nonnegRay.mem_of_tendsto hdiv ?_
  filter_upwards [hne] with n hn using laguerre_div_mem_nonnegRay (hray n) hn

/-! ### The inequality in the symbol's coefficients -/

/-- The Taylor coefficients of an entire symbol are its iterated derivatives at the origin. -/
theorem IsCoeffOf.iteratedDeriv_zero {d : ℕ → ℝ} {f : ℂ → ℂ} (h : IsCoeffOf d f) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * (d n : ℂ) := by
  have h1 := h.hasFPowerSeriesAt
  have heq := h1.eq_formalMultilinearSeries h1.analyticAt.hasFPowerSeriesAt
  have hco := congrArg (fun q => FormalMultilinearSeries.coeff q n) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hco
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hco, mul_div_cancel₀ _ hfac]

/-- **The Laguerre inequality at the origin for a negative-ray limit.**  For a normalized symbol
whose generating function is a locally uniform limit of polynomials with all roots on the closed
negative ray, `a_1^2 \ge 2 a_0 a_2`. -/
theorem laguerre_nonneg_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f) :
    2 * d 0 * d 2 ≤ d 1 ^ 2 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hmem := laguerreAtZero_mem_nonnegRay_of_isNegRayLimit hf hf0
  have hval : laguerreAtZero f = ((d 1 ^ 2 - 2 * d 0 * d 2 : ℝ) : ℂ) := by
    rw [laguerreAtZero, hd.iteratedDeriv_zero 0, hd.iteratedDeriv_zero 1, hd.iteratedDeriv_zero 2]
    norm_num [Nat.factorial]
    ring
  rw [hval] at hmem
  have h := hmem.2
  rw [Complex.ofReal_re] at h
  linarith

/-- **The Laguerre inequality at the origin for a limit of finite Pólya-frequency symbols.**  No
representation theorem and no appeal to Schoenberg--Edrei: the approximants carry total positivity
themselves, and the sector argument turns each into a finite Edrei form. -/
theorem laguerre_nonneg_of_isFinitePFPolyLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    {q : ℕ → Polynomial ℝ} (hq : ∀ n, IsFinitePFPoly (q n))
    (hconv : TendstoLocallyUniformly
      (fun n z => ((q n).map (algebraMap ℝ ℂ)).eval z) f Filter.atTop)
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) :
    2 * d 0 * d 2 ≤ d 1 ^ 2 :=
  laguerre_nonneg_of_isNegRayLimit hd h0 (isNegRayLimit_of_isFinitePFPoly hq hconv)

/-! ### The second-order Schoenberg--Edrei bound

`SchoenbergSumBound` proves `∑‖xᵢ‖⁻¹ ≤ f'(0)` over any finite set of zeros of a negative-ray
limit, with no representation and no summability hypothesis.  The Laguerre expression carries the
same statement one order up: `∑‖xᵢ‖⁻² ≤ f'(0)^2 - f(0)f''(0)`.  The inequality of this module is
the case `S = ∅`, so the bound is strictly stronger --- it says what the slack is *for*. -/

/-- The ratio form of the polynomial bound. -/
theorem sum_inv_norm_sq_le_laguerre_div_of_rootsInNegRay {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.eval 0 ≠ 0)
    {T : Finset ℂ} (hT : ∀ y ∈ T, q.eval y = 0) :
    ∑ y ∈ T, (‖y‖⁻¹) ^ 2 ≤ (laguerreAtZero (fun z => q.eval z) / (q.eval 0) ^ 2).re := by
  have hq0 : q ≠ 0 := fun h => h0 (by rw [h]; simp)
  rw [laguerre_div_eq_ofReal_sum_inv_norm_sq hray (by rwa [Polynomial.coeff_zero_eq_eval_zero]),
    Complex.ofReal_re]
  have hsub : T ⊆ q.roots.toFinset := fun y hy =>
    Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hq0, hT y hy⟩)
  calc ∑ y ∈ T, (‖y‖⁻¹) ^ 2
      ≤ ∑ y ∈ q.roots.toFinset, (‖y‖⁻¹) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by positivity
    _ ≤ (q.roots.map fun r => (‖r‖⁻¹) ^ 2).sum :=
        sum_toFinset_le_sum_multiset fun y => by positivity

/-- The normalized Laguerre expressions of the approximants converge to that of the limit. -/
theorem tendsto_laguerre_div_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) (hf0 : f 0 = 1) :
    Tendsto (fun n => laguerreAtZero (fun z => (p n).eval z) / ((p n).eval 0) ^ 2) atTop
      (𝓝 (laguerreAtZero f)) := by
  have hFd : ∀ n, Differentiable ℂ fun z => (p n).eval z := fun n => by fun_prop
  have hloc : TendstoLocallyUniformlyOn (fun n z => (p n).eval z) f atTop (ball (0 : ℂ) 1) :=
    hconv.tendstoLocallyUniformlyOn.mono (subset_univ _)
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hm : ∀ m, Tendsto (fun n => iteratedDeriv m (fun z => (p n).eval z) 0) atTop
      (𝓝 (iteratedDeriv m f 0)) := fun m =>
    (tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball hFd hloc m).tendsto_at hzero
  have hL : Tendsto (fun n => laguerreAtZero (fun z => (p n).eval z)) atTop
      (𝓝 (laguerreAtZero f)) := ((hm 1).pow 2).sub ((hm 0).mul (hm 2))
  have h0 : Tendsto (fun n => (p n).eval 0) atTop (𝓝 1) := by
    have h := hm 0
    simp only [iteratedDeriv_zero] at h
    rwa [hf0] at h
  have h := hL.div (h0.pow 2) (by norm_num)
  rwa [one_pow, div_one] at h

/-- **The disc bound, second order.**  Disjoint discs of radius `R` about a finite set of zeros of
the limit, on whose spheres the limit does not vanish, capture distinct zeros of the approximants,
so the shifted squared reciprocal moduli are bounded by the limit's Laguerre expression. -/
theorem sum_inv_norm_sq_add_le_laguerre_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hray : ∀ n, RootsInNegRay (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) (hf0 : f 0 = 1)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y)
    (hsph : ∀ x ∈ S, ∀ z ∈ Metric.sphere x R, f z ≠ 0) :
    ∑ x ∈ S, ((‖x‖ + R)⁻¹) ^ 2 ≤ (laguerreAtZero f).re := by
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  have hpa : ∀ n, AnalyticOnNhd ℂ (fun z => (p n).eval z) Set.univ := fun n =>
    (p n).differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hval : Tendsto (fun n => (p n).eval 0) atTop (𝓝 1) := by
    have h := tendsto_coeff_zero_of_negRayLimit hconv hf0
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp
    (tendsto_laguerre_div_of_negRayLimit hconv hf0)) ?_
  have hzeros : ∀ x ∈ S, ∀ᶠ n in atTop, ∃ z ∈ Metric.ball x R, (p n).eval z = 0 := by
    intro x hx
    refine Shields.eventually_exists_zero_of_tendstoUniformlyOn hR
      (hfa.mono (Set.subset_univ _)) (fun n => (hpa n).mono (Set.subset_univ _)) (hS x hx)
      (hsph x hx) ?_
    exact (tendstoLocallyUniformly_iff_forall_isCompact.mp hconv) _ (isCompact_sphere x R)
  have hne0 : ∀ᶠ n in atTop, (p n).eval 0 ≠ 0 := hval.eventually_ne one_ne_zero
  filter_upwards [(Filter.eventually_all_finset _).mpr hzeros, hne0] with n hall hn0
  choose! y hy1 hy2 using hall
  have hyinj : ∀ x ∈ S, ∀ x' ∈ S, y x = y x' → x = x' := by
    intro x hx x' hx' hyy
    by_contra hxx
    have h1 : dist x (y x) < R := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hy1 x hx)
    have h2 : dist (y x') x' < R := Metric.mem_ball.mp (hy1 x' hx')
    have := hsep x hx x' hx' hxx
    have hd : dist x x' ≤ dist x (y x) + dist (y x') x' := by
      rw [hyy]; exact dist_triangle _ _ _
    linarith
  have hy0 : ∀ x ∈ S, y x ≠ 0 := by
    intro x hx h
    have hev := hy2 x hx
    rw [h] at hev
    exact hn0 hev
  have hbound : ∀ x ∈ S, ((‖x‖ + R)⁻¹) ^ 2 ≤ (‖y x‖⁻¹) ^ 2 := by
    intro x hx
    have hlt : ‖y x‖ < ‖x‖ + R := by
      have h := Metric.mem_ball.mp (hy1 x hx)
      rw [Complex.dist_eq] at h
      calc ‖y x‖ = ‖x + (y x - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖y x - x‖ := norm_add_le _ _
        _ < ‖x‖ + R := by linarith
    have hpos : (0 : ℝ) < ‖y x‖ := norm_pos_iff.mpr (hy0 x hx)
    have hinv : (‖x‖ + R)⁻¹ ≤ ‖y x‖⁻¹ := inv_anti₀ hpos hlt.le
    have hnn : (0 : ℝ) ≤ (‖x‖ + R)⁻¹ := by positivity
    nlinarith [hinv, hnn]
  calc ∑ x ∈ S, ((‖x‖ + R)⁻¹) ^ 2
      ≤ ∑ x ∈ S, (‖y x‖⁻¹) ^ 2 := Finset.sum_le_sum hbound
    _ = ∑ t ∈ S.image y, (‖t‖⁻¹) ^ 2 :=
        (Finset.sum_image (f := fun t : ℂ => (‖t‖⁻¹) ^ 2) hyinj).symm
    _ ≤ (laguerreAtZero (fun z => (p n).eval z) / ((p n).eval 0) ^ 2).re := by
        refine sum_inv_norm_sq_le_laguerre_div_of_rootsInNegRay (hray n) hn0 ?_
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        exact hy2 x hx

/-- **The second-order Schoenberg--Edrei bound.**  For a locally uniform limit of polynomials with
all zeros on the closed negative ray, normalized by `f(0) = 1`, every finite set of zeros satisfies
`∑‖xᵢ‖⁻² ≤ f'(0)^2 - f(0)f''(0)`.  No Edrei representation and no summability hypothesis. -/
theorem sum_inv_norm_sq_le_laguerre_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0) :
    ∑ x ∈ S, (‖x‖⁻¹) ^ 2 ≤ (laguerreAtZero f).re := by
  obtain ⟨p, hray, hconv⟩ := hf
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  have hxne : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h
    have hz := hS x hx
    rw [h, hf0] at hz
    exact one_ne_zero hz
  have hxpos : ∀ x ∈ S, (0 : ℝ) < ‖x‖ := fun x hx => norm_pos_iff.mpr (hxne x hx)
  have hiso : ∀ x ∈ S, ∃ δ > 0, ∀ z, dist z x < δ → z ≠ x → f z ≠ 0 := by
    intro x _
    rcases (hfa x (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hzero | hisoz
    · exfalso
      have := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ x) hzero (Set.mem_univ (0 : ℂ))
      rw [hf0] at this
      exact one_ne_zero this
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hisoz
      obtain ⟨δ, hδ, hδne⟩ := hisoz
      exact ⟨δ, hδ, fun z hz hzx => hδne hz (by simpa using hzx)⟩
  choose! δ hδpos hδne using hiso
  set C : ℝ := ∑ x ∈ S, 3 * (‖x‖⁻¹) ^ 3 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ => by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0), R < c := by
    intro c hc
    filter_upwards [_root_.Ioo_mem_nhdsGT hc] with R hR using hR.2
  have hgood : ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 < R ∧ R * C ≤ ε) ∧ (∀ x ∈ S, R < δ x) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y := by
    refine Filter.Eventually.and (Filter.Eventually.and self_mem_nhdsWithin ?_)
      (Filter.Eventually.and ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, hsmall (ε / (C + 1)) (by positivity)] with R hR0 hRc
      have hR0' : (0 : ℝ) < R := hR0
      have hC1 : (0 : ℝ) < C + 1 := by linarith
      rw [lt_div_iff₀ hC1] at hRc
      nlinarith [hR0', hRc]
    · exact (Filter.eventually_all_finset _).mpr fun x hx => hsmall (δ x) (hδpos x hx)
    · refine (Filter.eventually_all_finset _).mpr fun x _ => ?_
      refine (Filter.eventually_all_finset _).mpr fun y _ => ?_
      by_cases hxy : x = y
      · exact Filter.Eventually.of_forall fun R hne => absurd hxy hne
      · have hd : (0 : ℝ) < dist x y / 2 := by
          have := dist_pos.mpr hxy
          linarith
        filter_upwards [hsmall (dist x y / 2) hd] with R hR _
        linarith
  obtain ⟨R, ⟨⟨hR0, hRC⟩, hRδ, hsep⟩⟩ := hgood.exists
  have hsph : ∀ x ∈ S, ∀ z ∈ Metric.sphere x R, f z ≠ 0 := by
    intro x hx z hz
    rw [Metric.mem_sphere] at hz
    refine hδne x hx z (by rw [hz]; exact hRδ x hx) ?_
    intro hzx
    rw [hzx, dist_self] at hz
    exact hR0.ne hz
  have hmain := sum_inv_norm_sq_add_le_laguerre_of_negRayLimit hray hconv hf0 hS hR0 hsep hsph
  have hshift : ∑ x ∈ S, (‖x‖⁻¹) ^ 2 ≤ (∑ x ∈ S, ((‖x‖ + R)⁻¹) ^ 2) + R * C := by
    rw [hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have ha : (0 : ℝ) < ‖x‖ := hxpos x hx
    have hb : (0 : ℝ) < ‖x‖ + R := by linarith
    rw [← sub_nonneg]
    have hexp : ((‖x‖ + R)⁻¹) ^ 2 + R * (3 * (‖x‖⁻¹) ^ 3) - (‖x‖⁻¹) ^ 2
        = (R * ‖x‖ ^ 2 + 5 * R ^ 2 * ‖x‖ + 3 * R ^ 3) / (‖x‖ ^ 3 * (‖x‖ + R) ^ 2) := by
      field_simp
      ring
    rw [hexp]
    positivity
  linarith

/-- **The second-order bound in the symbol's own coefficients.** -/
theorem sum_inv_norm_sq_le_coeff_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0) :
    ∑ x ∈ S, (‖x‖⁻¹) ^ 2 ≤ d 1 ^ 2 - 2 * d 0 * d 2 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hval : laguerreAtZero f = ((d 1 ^ 2 - 2 * d 0 * d 2 : ℝ) : ℂ) := by
    rw [laguerreAtZero, hd.iteratedDeriv_zero 0, hd.iteratedDeriv_zero 1, hd.iteratedDeriv_zero 2]
    norm_num [Nat.factorial]
    ring
  have h := sum_inv_norm_sq_le_laguerre_of_isNegRayLimit hf hf0 hS
  rwa [hval, Complex.ofReal_re] at h

/-! ### The third rung

The bound above is the second rung of a ladder.  Writing `N_k` for the `k`-th Newton polynomial in
the coefficients --- `N_1 = a_1`, `N_2 = a_1^2 - 2a_0a_2`, `N_3 = a_1^3 - 3a_0a_1a_2 + 3a_0^2a_3`
--- the coefficients of a symbol are the elementary symmetric functions of its Edrei parameters, so
`N_k` is their `k`-th power sum.  The third rung is built here in full; what makes it worth
building separately from the second is that the reciprocal involution treats the two differently.
`laguerre_recipSeq` **negates** the second rung; `newton3_recipSeq` **fixes** the third.  So the
obstruction of this module is parity-selective: it closes the even rungs to any argument from
`IsPF` and normalization alone, and says nothing about the odd ones. -/

/-- **The third Newton rung at the origin**, `a_1^3 - 3a_0a_1a_2 + 3a_0^2a_3`. -/
noncomputable def newtonThree (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv 1 f 0 ^ 3
    - 3 * iteratedDeriv 0 f 0 * iteratedDeriv 1 f 0 * (iteratedDeriv 2 f 0 / 2)
    + 3 * iteratedDeriv 0 f 0 ^ 2 * (iteratedDeriv 3 f 0 / 6)

theorem newtonThree_eval (p : Polynomial ℂ) :
    newtonThree (fun z => p.eval z)
      = p.coeff 1 ^ 3 - 3 * p.coeff 0 * p.coeff 1 * p.coeff 2 + 3 * p.coeff 0 ^ 2 * p.coeff 3 := by
  rw [newtonThree, NoEscapeCoeff.iteratedDeriv_eval_zero, NoEscapeCoeff.iteratedDeriv_eval_zero,
    NoEscapeCoeff.iteratedDeriv_eval_zero, NoEscapeCoeff.iteratedDeriv_eval_zero]
  norm_num [Nat.factorial]

/-- **The third rung on a finite product of linear factors is the third power sum.**  Adjoining a
factor `1 + rX` shifts the three coefficients by `r` times their predecessors, and the shifts
cancel to leave `r^3`.  An identity over any commutative ring, with no positivity and no
reality --- the companion of `laguerre_eq_sum_sq_prod_one_add`. -/
theorem newton3_eq_sum_cube_prod_one_add {R : Type*} [CommRing R] (rs : Multiset R) :
    ((rs.map fun r => 1 + Polynomial.C r * Polynomial.X).prod).coeff 1 ^ 3
        - 3 * ((rs.map fun r => 1 + Polynomial.C r * Polynomial.X).prod).coeff 1
            * ((rs.map fun r => 1 + Polynomial.C r * Polynomial.X).prod).coeff 2
        + 3 * ((rs.map fun r => 1 + Polynomial.C r * Polynomial.X).prod).coeff 3
      = (rs.map fun r => r ^ 3).sum := by
  induction rs using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    set Q := (s.map fun r => 1 + Polynomial.C r * Polynomial.X).prod with hQ
    have hQ0 : Q.coeff 0 = 1 := coeff_zero_prod_one_add s
    have hshift : ∀ n : ℕ, (Polynomial.C a * Polynomial.X * Q).coeff (n + 1) = a * Q.coeff n := by
      intro n
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have h1 : ((1 + Polynomial.C a * Polynomial.X) * Q).coeff 1 = Q.coeff 1 + a * Q.coeff 0 := by
      rw [add_mul, one_mul, Polynomial.coeff_add, hshift 0]
    have h2 : ((1 + Polynomial.C a * Polynomial.X) * Q).coeff 2 = Q.coeff 2 + a * Q.coeff 1 := by
      rw [add_mul, one_mul, Polynomial.coeff_add, show (2 : ℕ) = 1 + 1 from rfl, hshift 1]
    have h3 : ((1 + Polynomial.C a * Polynomial.X) * Q).coeff 3 = Q.coeff 3 + a * Q.coeff 2 := by
      rw [add_mul, one_mul, Polynomial.coeff_add, show (3 : ℕ) = 2 + 1 from rfl, hshift 2]
    rw [h1, h2, h3, hQ0]
    linear_combination ih

/-- **The third rung is the sum of the cubed reciprocal moduli of the zeros.** -/
theorem newton3_eq_ofReal_sum_inv_norm_cube {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1) :
    q.coeff 1 ^ 3 - 3 * q.coeff 0 * q.coeff 1 * q.coeff 2 + 3 * q.coeff 0 ^ 2 * q.coeff 3
      = (((q.roots.map fun r => (‖r‖⁻¹) ^ 3).sum : ℝ) : ℂ) := by
  have hne : ∀ r ∈ q.roots, r ≠ 0 := by
    intro r hr hr0
    have hev : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hr0, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hev
    exact one_ne_zero hev
  have hstep : ∀ r ∈ q.roots, (-r⁻¹) ^ 3 = ((((‖r‖⁻¹) ^ 3 : ℝ)) : ℂ) := by
    intro r hr
    rw [neg_inv_eq_inv_norm_of_mem_negRay (hray r (Polynomial.isRoot_of_mem_roots hr)) (hne r hr)]
    push_cast
    ring
  have hid : q.coeff 1 ^ 3 - 3 * q.coeff 1 * q.coeff 2 + 3 * q.coeff 3
      = ((q.roots.map fun r => -r⁻¹).map fun t => t ^ 3).sum := by
    conv_lhs => rw [eq_prod_one_add_roots_of_splits (IsAlgClosed.splits q) h0]
    exact newton3_eq_sum_cube_prod_one_add _
  have hcast : ((q.roots.map fun r => -r⁻¹).map fun t => t ^ 3).sum
      = (((q.roots.map fun r => ((‖r‖⁻¹) ^ 3 : ℝ)).sum : ℝ) : ℂ) := by
    rw [Multiset.map_map]
    calc (q.roots.map fun r => (-r⁻¹) ^ 3).sum
        = (q.roots.map fun r => ((((‖r‖⁻¹) ^ 3 : ℝ)) : ℂ)).sum := by
          rw [Multiset.map_congr rfl hstep]
      _ = (((q.roots.map fun r => ((‖r‖⁻¹) ^ 3 : ℝ)).sum : ℝ) : ℂ) := by
          rw [show (q.roots.map fun r => ((((‖r‖⁻¹) ^ 3 : ℝ)) : ℂ))
            = (q.roots.map fun r => ((‖r‖⁻¹) ^ 3 : ℝ)).map (fun t : ℝ => (t : ℂ)) by
              rw [Multiset.map_map]; rfl]
          exact sum_map_ofReal _
  rw [h0, ← hcast, ← hid]
  ring

/-- The identity without the normalization, through the ratio by `p_0^3`. -/
theorem newtonThree_div_eq_ofReal_sum_inv_norm_cube {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.eval 0 ≠ 0) :
    newtonThree (fun z => q.eval z) / (q.eval 0) ^ 3
      = (((q.roots.map fun r => (‖r‖⁻¹) ^ 3).sum : ℝ) : ℂ) := by
  have hc0 : q.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  set c : ℂ := q.coeff 0 with hc
  set P : Polynomial ℂ := Polynomial.C c⁻¹ * q with hP
  have hPray : RootsInNegRay P := by
    intro z hz
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h (inv_ne_zero hc0)
    · exact hray z h
  have hPc : ∀ k, P.coeff k = c⁻¹ * q.coeff k := fun k => by
    rw [hP, Polynomial.coeff_C_mul]
  have hP0 : P.coeff 0 = 1 := by rw [hPc 0, ← hc, inv_mul_cancel₀ hc0]
  have hroots : P.roots = q.roots := by
    rw [hP, Polynomial.roots_C_mul _ (inv_ne_zero hc0)]
  have hkey := newton3_eq_ofReal_sum_inv_norm_cube hPray hP0
  rw [hroots, hPc 0, hPc 1, hPc 2, hPc 3] at hkey
  rw [newtonThree_eval, ← Polynomial.coeff_zero_eq_eval_zero, ← hc, ← hkey]
  field_simp
  ring

/-- **The polynomial bound, third rung.** -/
theorem sum_inv_norm_cube_le_newtonThree_div_of_rootsInNegRay {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.eval 0 ≠ 0)
    {T : Finset ℂ} (hT : ∀ y ∈ T, q.eval y = 0) :
    ∑ y ∈ T, (‖y‖⁻¹) ^ 3 ≤ (newtonThree (fun z => q.eval z) / (q.eval 0) ^ 3).re := by
  have hq0 : q ≠ 0 := fun h => h0 (by rw [h]; simp)
  rw [newtonThree_div_eq_ofReal_sum_inv_norm_cube hray h0, Complex.ofReal_re]
  have hsub : T ⊆ q.roots.toFinset := fun y hy =>
    Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hq0, hT y hy⟩)
  calc ∑ y ∈ T, (‖y‖⁻¹) ^ 3
      ≤ ∑ y ∈ q.roots.toFinset, (‖y‖⁻¹) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by positivity
    _ ≤ (q.roots.map fun r => (‖r‖⁻¹) ^ 3).sum :=
        sum_toFinset_le_sum_multiset fun y => by positivity

/-- The normalized third rungs of the approximants converge to that of the limit. -/
theorem tendsto_newtonThree_div_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) (hf0 : f 0 = 1) :
    Tendsto (fun n => newtonThree (fun z => (p n).eval z) / ((p n).eval 0) ^ 3) atTop
      (𝓝 (newtonThree f)) := by
  have hFd : ∀ n, Differentiable ℂ fun z => (p n).eval z := fun n => by fun_prop
  have hloc : TendstoLocallyUniformlyOn (fun n z => (p n).eval z) f atTop (ball (0 : ℂ) 1) :=
    hconv.tendstoLocallyUniformlyOn.mono (subset_univ _)
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hm : ∀ m, Tendsto (fun n => iteratedDeriv m (fun z => (p n).eval z) 0) atTop
      (𝓝 (iteratedDeriv m f 0)) := fun m =>
    (tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball hFd hloc m).tendsto_at hzero
  have hL : Tendsto (fun n => newtonThree (fun z => (p n).eval z)) atTop (𝓝 (newtonThree f)) :=
    (((hm 1).pow 3).sub
        ((((tendsto_const_nhds.mul (hm 0)).mul (hm 1)).mul ((hm 2).div_const 2)))).add
      ((tendsto_const_nhds.mul ((hm 0).pow 2)).mul ((hm 3).div_const 6))
  have h0 : Tendsto (fun n => (p n).eval 0) atTop (𝓝 1) := by
    have h := hm 0
    simp only [iteratedDeriv_zero] at h
    rwa [hf0] at h
  have h := hL.div (h0.pow 3) (by norm_num)
  rwa [one_pow, div_one] at h

/-- **The disc bound, third rung.** -/
theorem sum_inv_norm_cube_add_le_newtonThree_of_negRayLimit {f : ℂ → ℂ} {p : ℕ → Polynomial ℂ}
    (hray : ∀ n, RootsInNegRay (p n))
    (hconv : TendstoLocallyUniformly (fun n z => (p n).eval z) f atTop) (hf0 : f 0 = 1)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y)
    (hsph : ∀ x ∈ S, ∀ z ∈ Metric.sphere x R, f z ≠ 0) :
    ∑ x ∈ S, ((‖x‖ + R)⁻¹) ^ 3 ≤ (newtonThree f).re := by
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  have hpa : ∀ n, AnalyticOnNhd ℂ (fun z => (p n).eval z) Set.univ := fun n =>
    (p n).differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hval : Tendsto (fun n => (p n).eval 0) atTop (𝓝 1) := by
    have h := tendsto_coeff_zero_of_negRayLimit hconv hf0
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp
    (tendsto_newtonThree_div_of_negRayLimit hconv hf0)) ?_
  have hzeros : ∀ x ∈ S, ∀ᶠ n in atTop, ∃ z ∈ Metric.ball x R, (p n).eval z = 0 := by
    intro x hx
    refine Shields.eventually_exists_zero_of_tendstoUniformlyOn hR
      (hfa.mono (Set.subset_univ _)) (fun n => (hpa n).mono (Set.subset_univ _)) (hS x hx)
      (hsph x hx) ?_
    exact (tendstoLocallyUniformly_iff_forall_isCompact.mp hconv) _ (isCompact_sphere x R)
  have hne0 : ∀ᶠ n in atTop, (p n).eval 0 ≠ 0 := hval.eventually_ne one_ne_zero
  filter_upwards [(Filter.eventually_all_finset _).mpr hzeros, hne0] with n hall hn0
  choose! y hy1 hy2 using hall
  have hyinj : ∀ x ∈ S, ∀ x' ∈ S, y x = y x' → x = x' := by
    intro x hx x' hx' hyy
    by_contra hxx
    have h1 : dist x (y x) < R := by
      rw [dist_comm]; exact Metric.mem_ball.mp (hy1 x hx)
    have h2 : dist (y x') x' < R := Metric.mem_ball.mp (hy1 x' hx')
    have := hsep x hx x' hx' hxx
    have hd : dist x x' ≤ dist x (y x) + dist (y x') x' := by
      rw [hyy]; exact dist_triangle _ _ _
    linarith
  have hy0 : ∀ x ∈ S, y x ≠ 0 := by
    intro x hx h
    have hev := hy2 x hx
    rw [h] at hev
    exact hn0 hev
  have hbound : ∀ x ∈ S, ((‖x‖ + R)⁻¹) ^ 3 ≤ (‖y x‖⁻¹) ^ 3 := by
    intro x hx
    have hlt : ‖y x‖ < ‖x‖ + R := by
      have h := Metric.mem_ball.mp (hy1 x hx)
      rw [Complex.dist_eq] at h
      calc ‖y x‖ = ‖x + (y x - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖y x - x‖ := norm_add_le _ _
        _ < ‖x‖ + R := by linarith
    have hpos : (0 : ℝ) < ‖y x‖ := norm_pos_iff.mpr (hy0 x hx)
    have hinv : (‖x‖ + R)⁻¹ ≤ ‖y x‖⁻¹ := inv_anti₀ hpos hlt.le
    have hnn : (0 : ℝ) ≤ (‖x‖ + R)⁻¹ := by positivity
    gcongr
  calc ∑ x ∈ S, ((‖x‖ + R)⁻¹) ^ 3
      ≤ ∑ x ∈ S, (‖y x‖⁻¹) ^ 3 := Finset.sum_le_sum hbound
    _ = ∑ t ∈ S.image y, (‖t‖⁻¹) ^ 3 :=
        (Finset.sum_image (f := fun t : ℂ => (‖t‖⁻¹) ^ 3) hyinj).symm
    _ ≤ (newtonThree (fun z => (p n).eval z) / ((p n).eval 0) ^ 3).re := by
        refine sum_inv_norm_cube_le_newtonThree_div_of_rootsInNegRay (hray n) hn0 ?_
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        exact hy2 x hx

/-- **The third rung of the ladder.**  For a locally uniform limit of polynomials with all zeros
on the closed negative ray, normalized by `f(0) = 1`, every finite set of zeros satisfies
`∑‖xᵢ‖⁻³ ≤ a_1^3 - 3a_0a_1a_2 + 3a_0^2a_3`. -/
theorem sum_inv_norm_cube_le_newtonThree_of_isNegRayLimit {f : ℂ → ℂ} (hf : IsNegRayLimit f)
    (hf0 : f 0 = 1) {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0) :
    ∑ x ∈ S, (‖x‖⁻¹) ^ 3 ≤ (newtonThree f).re := by
  obtain ⟨p, hray, hconv⟩ := hf
  have hfd : Differentiable ℂ f := IsNegRayLimit.differentiable ⟨p, hray, hconv⟩
  have hfa : AnalyticOnNhd ℂ f Set.univ := hfd.differentiableOn.analyticOnNhd isOpen_univ
  have hxne : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h
    have hz := hS x hx
    rw [h, hf0] at hz
    exact one_ne_zero hz
  have hxpos : ∀ x ∈ S, (0 : ℝ) < ‖x‖ := fun x hx => norm_pos_iff.mpr (hxne x hx)
  have hiso : ∀ x ∈ S, ∃ δ > 0, ∀ z, dist z x < δ → z ≠ x → f z ≠ 0 := by
    intro x _
    rcases (hfa x (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hzero | hisoz
    · exfalso
      have := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ x) hzero (Set.mem_univ (0 : ℂ))
      rw [hf0] at this
      exact one_ne_zero this
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hisoz
      obtain ⟨δ, hδ, hδne⟩ := hisoz
      exact ⟨δ, hδ, fun z hz hzx => hδne hz (by simpa using hzx)⟩
  choose! δ hδpos hδne using hiso
  set C : ℝ := ∑ x ∈ S, 3 * (‖x‖⁻¹) ^ 4 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun x _ => by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0), R < c := by
    intro c hc
    filter_upwards [_root_.Ioo_mem_nhdsGT hc] with R hR using hR.2
  have hgood : ∀ᶠ R in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 < R ∧ R * C ≤ ε) ∧ (∀ x ∈ S, R < δ x) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * R ≤ dist x y := by
    refine Filter.Eventually.and (Filter.Eventually.and self_mem_nhdsWithin ?_)
      (Filter.Eventually.and ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin, hsmall (ε / (C + 1)) (by positivity)] with R hR0 hRc
      have hR0' : (0 : ℝ) < R := hR0
      have hC1 : (0 : ℝ) < C + 1 := by linarith
      rw [lt_div_iff₀ hC1] at hRc
      nlinarith [hR0', hRc]
    · exact (Filter.eventually_all_finset _).mpr fun x hx => hsmall (δ x) (hδpos x hx)
    · refine (Filter.eventually_all_finset _).mpr fun x _ => ?_
      refine (Filter.eventually_all_finset _).mpr fun y _ => ?_
      by_cases hxy : x = y
      · exact Filter.Eventually.of_forall fun R hne => absurd hxy hne
      · have hd : (0 : ℝ) < dist x y / 2 := by
          have := dist_pos.mpr hxy
          linarith
        filter_upwards [hsmall (dist x y / 2) hd] with R hR _
        linarith
  obtain ⟨R, ⟨⟨hR0, hRC⟩, hRδ, hsep⟩⟩ := hgood.exists
  have hsph : ∀ x ∈ S, ∀ z ∈ Metric.sphere x R, f z ≠ 0 := by
    intro x hx z hz
    rw [Metric.mem_sphere] at hz
    refine hδne x hx z (by rw [hz]; exact hRδ x hx) ?_
    intro hzx
    rw [hzx, dist_self] at hz
    exact hR0.ne hz
  have hmain := sum_inv_norm_cube_add_le_newtonThree_of_negRayLimit hray hconv hf0 hS hR0 hsep hsph
  have hshift : ∑ x ∈ S, (‖x‖⁻¹) ^ 3 ≤ (∑ x ∈ S, ((‖x‖ + R)⁻¹) ^ 3) + R * C := by
    rw [hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have ha : (0 : ℝ) < ‖x‖ := hxpos x hx
    have hb : (0 : ℝ) < ‖x‖ + R := by linarith
    rw [← sub_nonneg]
    have hexp : ((‖x‖ + R)⁻¹) ^ 3 + R * (3 * (‖x‖⁻¹) ^ 4) - (‖x‖⁻¹) ^ 3
        = (6 * R ^ 2 * ‖x‖ ^ 2 + 8 * R ^ 3 * ‖x‖ + 3 * R ^ 4) / (‖x‖ ^ 4 * (‖x‖ + R) ^ 3) := by
      field_simp
      ring
    rw [hexp]
    positivity
  linarith

/-- **The third rung in the symbol's own coefficients.** -/
theorem sum_inv_norm_cube_le_coeff_of_isNegRayLimit {d : ℕ → ℝ} {f : ℂ → ℂ}
    (hd : IsCoeffOf d f) (h0 : d 0 = 1) (hf : IsNegRayLimit f)
    {S : Finset ℂ} (hS : ∀ x ∈ S, f x = 0) :
    ∑ x ∈ S, (‖x‖⁻¹) ^ 3 ≤ d 1 ^ 3 - 3 * d 0 * d 1 * d 2 + 3 * d 0 ^ 2 * d 3 := by
  have hf0 : f 0 = 1 := by rw [hd.eval_zero, h0, Complex.ofReal_one]
  have hval : newtonThree f = ((d 1 ^ 3 - 3 * d 0 * d 1 * d 2 + 3 * d 0 ^ 2 * d 3 : ℝ) : ℂ) := by
    rw [newtonThree, hd.iteratedDeriv_zero 0, hd.iteratedDeriv_zero 1, hd.iteratedDeriv_zero 2,
      hd.iteratedDeriv_zero 3]
    norm_num [Nat.factorial]
  have h := sum_inv_norm_cube_le_newtonThree_of_isNegRayLimit hf hf0 hS
  rwa [hval, Complex.ofReal_re] at h

/-! ### Non-vacuity: the inequality is attained

`exp(\gamma z)` is a Pólya-frequency symbol for every `\gamma \ge 0` (`isPF_expCoeff`) and its
Laguerre expression is `0`, so the bound cannot be strengthened to a strict inequality. -/

theorem laguerre_expCoeff_eq_zero (γ : ℝ) :
    (γ ^ 1 / (Nat.factorial 1 : ℝ)) ^ 2
      - 2 * (γ ^ 0 / (Nat.factorial 0 : ℝ)) * (γ ^ 2 / (Nat.factorial 2 : ℝ)) = 0 := by
  norm_num [Nat.factorial]
  ring

/-! ### Every rung, at the polynomial level

The second and third rungs are built above one at a time, because their analytic halves are.
Their *polynomial* halves are one statement at every `k`: the `k`-th Newton power sum of the Edrei
parameters of a normalized negative-ray polynomial is `∑‖r‖⁻ᵏ` over its zeros, and Newton's
identities express it in the coefficients.  `Shields.psum_eq_mul_esymm_sub_sum` is the multiset
form of those identities and `Shields.coeff_prod_one_add_C_mul_X` is the normalized Vieta that
turns the elementary symmetric functions into the coefficients. -/

/-- The `k`-th power sum of the Edrei parameters of a negative-ray polynomial is a nonnegative
real, namely `∑‖r‖⁻ᵏ` over the zeros with multiplicity. -/
theorem psum_neg_inv_roots_eq_ofReal {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1) (k : ℕ) :
    Shields.psum (q.roots.map fun r => -r⁻¹) k
      = (((q.roots.map fun r => (‖r‖⁻¹) ^ k).sum : ℝ) : ℂ) := by
  have hne : ∀ r ∈ q.roots, r ≠ 0 := by
    intro r hr hr0
    have hev : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    rw [hr0, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hev
    exact one_ne_zero hev
  have hstep : ∀ r ∈ q.roots, (-r⁻¹) ^ k = ((((‖r‖⁻¹) ^ k : ℝ)) : ℂ) := by
    intro r hr
    rw [neg_inv_eq_inv_norm_of_mem_negRay (hray r (Polynomial.isRoot_of_mem_roots hr)) (hne r hr)]
    push_cast
    ring
  rw [Shields.psum, Multiset.map_map]
  calc (q.roots.map fun r => (-r⁻¹) ^ k).sum
      = (q.roots.map fun r => ((((‖r‖⁻¹) ^ k : ℝ)) : ℂ)).sum := by
        rw [Multiset.map_congr rfl hstep]
    _ = (((q.roots.map fun r => ((‖r‖⁻¹) ^ k : ℝ)).sum : ℝ) : ℂ) := by
        rw [show (q.roots.map fun r => ((((‖r‖⁻¹) ^ k : ℝ)) : ℂ))
          = (q.roots.map fun r => ((‖r‖⁻¹) ^ k : ℝ)).map (fun t : ℝ => (t : ℂ)) by
            rw [Multiset.map_map]; rfl]
        exact sum_map_ofReal _

/-- **The coefficients are the elementary symmetric functions of the Edrei parameters.**
Normalized Vieta, at every index and with no reference to the degree. -/
theorem esymm_neg_inv_roots_eq_coeff {q : Polynomial ℂ} (h0 : q.coeff 0 = 1) (j : ℕ) :
    (q.roots.map fun r => -r⁻¹).esymm j = q.coeff j := by
  conv_rhs => rw [eq_prod_one_add_roots_of_splits (IsAlgClosed.splits q) h0]
  exact (Shields.coeff_prod_one_add_C_mul_X _ j).symm

/-- **Every rung, at the polynomial level.**  For a normalized negative-ray polynomial the `k`-th
power sum of the Edrei parameters is `∑‖r‖⁻ᵏ` over the zeros
(`psum_neg_inv_roots_eq_ofReal`) and the coefficients are their elementary symmetric functions
(`esymm_neg_inv_roots_eq_coeff`), so `Shields.psum_eq_mul_esymm_sub_sum` expresses `∑‖r‖⁻ᵏ` in the
coefficients at every `k > 0`.  The second and third rungs of this module are its `k = 2` and
`k = 3` cases with the recursion unwound; what those two carry beyond it is the analytic half,
which is proved one `k` at a time. -/
theorem sum_inv_norm_pow_eq_psum_of_rootsInNegRay {q : Polynomial ℂ}
    (hray : RootsInNegRay q) (h0 : q.coeff 0 = 1) (k : ℕ) :
    (((q.roots.map fun r => (‖r‖⁻¹) ^ k).sum : ℝ) : ℂ)
      = Shields.psum ((q.roots.map fun r => -r⁻¹)) k :=
  (psum_neg_inv_roots_eq_ofReal hray h0 k).symm

/-- **The subset bound at every rung.**  A finite set of zeros contributes at most the full power
sum, every term being nonnegative.  This needs nothing about where the zeros are. -/
theorem sum_inv_norm_pow_le_multiset_sum {q : Polynomial ℂ} (hq0 : q ≠ 0)
    {T : Finset ℂ} (hT : ∀ y ∈ T, q.eval y = 0) (k : ℕ) :
    ∑ y ∈ T, (‖y‖⁻¹) ^ k ≤ (q.roots.map fun r => (‖r‖⁻¹) ^ k).sum := by
  have hsub : T ⊆ q.roots.toFinset := fun y hy =>
    Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hq0, hT y hy⟩)
  calc ∑ y ∈ T, (‖y‖⁻¹) ^ k
      ≤ ∑ y ∈ q.roots.toFinset, (‖y‖⁻¹) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by positivity
    _ ≤ (q.roots.map fun r => (‖r‖⁻¹) ^ k).sum :=
        sum_toFinset_le_sum_multiset fun y => by positivity

/-! ### The obstruction: total positivity alone cannot decide the sign

The reciprocal sequence of Aissen--Schoenberg--Whitney's Lemma 1 preserves total positivity and
the normalization and negates the Laguerre expression, so nothing invariant under it can prove
the target. -/

theorem invCoeff_two {d : ℕ → ℝ} (hd0 : d 0 = 1) : invCoeff d 2 = d 1 ^ 2 - d 2 := by
  have h := convCoeff_invCoeff hd0 2
  rw [Shields.convCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [invCoeff_zero hd0, invCoeff_one hd0] at h
  simp only [hd0] at h
  norm_num at h
  nlinarith [h]

/-- **The reciprocal involution negates the Laguerre expression.**  With
`h_n = (-1)^n (1/D)_n` the coefficients of `1/D(-z)`, the Laguerre expression of `h` is the
negative of that of `d`. -/
theorem laguerre_recipSeq {d : ℕ → ℝ} (hd0 : d 0 = 1) :
    recipSeq d 1 ^ 2 - 2 * recipSeq d 0 * recipSeq d 2
      = -(d 1 ^ 2 - 2 * d 0 * d 2) := by
  rw [recipSeq_zero hd0, recipSeq, recipSeq, invCoeff_one hd0, invCoeff_two hd0, hd0]
  norm_num
  ring

/-- **From total positivity and normalization alone the target would force equality.**  Both `d`
and its reciprocal are totally positive and normalized, and the two Laguerre expressions are
negatives of each other, so a universal inequality pins both to zero. -/
theorem laguerre_eq_of_forall_isPF
    (H : ∀ e : ℕ → ℝ, IsPF e → e 0 = 1 → 2 * e 0 * e 2 ≤ e 1 ^ 2)
    {d : ℕ → ℝ} (hd : IsPF d) (h0 : d 0 = 1) : 2 * d 0 * d 2 = d 1 ^ 2 := by
  have h1 := H d hd h0
  have h2 := H (recipSeq d) (isPF_recipSeq hd h0) (recipSeq_zero h0)
  have hneg := laguerre_recipSeq h0
  linarith

theorem invCoeff_three {d : ℕ → ℝ} (hd0 : d 0 = 1) :
    invCoeff d 3 = -d 1 ^ 3 + 2 * d 1 * d 2 - d 3 := by
  have h := convCoeff_invCoeff hd0 3
  rw [Shields.convCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ] at h
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [invCoeff_zero hd0, invCoeff_one hd0, invCoeff_two hd0] at h
  simp only [hd0] at h
  norm_num at h
  nlinarith [h]

/-- **The reciprocal involution fixes the third rung**, where it negates the second
(`laguerre_recipSeq`).  So the obstruction of this module is parity-selective: it closes the even
rungs to any argument from total positivity and normalization alone, and says nothing about the
odd ones. -/
theorem newton3_recipSeq {d : ℕ → ℝ} (hd0 : d 0 = 1) :
    recipSeq d 1 ^ 3 - 3 * recipSeq d 0 * recipSeq d 1 * recipSeq d 2
        + 3 * recipSeq d 0 ^ 2 * recipSeq d 3
      = d 1 ^ 3 - 3 * d 0 * d 1 * d 2 + 3 * d 0 ^ 2 * d 3 := by
  rw [recipSeq_zero hd0, recipSeq, recipSeq, recipSeq, invCoeff_one hd0, invCoeff_two hd0,
    invCoeff_three hd0, hd0]
  norm_num
  ring

/-- **The parity split, exhibited on one symbol.**  The geometric symbol is totally positive and
normalized, its second rung is negative and its third is positive --- so no argument from total
positivity alone can give the second, while nothing here stands against the third. -/
theorem newton_parity_geometric {d : ℕ → ℝ} (hd : ∀ n, d n = 1) :
    d 1 ^ 2 - 2 * d 0 * d 2 < 0 ∧
      0 < d 1 ^ 3 - 3 * d 0 * d 1 * d 2 + 3 * d 0 ^ 2 * d 3 := by
  simp only [hd]
  norm_num

/-- **Total positivity and normalization do not imply the Laguerre inequality**: the geometric
symbol `1/(1-z)` is totally positive with `a_0 = a_1 = a_2 = 1`, and `1 < 2`. -/
theorem not_forall_laguerre_of_isPF :
    ¬ ∀ e : ℕ → ℝ, IsPF e → e 0 = 1 → 2 * e 0 * e 2 ≤ e 1 ^ 2 := by
  intro H
  have h := H (fun t => (1 : ℝ) ^ t) (isPF_geometric (y := (1 : ℝ)) zero_le_one) (by norm_num)
  norm_num at h

/-! ### Axiom footprint -/

section AxiomCheck

/-- info: 'EdreiClass.laguerre_eq_ofReal_sum_inv_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_eq_ofReal_sum_inv_norm_sq

/-- info: 'EdreiClass.sum_inv_norm_sq_le_laguerre_of_rootsInNegRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_sq_le_laguerre_of_rootsInNegRay

/-- info: 'EdreiClass.laguerreAtZero_mem_nonnegRay_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerreAtZero_mem_nonnegRay_of_isNegRayLimit

/-- info: 'EdreiClass.laguerre_nonneg_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_nonneg_of_isNegRayLimit

/-- info: 'EdreiClass.laguerre_nonneg_of_isFinitePFPolyLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_nonneg_of_isFinitePFPolyLimit

/-- info: 'EdreiClass.sum_inv_norm_sq_le_laguerre_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_sq_le_laguerre_of_isNegRayLimit

/-- info: 'EdreiClass.sum_inv_norm_sq_le_coeff_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_sq_le_coeff_of_isNegRayLimit

/--
info: 'EdreiClass.sum_inv_norm_cube_le_newtonThree_of_isNegRayLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_inv_norm_cube_le_newtonThree_of_isNegRayLimit

/-- info: 'EdreiClass.sum_inv_norm_cube_le_coeff_of_isNegRayLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_inv_norm_cube_le_coeff_of_isNegRayLimit

/-- info: 'EdreiClass.psum_neg_inv_roots_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms psum_neg_inv_roots_eq_ofReal

/-- info: 'EdreiClass.esymm_neg_inv_roots_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms esymm_neg_inv_roots_eq_coeff

/-- info: 'EdreiClass.newton3_recipSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newton3_recipSeq

/-- info: 'EdreiClass.laguerre_recipSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_recipSeq

/-- info: 'EdreiClass.not_forall_laguerre_of_isPF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_forall_laguerre_of_isPF

end AxiomCheck

end EdreiClass
