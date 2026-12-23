/-
# Bessel and neutral models

Formalizes the closed-form specializations of
`../shields-2026-exterior-sinc-hierarchies.tex`, §11 «Bessel and neutral
models» (`sec:0f1`):

* `cor:0f1-hierarchy` — for `φ_a = {}_0F_1(;a;·)` the ODE `t φ'' + a φ' + φ = 0`
  reduces the edge constants at a critical point (`φ'(τ)=0`, `φ(τ)=m`):
  `φ''(τ) = -m/τ`, `τ φ'''(τ) = -(a+1) φ''(τ)`, hence
  `𝒞_{a,r} = (π²/2) p² (-m) τ` and `β_{a,1} = (2-a)/3`.
* `cor:neutral-staircase-global` — for `f = cos(2√t)` (the `a = 1/2` neutral
  case): the critical radii `ϖ_j = (2j-1)π/2`, the endpoint `p_r = 1/2`, the
  scale `𝒞_r = π² ϖ_r²/8`, and the confluent shift
  `β^{neu}_r = 2r - 3/2 - (2r-1) H_{2r-2}`.

The neutral radii carry the paper's `ϖ`, not `a`: in this module `a` is the
`{}_0F_1` parameter of the ODE above.

The genuinely analytic inputs (the ODE relations, the value `f(τ)=m`) enter as
explicit hypotheses; every constant identity built on them is proved by real
algebra and the harmonic identity of `HarmonicSum`.  Sorry-free and axiom-clean.
-/
import ExtSinc.CriticalConstants
import ExtSinc.HarmonicSum

open scoped BigOperators

namespace ExtSinc

/-! ### `{}_0F_1` / Bessel reductions from the ODE `t φ'' + a φ' + φ = 0`
(§11 `cor:0f1-hierarchy`) -/

/-- **Paper §11 `cor:0f1-hierarchy`.**  At a critical point (`φ'(τ)=0`, `φ(τ)=m`)
the `{}_0F_1` ODE `τ φ''(τ) + a·0 + m = 0` gives `φ''(τ) = -m/τ`. -/
theorem bessel_f2_of_ODE (tau m f2 : ℝ) (htau : tau ≠ 0) (hODE : tau * f2 + m = 0) :
    f2 = -m / tau := by
  rw [eq_div_iff htau]; linear_combination hODE

/-- **Paper §11 `cor:0f1-hierarchy`.**  Differentiating the ODE and evaluating at
the critical point (`φ'(τ)=0`), `φ''(τ) + τ φ'''(τ) + a φ''(τ) = 0`, gives
`τ φ'''(τ) = -(a+1) φ''(τ)`. -/
theorem bessel_f3_of_ODE (tau a f2 f3 : ℝ) (hODE' : f2 + tau * f3 + a * f2 = 0) :
    tau * f3 = -(a + 1) * f2 := by linear_combination hODE'

/-- **Paper §11 `cor:0f1-hierarchy`.**  With `φ''(τ) = -m/τ` the edge scale
`𝒞_{a,r} = (π²/2) p² φ''(τ) τ²` collapses to `(π²/2) p² (-m) τ`. -/
theorem scaleConst_bessel (pc tau m : ℝ) (htau : tau ≠ 0) :
    scaleConst pc tau (-m / tau) = Real.pi ^ 2 / 2 * pc ^ 2 * (-m) * tau := by
  unfold scaleConst
  field_simp

/-- **Paper §11 `cor:0f1-hierarchy`.**  With `τ φ'''(τ) = -(a+1) φ''(τ)` the
first-rank shift `β = 1 + τ φ'''(τ)/(3 φ''(τ))` collapses to `(2-a)/3`. -/
theorem beta1_bessel (tau a f2 f3 : ℝ) (hf2 : f2 ≠ 0)
    (hf3 : tau * f3 = -(a + 1) * f2) :
    betaPure tau f2 f3 = (2 - a) / 3 := by
  unfold betaPure
  field_simp
  linear_combination hf3

/-! ### Neutral cosine model `f = cos(2√t)` (§11 `cor:neutral-staircase-global`) -/

/-- Paper §11 `cor:neutral-staircase-global` — the critical-circle radii
`ϖ_j = (2j-1)π/2`, so `τ_j = ϖ_j²`. -/
noncomputable def neutralA (r : ℕ) : ℝ := (2 * (r : ℝ) - 1) * Real.pi / 2

/-- **Paper §11 `cor:neutral-staircase-global`.**  The critical-point gaps
factor as `τ_s − τ_r = ϖ_s² − ϖ_r² = π² (s−r)(s+r−1)` — the geometric input to the
harmonic reduction of the confluent shift. -/
theorem neutralA_sq_sub (r s : ℕ) :
    neutralA s ^ 2 - neutralA r ^ 2
      = Real.pi ^ 2 * ((s : ℝ) - (r : ℝ)) * ((s : ℝ) + (r : ℝ) - 1) := by
  unfold neutralA
  ring

/-- **Paper §11 `cor:neutral-staircase-global`.**  The neutral edge scale is
`𝒞_r = π² ϖ_r²/8`.  (With `p_r = 1/2`, `m = −1`, `φ''(τ_r) = 1/ϖ_r²`, the general
`𝒞 = (π²/2) p² φ''(τ) τ²` gives `𝒞_r = π² ϖ_r²/8`.) -/
theorem neutral_scaleConst (r : ℕ) (_htau : neutralA r ^ 2 ≠ 0) :
    scaleConst (1 / 2) (neutralA r ^ 2) (1 / neutralA r ^ 2)
      = Real.pi ^ 2 * neutralA r ^ 2 / 8 := by
  unfold scaleConst
  field_simp
  ring

/-- **Paper §11 `cor:neutral-staircase-global`, `eq:neutral-staircase-beta`.**
The confluent shift of the neutral model is `β^{neu}_r = 2r − 3/2 − (2r−1) H_{2r−2}`.

Assembled from the staircase shift `eq:staircase-beta` at `k = 2r−1`, `τ = ϖ_r²`:
the cubic term is `τ φ'''/(3 φ'') = −1/2` (encoded by `hf3`, the neutral
differentiated ODE `τ φ''' = −(3/2) φ''`), and the inner-pole sum is
`2 ∑_{s=1}^{r-1} 1/(τ_s − τ_r) = 2 (1/π²) ∑_{s=1}^{r-1} 1/((s−r)(s+r−1))`
by `neutralA_sq_sub`, which `neutralPFSum_eq` evaluates to `−H_{2r−2}/(2r−1)`. -/
theorem neutral_beta (r : ℕ) (hr : 1 ≤ r) (f2 f3 : ℝ) (hf2 : f2 ≠ 0)
    (hf3 : neutralA r ^ 2 * f3 = -(3 / 2) * f2) :
    betaStaircase (2 * r - 1) (neutralA r ^ 2) f2 f3
        (2 * (1 / Real.pi ^ 2) * neutralPFSum (r - 1))
      = 2 * (r : ℝ) - 3 / 2 - (2 * (r : ℝ) - 1) * (harmonic (2 * r - 2) : ℝ) := by
  unfold betaStaircase
  rw [hf3, neutralPFSum_eq]
  have hn1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have h2r2 : 2 * (r - 1) = 2 * r - 2 := by omega
  have hk : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  -- Normalize the `neutralPFSum` denominator `2·↑(r-1)+1` to `2↑r-1` so that
  -- `field_simp` can discharge it against `h2r1`.
  have hden : (2 * ((r - 1 : ℕ) : ℝ) + 1) = 2 * (r : ℝ) - 1 := by rw [hn1]; ring
  rw [h2r2, hden, hk]
  have h2r1 : (2 * (r : ℝ) - 1) ≠ 0 := by
    have hR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
    exact this.ne'
  unfold neutralA
  field_simp [Real.pi_ne_zero]
  ring

end ExtSinc
