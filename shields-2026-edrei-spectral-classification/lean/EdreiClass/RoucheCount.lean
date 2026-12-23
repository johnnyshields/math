/-
# Integrality of the counting integral, and Rouché in general position

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite
bands and two sinc edges» (`sec:bands`, `thm:two-sinc`, `eq:root-upper`), whose zero
localization applies Rouché's theorem on a circle about each lattice point, comparing
the principal term against the additive remainder.

`ZeroCounting.lean` builds the argument principle for a function already presented in
factored form, and its `rouche` carries two hypotheses the module does not discharge:
that the counting integral of every member `f + t·g` of the deformation equals `2πi`
times an integer, and that the family's integrand is jointly continuous on all of
`ℝ × ℂ`.  The first is supplied there only in special position; the second is worse
than special, and `not_continuous_uncurry_logDeriv_deformation` below exhibits a
standard Rouché instance where it is false.  This module removes both.

What is proved:

* **A nonvanishing loop winds an integer number of times.**  For a differentiable
  `γ : ℝ → ℂ` with continuous derivative, never zero, and `γ b = γ a`, the integral
  `∫_a^b γ'/γ` lies in `2πi·ℤ`.  The primitive `φ(θ) = ∫_a^θ γ'/γ` is a continuous
  logarithm of `γ` along the path: `γ·e^{-φ}` has vanishing derivative, so it is
  constant, and closing the loop forces `e^{-φ(b)} = 1`.  No contour integration and
  no argument principle enter.
* **The counting integral of an analytic zero-free function is `2πi` times an
  integer.**  Pulling the circle integral back to the parameter turns it into the
  previous statement for the loop `θ ↦ h(c + Re^{iθ})`.  The hypotheses are analyticity
  and non-vanishing *on the circle alone*; nothing is assumed inside.
* **Rouché's theorem in general position.**  With `f`, `g` analytic on the circle and
  `‖g‖ < ‖f‖` there, the counting integrals of `f` and `f + g` agree.  The integer
  count of the deformation is now produced rather than assumed, and the joint
  continuity is established on the circle, where the deformed denominators are
  nonzero, instead of on all of `ℝ × ℂ`, where they are not.
* **Rouché in counting form.**  Combined with `argumentPrinciple`, a comparison
  function in factored form transfers its root count to the perturbation: the counting
  integral of `f + g` is `2πi` times the number of roots of `f` inside the circle.

Mathlib has no argument principle, no winding number and no Rouché.  What it does carry
is everything the textbook proof consumes: `hasDerivAt_circleMap` and
`periodic_circleMap` for the pull-back, `intervalIntegral.integral_hasDerivAt_right` for
the primitive, `constant_of_has_deriv_right_zero` for the constancy, and
`Complex.exp_eq_one_iff` for the integrality.

Sorry-free.
-/
import Mathlib
import EdreiClass.ZeroCounting

open Filter Topology Set

namespace EdreiClass

/-! ## A nonvanishing loop winds an integer number of times -/

/-- **The winding integral of a closed nonvanishing loop is `2πi` times an integer.**
If `γ : ℝ → ℂ` is differentiable with continuous derivative `γ'`, never vanishes, and
returns to its starting value at `b`, then
\[
  \int_a^b \frac{\gamma'}{\gamma} \in 2\pi i\,\mathbb{Z}.
\]

The primitive `φ(θ) = ∫_a^θ γ'/γ` is a continuous logarithm of `γ` along the path:
`(γ·e^{-φ})' = γ'e^{-φ} - γ(γ'/γ)e^{-φ} = 0`, so `γ = γ(a)·e^{φ}`, and `γ b = γ a`
with `γ a ≠ 0` forces `e^{φ(b)} = 1`. -/
theorem exists_int_intervalIntegral_logDeriv {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hd : ∀ s : ℝ, HasDerivAt γ (γ' s) s) (hne : ∀ s : ℝ, γ s ≠ 0) (hc : Continuous γ')
    (hab : a ≤ b) (hloop : γ b = γ a) :
    ∃ k : ℤ, (∫ s in a..b, γ' s / γ s) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have huc : Continuous fun s : ℝ => γ' s / γ s := hc.div hγc hne
  obtain ⟨φ, hφa, hφb, hφd⟩ :
      ∃ φ : ℝ → ℂ, φ a = 0 ∧ φ b = (∫ s in a..b, γ' s / γ s) ∧
        ∀ θ : ℝ, HasDerivAt φ (γ' θ / γ θ) θ := by
    refine ⟨fun θ => ∫ s in a..θ, γ' s / γ s, by simp, rfl, fun θ => ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right (huc.intervalIntegrable _ _)
      (huc.stronglyMeasurableAtFilter _ _) huc.continuousAt
  -- `γ·e^{-φ}` has vanishing derivative
  have hψd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => γ θ * Complex.exp (-φ θ)) 0 θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (-φ θ))
        (Complex.exp (-φ θ) * -(γ' θ / γ θ)) θ := ((hφd θ).neg).cexp
    have h2 := (hd θ).mul h1
    have hγ0 : γ θ ≠ 0 := hne θ
    have hz : γ' θ * Complex.exp (-φ θ)
        + γ θ * (Complex.exp (-φ θ) * -(γ' θ / γ θ)) = 0 := by
      field_simp
      ring
    rwa [hz] at h2
  have hψc : Continuous fun θ : ℝ => γ θ * Complex.exp (-φ θ) :=
    continuous_iff_continuousAt.mpr fun θ => (hψd θ).continuousAt
  have hconst : ∀ x ∈ Icc a b, (fun θ : ℝ => γ θ * Complex.exp (-φ θ)) x
      = (fun θ : ℝ => γ θ * Complex.exp (-φ θ)) a :=
    constant_of_has_deriv_right_zero hψc.continuousOn fun x _ => (hψd x).hasDerivWithinAt
  have hb : γ b * Complex.exp (-φ b) = γ a * Complex.exp (-φ a) :=
    hconst b (right_mem_Icc.mpr hab)
  -- closing the loop forces the exponential back to `1`
  have hexp : Complex.exp (-φ b) = 1 := by
    refine mul_left_cancel₀ (hne a) ?_
    rw [mul_one, ← hloop]
    calc γ b * Complex.exp (-φ b) = γ a * Complex.exp (-φ a) := hb
      _ = γ b := by rw [hφa, neg_zero, Complex.exp_zero, mul_one, hloop]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨-n, ?_⟩
  rw [← hφb]
  push_cast
  linear_combination -hn

/-! ## The counting integral of an analytic zero-free function -/

/-- **`hcount` in general position.**  If `h` is analytic and nowhere zero at every
point of the circle `|z - c| = |R|`, then
\[
  \oint_{|z-c|=|R|}\frac{h'}{h} = 2\pi i\,k
\]
for some integer `k`.  Nothing is assumed about `h` inside the circle, and `h` need not
be presented in factored form: the pull-back `θ ↦ h(c + Re^{iθ})` is a closed loop
avoiding the origin, and `exists_int_intervalIntegral_logDeriv` applies.

Applied to each member `f + t·g` of the deformation, this is what
`ZeroCounting.count_eq_of_continuous`'s `hcount` asserts, so that hypothesis is now
produced rather than assumed. -/
theorem exists_int_circleIntegral_logDeriv {c : ℂ} {R : ℝ} (h : ℂ → ℂ)
    (hA : ∀ z ∈ Metric.sphere c |R|, AnalyticAt ℂ h z)
    (hne : ∀ z ∈ Metric.sphere c |R|, h z ≠ 0) :
    ∃ k : ℤ, (∮ z in C(c, R), deriv h z / h z) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  have hmem : ∀ s : ℝ, circleMap c R s ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R
  have hγd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => h (circleMap c R s))
      (circleMap 0 R s * Complex.I * deriv h (circleMap c R s)) s := by
    intro s
    have h1 : HasDerivAt h (deriv h (circleMap c R s)) (circleMap c R s) :=
      ((hA _ (hmem s)).differentiableAt).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul] using h1.scomp s (hasDerivAt_circleMap c R s)
  have hdc : Continuous fun s : ℝ => deriv h (circleMap c R s) :=
    continuous_iff_continuousAt.mpr fun s => by
      simpa [Function.comp_def] using
        ((hA _ (hmem s)).deriv.continuousAt).comp (continuous_circleMap c R).continuousAt
  have hloop : h (circleMap c R (2 * Real.pi)) = h (circleMap c R 0) := by
    congr 1
    simpa using periodic_circleMap c R 0
  obtain ⟨k, hk⟩ := exists_int_intervalIntegral_logDeriv hγd (fun s => hne _ (hmem s))
    (((continuous_circleMap 0 R).mul continuous_const).mul hdc) Real.two_pi_pos.le hloop
  refine ⟨k, ?_⟩
  rw [← hk]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, mul_div_assoc]

/-- Non-vacuity, and the normalization: for `h(z) = z - c` the counting integral is
exactly one turn, so the integer produced by `exists_int_circleIntegral_logDeriv` is
`1` in the smallest instance. -/
theorem circleIntegral_logDeriv_sub_center {c : ℂ} {R : ℝ} (hR : R ≠ 0) :
    (∮ z in C(c, R), deriv (fun w => w - c) z / (z - c))
      = ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hd : ∀ z : ℂ, deriv (fun w : ℂ => w - c) z = 1 := fun z => by simp
  simp only [hd, one_div]
  rw [circleIntegral.integral_sub_center_inv c hR]
  push_cast
  ring

/-! ## Rouché without a count hypothesis

`ZeroCounting.rouche` asks for joint continuity of `(t, z) ↦ (f + t g)'/(f + t g)` on
all of `ℝ × ℂ`, which the deformation does not have: the denominator vanishes inside
the circle, which is the whole point of the theorem.  What the circle integral consumes
is continuity of `(t, θ) ↦ (f + t g)'(c + Re^{iθ})/(f + t g)(c + Re^{iθ})`, and there
the denominator is nonzero by `add_smul_ne_zero_of_norm_lt`. -/

/-- **The count moves continuously, tested on the circle only.**  The variant of
`continuous_circleIntegral_param` whose hypothesis is joint continuity of the integrand
along the circle rather than on all of `ℝ × ℂ`. -/
theorem continuous_circleIntegral_param_of_circleMap {c : ℂ} {R : ℝ} (F : ℝ → ℂ → ℂ)
    (hF : Continuous fun p : ℝ × ℝ => F p.1 (circleMap c R p.2)) :
    Continuous fun t : ℝ => ∮ z in C(c, R), F t z := by
  simp only [circleIntegral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h1 : Continuous fun p : ℝ × ℝ => deriv (circleMap c R) p.2 := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).comp continuous_snd).mul continuous_const
  exact h1.smul hF

/-- **Rouché's theorem.**  If `f` and `g` are analytic at every point of the circle
`|z - c| = |R|` and `‖g‖ < ‖f‖` there, the counting integrals of `f` and of `f + g`
agree.

Both hypotheses of `ZeroCounting.rouche` are discharged here: the integer count of the
deformation `f + t·g` comes from `exists_int_circleIntegral_logDeriv`, and its
continuity in `t` from `continuous_circleIntegral_param_of_circleMap`.  The parameter is
clamped to `[0,1]` before the family is formed, so the deformed denominator is nonzero
for *every* real `t` and the parametric integral is continuous on all of `ℝ`; on `[0,1]`
the clamp is the identity, which is where `count_eq_of_continuous` reads it. -/
theorem rouche_of_norm_lt {c : ℂ} {R : ℝ} (f g : ℂ → ℂ)
    (hf : ∀ z ∈ Metric.sphere c |R|, AnalyticAt ℂ f z)
    (hg : ∀ z ∈ Metric.sphere c |R|, AnalyticAt ℂ g z)
    (hlt : ∀ z ∈ Metric.sphere c |R|, ‖g z‖ < ‖f z‖) :
    (∮ z in C(c, R), deriv f z / f z)
      = (∮ z in C(c, R), deriv (fun w => f w + g w) z / (f z + g z)) := by
  classical
  have hmem : ∀ s : ℝ, circleMap c R s ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R
  have hcomp : ∀ F : ℂ → ℂ, (∀ z ∈ Metric.sphere c |R|, ContinuousAt F z) →
      Continuous fun θ : ℝ => F (circleMap c R θ) := by
    intro F hF
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    simpa [Function.comp_def] using (hF _ (hmem θ)).comp (continuous_circleMap c R).continuousAt
  have hfc := hcomp f fun z hz => (hf z hz).continuousAt
  have hgc := hcomp g fun z hz => (hg z hz).continuousAt
  have hdf := hcomp (deriv f) fun z hz => (hf z hz).deriv.continuousAt
  have hdg := hcomp (deriv g) fun z hz => (hg z hz).deriv.continuousAt
  -- the clamp keeps the parameter inside `[0,1]` for every real `t`
  have hτmem : ∀ t : ℝ, max 0 (min 1 t) ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτid : ∀ t ∈ Set.Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hτc : Continuous fun t : ℝ => max 0 (min 1 t) := by fun_prop
  -- integrality along the clamped family
  have key : ∀ t : ℝ, ∃ k : ℤ,
      (∮ z in C(c, R), deriv (fun w => f w + ((max 0 (min 1 t) : ℝ) : ℂ) * g w) z
          / (f z + ((max 0 (min 1 t) : ℝ) : ℂ) * g z))
        = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro t
    exact exists_int_circleIntegral_logDeriv
      (fun w => f w + ((max 0 (min 1 t) : ℝ) : ℂ) * g w)
      (fun z hz => (hf z hz).add (analyticAt_const.mul (hg z hz)))
      fun z hz => add_smul_ne_zero_of_norm_lt f g hlt (hτmem t) hz
  choose N hNspec using key
  -- the deformed derivative, in a form visibly continuous in the parameter
  have hFG : ∀ s : ℝ, ∀ θ : ℝ,
      deriv (fun w => f w + (s : ℂ) * g w) (circleMap c R θ)
        = deriv f (circleMap c R θ) + (s : ℂ) * deriv g (circleMap c R θ) := by
    intro s θ
    have h1 : HasDerivAt f (deriv f (circleMap c R θ)) (circleMap c R θ) :=
      ((hf _ (hmem θ)).differentiableAt).hasDerivAt
    have h2 : HasDerivAt g (deriv g (circleMap c R θ)) (circleMap c R θ) :=
      ((hg _ (hmem θ)).differentiableAt).hasDerivAt
    exact (h1.add (h2.const_mul (s : ℂ))).deriv
  have hτcc : Continuous fun p : ℝ × ℝ => (((max 0 (min 1 p.1) : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (hτc.comp continuous_fst)
  have hjoint : Continuous fun p : ℝ × ℝ =>
      deriv (fun w => f w + ((max 0 (min 1 p.1) : ℝ) : ℂ) * g w) (circleMap c R p.2)
        / (f (circleMap c R p.2)
            + ((max 0 (min 1 p.1) : ℝ) : ℂ) * g (circleMap c R p.2)) := by
    have hnum : Continuous fun p : ℝ × ℝ => deriv f (circleMap c R p.2)
        + ((max 0 (min 1 p.1) : ℝ) : ℂ) * deriv g (circleMap c R p.2) :=
      (hdf.comp continuous_snd).add (hτcc.mul (hdg.comp continuous_snd))
    have hden : Continuous fun p : ℝ × ℝ => f (circleMap c R p.2)
        + ((max 0 (min 1 p.1) : ℝ) : ℂ) * g (circleMap c R p.2) :=
      (hfc.comp continuous_snd).add (hτcc.mul (hgc.comp continuous_snd))
    refine (hnum.div hden fun p =>
      add_smul_ne_zero_of_norm_lt f g hlt (hτmem p.1) (hmem p.2)).congr fun p => ?_
    simp only [Pi.div_apply, hFG]
  have hI : Continuous fun t : ℝ =>
      (∮ z in C(c, R), deriv (fun w => f w + ((max 0 (min 1 t) : ℝ) : ℂ) * g w) z
        / (f z + ((max 0 (min 1 t) : ℝ) : ℂ) * g z)) :=
    continuous_circleIntegral_param_of_circleMap
      (fun t z => deriv (fun w => f w + ((max 0 (min 1 t) : ℝ) : ℂ) * g w) z
        / (f z + ((max 0 (min 1 t) : ℝ) : ℂ) * g z)) hjoint
  -- an integer family with continuous real embedding is continuous
  have hstep : Continuous fun t : ℝ => ((N t : ℂ) * (2 * Real.pi * Complex.I)) := by
    simpa only [hNspec] using hI
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcast : Continuous fun t : ℝ => ((N t : ℂ)) := by
    simpa [mul_div_assoc, div_self h2pi] using
      hstep.div_const (2 * (Real.pi : ℂ) * Complex.I)
  have hreal : Continuous fun t : ℝ => ((N t : ℝ)) := by
    have h := Complex.continuous_re.comp hcast
    refine h.congr fun t => ?_
    simp [Function.comp]
  refine count_eq_of_continuous f g N
    (continuous_int_of_continuous_cast hreal).continuousOn fun t ht => ?_
  have h := hNspec t
  rwa [hτid t ht] at h

/-- **Rouché in counting form.**  If the comparison function `f` is presented in
factored form on the closed disk — roots `a_j`, `j ∈ s`, inside, times a factor `q`
analytic and zero-free on the closed disk — and `‖g‖ < ‖f‖` on the circle, then the
counting integral of the perturbation is `2πi` times the number of roots of `f`.

The statement is about the integral, not about a count of zeros of `f + g`: turning it
back into a count would need the argument principle for `f + g`, which is exactly what
a function not given in factored form does not supply. -/
theorem circleIntegral_logDeriv_add_eq_card {c : ℂ} {R : ℝ} (hR : 0 < R)
    (s : Finset ℕ) (a : ℕ → ℂ) (q f g : ℂ → ℂ) (ha : ∀ j ∈ s, a j ∈ Metric.ball c R)
    (hq : AnalyticOnNhd ℂ q (Metric.closedBall c R))
    (hqne : ∀ z ∈ Metric.closedBall c R, q z ≠ 0)
    (hsplit : Set.EqOn (fun z => deriv f z / f z)
      (fun z => (∑ j ∈ s, (z - a j)⁻¹) + deriv q z / q z) (Metric.sphere c R))
    (hint₁ : CircleIntegrable (fun z => ∑ j ∈ s, (z - a j)⁻¹) c R)
    (hint₂ : CircleIntegrable (fun z => deriv q z / q z) c R)
    (hfA : ∀ z ∈ Metric.sphere c |R|, AnalyticAt ℂ f z)
    (hgA : ∀ z ∈ Metric.sphere c |R|, AnalyticAt ℂ g z)
    (hlt : ∀ z ∈ Metric.sphere c |R|, ‖g z‖ < ‖f z‖) :
    (∮ z in C(c, R), deriv (fun w => f w + g w) z / (f z + g z))
      = s.card * (2 * Real.pi * Complex.I) := by
  rw [← rouche_of_norm_lt f g hfA hgA hlt]
  exact argumentPrinciple hR s a q _ ha hq hqne hsplit hint₁ hint₂

/-- **The smallest instance, and the orientation check.**  Displacing the single root of
`z - c` by `ε` with `‖ε‖ < R` leaves the counting integral at one turn.  This is derived
from `rouche_of_norm_lt`, and the same value follows independently from
`circleIntegral.integral_sub_inv_of_mem_ball` at the displaced root `c - ε`, which is
what makes it a check on the theorem rather than a use of it. -/
theorem rouche_shift_single_root {c : ℂ} {R : ℝ} (hR : 0 < R) {ε : ℂ} (hε : ‖ε‖ < R) :
    (∮ z in C(c, R), deriv (fun w => w - c + ε) z / (z - c + ε))
      = 2 * Real.pi * Complex.I := by
  have hnorm : ∀ z ∈ Metric.sphere c |R|, ‖z - c‖ = R := by
    intro z hz
    rwa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hR] at hz
  have h := rouche_of_norm_lt (c := c) (R := R) (fun w => w - c) (fun _ => ε)
    (fun z _ => analyticAt_id.sub analyticAt_const) (fun _ _ => analyticAt_const)
    fun z hz => by rw [hnorm z hz]; exact hε
  calc (∮ z in C(c, R), deriv (fun w => w - c + ε) z / (z - c + ε))
      = (∮ z in C(c, R), deriv (fun w => w - c) z / (z - c)) := h.symm
    _ = 2 * Real.pi * Complex.I := by
        rw [circleIntegral_logDeriv_sub_center hR.ne']
        push_cast
        ring

/-- The independent computation `rouche_shift_single_root` is checked against: the
displaced root sits inside the circle, so the integral is one turn by
`circleIntegral.integral_sub_inv_of_mem_ball`.  Two routes to the same value, one
through Rouché and one not; `0 < R` is implied by `‖ε‖ < R` and is not assumed here. -/
example {c : ℂ} {R : ℝ} {ε : ℂ} (hε : ‖ε‖ < R) :
    (∮ z in C(c, R), deriv (fun w => w - c + ε) z / (z - c + ε))
      = 2 * Real.pi * Complex.I := by
  have hball : c - ε ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hε
  have hshift : ∀ z : ℂ, deriv (fun w => w - c + ε) z / (z - c + ε) = (z - (c - ε))⁻¹ := by
    intro z
    have hfun : (fun w : ℂ => w - c + ε) = fun w : ℂ => w - (c - ε) := by funext w; ring
    have hden : z - c + ε = z - (c - ε) := by ring
    rw [hfun, hden]
    simp
  simp only [hshift]
  exact circleIntegral.integral_sub_inv_of_mem_ball hball

/-! ## What the global continuity hypothesis costs

`ZeroCounting.rouche` asks for `Continuous (Function.uncurry fun t z => (f + t·g)'(z)/(f
+ t·g)(z))` on all of `ℝ × ℂ`.  That is not a strengthening of the boundary hypothesis
but a different demand: `add_smul_ne_zero_of_norm_lt` keeps the denominator off zero on
the *circle*, while continuity on `ℝ × ℂ` needs it off zero everywhere, and an interior
zero is precisely what Rouché counts.  The demand is therefore unmet in the standard
instance, which is why `rouche_of_norm_lt` tests continuity along the circle instead. -/

/-- **The global continuity hypothesis fails in the standard Rouché instance.**  Take
`f(w) = w` and `g ≡ 1/2` on the unit circle.  The Rouché hypothesis `‖g‖ < ‖f‖` holds
there, yet the deformation's integrand is discontinuous at `(t, z) = (0, 0)`: at `t = 0`
it is `z ↦ z⁻¹`, whose value at the zero of `f` is Lean's junk `0` while nearby values
are unbounded.

So `ZeroCounting.rouche` cannot be applied to this instance, and neither can it be
applied to any instance whose deformation has a zero anywhere in `ℂ`. -/
theorem not_continuous_uncurry_logDeriv_deformation :
    (∀ z ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|, ‖(2 : ℂ)⁻¹‖ < ‖z‖) ∧
      ¬Continuous (Function.uncurry fun t : ℝ => fun z : ℂ =>
        deriv (fun w => w + (t : ℂ) * (2 : ℂ)⁻¹) z / (z + (t : ℂ) * (2 : ℂ)⁻¹)) := by
  refine ⟨fun z hz => ?_, fun hc => ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, abs_one] at hz
    rw [hz]
    norm_num
  · -- freezing `t = 0` leaves `z ↦ z⁻¹`, which is not continuous at the origin
    have hz : Continuous fun z : ℂ =>
        deriv (fun w : ℂ => w + ((0 : ℝ) : ℂ) * (2 : ℂ)⁻¹) z
          / (z + ((0 : ℝ) : ℂ) * (2 : ℂ)⁻¹) :=
      hc.comp (continuous_const.prodMk continuous_id)
    have hinv : Continuous fun z : ℂ => z⁻¹ := hz.congr fun z => by simp
    rw [Metric.continuous_iff] at hinv
    obtain ⟨δ, hδ, hball⟩ := hinv 0 1 one_pos
    set r : ℝ := min (δ / 2) (1 / 2) with hrdef
    have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
    have hr1 : r ≤ 1 / 2 := min_le_right _ _
    have hmem : dist ((r : ℂ)) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlt := hball _ hmem
    rw [inv_zero, dist_zero_right, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0] at hlt
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
    have hinvpos : 0 < r⁻¹ := inv_pos.mpr hr0
    nlinarith [hr1, hinvpos, hmul, hlt]

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.exists_int_intervalIntegral_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_int_intervalIntegral_logDeriv

/-- info: 'EdreiClass.exists_int_circleIntegral_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_int_circleIntegral_logDeriv

/-- info: 'EdreiClass.circleIntegral_logDeriv_sub_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_logDeriv_sub_center

/-- info: 'EdreiClass.continuous_circleIntegral_param_of_circleMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continuous_circleIntegral_param_of_circleMap

/-- info: 'EdreiClass.rouche_of_norm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rouche_of_norm_lt

/-- info: 'EdreiClass.circleIntegral_logDeriv_add_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_logDeriv_add_eq_card

/-- info: 'EdreiClass.rouche_shift_single_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rouche_shift_single_root

/-- info: 'EdreiClass.not_continuous_uncurry_logDeriv_deformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_continuous_uncurry_logDeriv_deformation

end EdreiClass
