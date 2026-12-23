/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.EdgeResidues

/-!
# `eq:edge-uniformizer` in the `θ` coordinate

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`lem:edge-normal-form`, `eq:edge-theta`, `eq:edge-uniformizer`).

`EdgeResidues.edgeCubic_eq` computes the cubic coefficient of `eq:edge-uniformizer` in the
**Morse** coordinate: `-τψ''(0)/(2ψ'(0)²) = τf'''(τ)/(6f''(τ))`.  `eq:edge-uniformizer`
states it in the **uniformizer** `θ` of `eq:edge-theta`, and the passage between the two is
what this module supplies.  With it `eq:edge-uniformizer` is proved as written.

## The change of coordinate

`t_+` as a function of `θ` is `ψ ∘ uof`, with `uof` the analytic inverse of `θ` from
`TwoCluster.exists_edgeInverse`.  Three facts drive the second-order transport:

* `deriv_two_comp` — the second derivative of a composition,
  `(g∘h)''(x) = g''(h x)·h'(x)² + g'(h x)·h''(x)`.  General; nothing edge-specific.
* `edgeTheta_deriv_two_eq_zero` — **`θ''(0) = 0`**, because `TwoCluster.edgeTheta_neg` makes
  `θ` odd *exactly*, not to leading order.  Hence `deriv_two_edgeInverse_eq_zero`:
  **`uof''(0) = 0`**, and the composition loses its `ψ'(0)·uof''(0)` term outright.
* `branchDeriv_eq` — **`Lg'(0) = ψ'(0)/τ`**.  The branch is `Lg = log 𝔯_+` with
  `𝔯_+ = 𝔯_I(p)·ψ`, and `p` is even in the Morse coordinate (`TwoCluster.edgeParam_neg`),
  so the inner-cluster factor contributes no linear term and only `ψ` survives.

Together these give `uof'(0) = iτ/ψ'(0)`, hence

* `deriv_edgeCoordinate` — **`(t_+/τ)'(0) = i`**, the normalization of `eq:edge-theta`
  asserted as an identity rather than a choice, and
* `edgeCubic_eq_theta_coeff` — **the `θ²` Taylor coefficient of `t_+/τ` is
  `-τψ''(0)/(2ψ'(0)²)`**, which is `EdgeResidues.edgeCubicMorse`.
* `edgeUniformizer_cubic_coeff` — the two chained: the `θ²` coefficient is
  `τf'''(τ)/(6f''(τ))`.  That is `eq:edge-uniformizer`.

Nothing here is an expansion or an estimate: every step is an identity between derivatives
at the edge, and the `O(θ³)` of `eq:edge-uniformizer` is never touched because nothing needs
it.

`scripts/verify_edge_uniformizer_theta.py` checks all five steps on generic symbolic
coefficients, including the smallest instance `ψ(u) = τe^u`.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace EdgeUniformizer

/-! ## General second-order calculus -/

/-- **The second derivative of a composition.**  `(g∘h)'' = g''(h)·(h')² + g'(h)·h''`. -/
theorem deriv_two_comp {g h : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g (h x))
    (hh : AnalyticAt ℂ h x) :
    deriv (deriv (fun v => g (h v))) x
      = deriv (deriv g) (h x) * deriv h x ^ 2 + deriv g (h x) * deriv (deriv h) x := by
  have hhn : ∀ᶠ w in 𝓝 x, AnalyticAt ℂ h w := hh.eventually_analyticAt
  have hgn : ∀ᶠ w in 𝓝 x, AnalyticAt ℂ g (h w) :=
    hh.continuousAt.eventually hg.eventually_analyticAt
  have hE : deriv (fun v => g (h v)) =ᶠ[𝓝 x] fun w => deriv g (h w) * deriv h w := by
    filter_upwards [hhn, hgn] with w h1 h2
    exact (h2.differentiableAt.hasDerivAt.comp w h1.differentiableAt.hasDerivAt).deriv
  rw [hE.deriv_eq]
  have ha : HasDerivAt (fun v => deriv g (h v)) (deriv (deriv g) (h x) * deriv h x) x :=
    hg.deriv.differentiableAt.hasDerivAt.comp x hh.differentiableAt.hasDerivAt
  have hb : HasDerivAt (deriv h) (deriv (deriv h) x) x := hh.deriv.differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun v => deriv g (h v) * deriv h v)
      (deriv (deriv g) (h x) * deriv h x * deriv h x
        + deriv g (h x) * deriv (deriv h) x) x := ha.fun_mul hb
  rw [hprod.deriv]; ring

/-- **An even function has vanishing derivative at the origin.**  Mathlib's `deriv_comp_neg`
is unconditional — where the function is not differentiable both sides are `0` — so no
analyticity is required. -/
theorem deriv_eq_zero_of_even {p : ℂ → ℂ} (heven : ∀ u : ℂ, p (-u) = p u) : deriv p 0 = 0 := by
  have hfun : (fun v : ℂ => p (-v)) = p := funext heven
  have h1 : deriv (fun v : ℂ => p (-v)) 0 = -deriv p 0 := by
    simpa using deriv_comp_neg p (0 : ℂ)
  rw [hfun] at h1
  linear_combination h1 / 2

/-- **An odd analytic function has vanishing second derivative at the origin.**  Its
derivative is even, and the derivative of an even function vanishes at the origin. -/
theorem deriv_two_eq_zero_of_odd {g : ℂ → ℂ} (hodd : ∀ u : ℂ, g (-u) = -g u) :
    deriv (deriv g) 0 = 0 := by
  have hfun : (fun v : ℂ => g (-v)) = fun v : ℂ => -g v := funext hodd
  -- `deriv g` is even, everywhere
  have heven : (fun u : ℂ => deriv g (-u)) = deriv g := by
    funext u
    have h1 : deriv (fun v : ℂ => g (-v)) u = -deriv g (-u) := deriv_comp_neg g u
    have h2 : deriv (fun v : ℂ => g (-v)) u = -deriv g u := by
      rw [hfun]; simp
    linear_combination -(h1.symm.trans h2)
  -- differentiate the evenness at the origin
  have h3 : deriv (fun u : ℂ => deriv g (-u)) 0 = deriv (deriv g) 0 := by rw [heven]
  have h4 : deriv (fun u : ℂ => deriv g (-u)) 0 = -deriv (deriv g) 0 := by
    simpa using deriv_comp_neg (deriv g) (0 : ℂ)
  have := h3.symm.trans h4
  linear_combination this / 2

/-! ## `θ''(0) = 0` and `uof''(0) = 0` -/

/-- **`θ''(0) = 0`.**  `TwoCluster.edgeTheta_neg` makes `θ` odd exactly, so its second
derivative vanishes at the edge.  This is what removes the `ψ'(0)·uof''(0)` term from the
second-order transport, and with it the only obstruction to reading `eq:edge-uniformizer`
in the `θ` coordinate. -/
theorem edgeTheta_deriv_two_eq_zero (Lg : ℂ → ℂ) :
    deriv (deriv (edgeTheta Lg)) 0 = 0 :=
  deriv_two_eq_zero_of_odd (edgeTheta_neg Lg)

/-- The inverse relation, differentiated once: `θ'(0)·uof'(0) = 1`. -/
theorem deriv_edgeInverse_mul {Lg uof : ℂ → ℂ} (hLg : AnalyticAt ℂ Lg 0)
    (hu : AnalyticAt ℂ uof 0) (hu0 : uof 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) :
    deriv (edgeTheta Lg) 0 * deriv uof 0 = 1 := by
  have hΘ : AnalyticAt ℂ (edgeTheta Lg) (uof 0) := by
    rw [hu0]; exact analyticAt_edgeTheta hLg
  have hcomp : HasDerivAt (fun z => edgeTheta Lg (uof z))
      (deriv (edgeTheta Lg) (uof 0) * deriv uof 0) 0 :=
    hΘ.differentiableAt.hasDerivAt.comp 0 hu.differentiableAt.hasDerivAt
  have hE : (fun z => edgeTheta Lg (uof z)) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ => z := hinv
  have h1 : deriv (fun z => edgeTheta Lg (uof z)) 0 = 1 := by
    rw [hE.deriv_eq]; simp
  have h2 := hcomp.deriv.symm.trans h1
  rwa [hu0] at h2

/-- **`uof''(0) = 0`.**  The inverse of an odd map with nonvanishing derivative has
vanishing second derivative at the fixed origin: `θ''(uof)·uof'² + θ'(uof)·uof'' = 0` and
`θ''(0) = 0`. -/
theorem deriv_two_edgeInverse_eq_zero {Lg uof : ℂ → ℂ} (hLg : AnalyticAt ℂ Lg 0)
    (hu : AnalyticAt ℂ uof 0) (hu0 : uof 0 = 0)
    (hΘne : deriv (edgeTheta Lg) 0 ≠ 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) :
    deriv (deriv uof) 0 = 0 := by
  have hΘ : AnalyticAt ℂ (edgeTheta Lg) (uof 0) := by
    rw [hu0]; exact analyticAt_edgeTheta hLg
  have hE : (fun z => edgeTheta Lg (uof z)) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ => z := hinv
  have h2 : deriv (deriv (fun z => edgeTheta Lg (uof z))) 0 = 0 := by
    have hd : deriv (fun z => edgeTheta Lg (uof z)) =ᶠ[𝓝 (0 : ℂ)] deriv (fun z : ℂ => z) :=
      hE.deriv
    have hone : deriv (fun z : ℂ => z) = fun _ : ℂ => (1 : ℂ) := by
      funext z; simp
    rw [hd.deriv_eq, hone, deriv_const]
  rw [deriv_two_comp hΘ hu, hu0, edgeTheta_deriv_two_eq_zero Lg, zero_mul, zero_add] at h2
  exact (mul_eq_zero.mp h2).resolve_left hΘne

/-! ## The branch derivative `Lg'(0) = ψ'(0)/τ` -/

/-- **`Lg'(0) = ψ'(0)/τ`.**  The branch of `\log 𝔯_+` in the Morse coordinate is
`\log(𝔯_I(p(u))·ψ(u))`, and `p` is even (`TwoCluster.edgeParam_neg`), so the inner-cluster
factor contributes no linear term: the whole of `Lg'(0)` is the logarithmic derivative of
`t_+` at the edge. -/
theorem branchDeriv_eq {Lg Rin p ψ : ℂ → ℂ} {τ : ℂ}
    (hLg : AnalyticAt ℂ Lg 0) (hRin : AnalyticAt ℂ Rin (p 0)) (hp : AnalyticAt ℂ p 0)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ) (hτ : τ ≠ 0)
    (hpeven : ∀ u : ℂ, p (-u) = p u) (hRne : Rin (p 0) ≠ 0)
    (hexp : ∀ᶠ u in 𝓝 (0 : ℂ), Complex.exp (Lg u) = Rin (p u) * ψ u) :
    deriv Lg 0 = deriv ψ 0 / τ := by
  have hp0 : deriv p 0 = 0 := deriv_eq_zero_of_even hpeven
  have hval : Complex.exp (Lg 0) = Rin (p 0) * τ := by
    rw [← hψ0]; exact hexp.self_of_nhds
  -- the left-hand side
  have hL : HasDerivAt (fun u => Complex.exp (Lg u))
      (Complex.exp (Lg 0) * deriv Lg 0) 0 := by
    have h := hLg.differentiableAt.hasDerivAt.cexp
    simpa [mul_comm] using h
  -- the right-hand side
  have hR : HasDerivAt (fun u => Rin (p u) * ψ u)
      (deriv Rin (p 0) * deriv p 0 * ψ 0 + Rin (p 0) * deriv ψ 0) 0 := by
    have ha : HasDerivAt (fun u => Rin (p u)) (deriv Rin (p 0) * deriv p 0) 0 :=
      hRin.differentiableAt.hasDerivAt.comp 0 hp.differentiableAt.hasDerivAt
    exact ha.fun_mul hψ.differentiableAt.hasDerivAt
  have hEq : deriv (fun u => Complex.exp (Lg u)) 0 = deriv (fun u => Rin (p u) * ψ u) 0 :=
    Filter.EventuallyEq.deriv_eq hexp
  rw [hL.deriv, hR.deriv, hp0, hval, hψ0] at hEq
  have h : Rin (p 0) * (τ * deriv Lg 0 - deriv ψ 0) = 0 := by linear_combination hEq
  have h2 : τ * deriv Lg 0 - deriv ψ 0 = 0 := (mul_eq_zero.mp h).resolve_left hRne
  field_simp
  linear_combination h2

/-! ## `eq:edge-uniformizer` in the `θ` coordinate -/

/-- `uof'(0) = iτ/ψ'(0)`, from `θ'(0) = Lg'(0)/i` and `Lg'(0) = ψ'(0)/τ`. -/
theorem deriv_edgeInverse_eq {Lg uof ψ : ℂ → ℂ} {τ : ℂ}
    (hLg : AnalyticAt ℂ Lg 0) (hLgd : deriv Lg 0 = deriv ψ 0 / τ)
    (hτ : τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0)
    (hu : AnalyticAt ℂ uof 0) (hu0 : uof 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) :
    deriv uof 0 = Complex.I * τ / deriv ψ 0 := by
  have hΘd : deriv (edgeTheta Lg) 0 = deriv Lg 0 / Complex.I :=
    (hasDerivAt_edgeTheta hLg.differentiableAt.hasDerivAt).deriv
  have hmul := deriv_edgeInverse_mul hLg hu hu0 hinv
  rw [hΘd, hLgd] at hmul
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp at hmul ⊢
  linear_combination hmul

/-- `deriv (edgeTheta Lg) 0 ≠ 0` under the branch normalization. -/
private theorem edgeTheta_deriv_ne_zero {Lg ψ : ℂ → ℂ} {τ : ℂ}
    (hLg : AnalyticAt ℂ Lg 0) (hLgd : deriv Lg 0 = deriv ψ 0 / τ)
    (hτ : τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0) : deriv (edgeTheta Lg) 0 ≠ 0 := by
  have hΘd : deriv (edgeTheta Lg) 0 = deriv Lg 0 / Complex.I :=
    (hasDerivAt_edgeTheta hLg.differentiableAt.hasDerivAt).deriv
  rw [hΘd, hLgd]
  exact div_ne_zero (div_ne_zero hψ1 hτ) Complex.I_ne_zero

/-- **`eq:edge-uniformizer`, the linear coefficient.**  `(t_+/τ)'(0) = i`, whatever
`Lg'(0)` was — the normalization of `eq:edge-theta` as an identity. -/
theorem deriv_edgeCoordinate {ψ Lg uof : ℂ → ℂ} {τ : ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (hτ : τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0)
    (hLg : AnalyticAt ℂ Lg 0) (hLgd : deriv Lg 0 = deriv ψ 0 / τ)
    (hu : AnalyticAt ℂ uof 0) (hu0 : uof 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) :
    deriv (fun z => ψ (uof z) / τ) 0 = Complex.I := by
  have hud : deriv uof 0 = Complex.I * τ / deriv ψ 0 :=
    deriv_edgeInverse_eq hLg hLgd hτ hψ1 hu hu0 hinv
  have hψu : AnalyticAt ℂ ψ (uof 0) := by rw [hu0]; exact hψ
  have hcomp : HasDerivAt (fun z => ψ (uof z)) (deriv ψ (uof 0) * deriv uof 0) 0 :=
    hψu.differentiableAt.hasDerivAt.comp 0 hu.differentiableAt.hasDerivAt
  have hdiv : deriv (fun z => ψ (uof z) / τ) 0 = deriv (fun z => ψ (uof z)) 0 / τ :=
    deriv_div_const τ
  rw [hdiv, hcomp.deriv, hu0, hud]
  field_simp

/-- **`eq:edge-uniformizer`, the cubic coefficient, in the `θ` coordinate.**  The `θ²`
Taylor coefficient of `t_+/τ` is `-τψ''(0)/(2ψ'(0)²)`, which is
`EdgeResidues.edgeCubicMorse`.  So the value `EdgeResidues.edgeCubic_eq` computes in the
Morse coordinate is the coefficient `eq:edge-uniformizer` names. -/
theorem edgeCubic_eq_theta_coeff {ψ Lg uof : ℂ → ℂ} {τ : ℂ}
    (hψ : AnalyticAt ℂ ψ 0) (hτ : τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0)
    (hLg : AnalyticAt ℂ Lg 0) (hLgd : deriv Lg 0 = deriv ψ 0 / τ)
    (hu : AnalyticAt ℂ uof 0) (hu0 : uof 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) :
    deriv (deriv (fun z => ψ (uof z) / τ)) 0 / 2
      = EdgeResidues.edgeCubicMorse τ (deriv ψ 0) (deriv (deriv ψ) 0) := by
  have hud : deriv uof 0 = Complex.I * τ / deriv ψ 0 :=
    deriv_edgeInverse_eq hLg hLgd hτ hψ1 hu hu0 hinv
  have hu2 : deriv (deriv uof) 0 = 0 :=
    deriv_two_edgeInverse_eq_zero hLg hu hu0
      (edgeTheta_deriv_ne_zero hLg hLgd hτ hψ1) hinv
  have hψu : AnalyticAt ℂ ψ (uof 0) := by rw [hu0]; exact hψ
  -- the second derivative of the composition, then of the constant division
  have hd1 : deriv (fun z => ψ (uof z) / τ)
      = fun z => deriv (fun w => ψ (uof w)) z / τ := by
    funext z; exact deriv_div_const τ
  have hd2 : deriv (deriv (fun z => ψ (uof z) / τ)) 0
      = deriv (deriv (fun w => ψ (uof w))) 0 / τ := by
    rw [hd1]; exact deriv_div_const τ
  rw [hd2, deriv_two_comp hψu hu, hu0, hu2, mul_zero, add_zero, hud,
    EdgeResidues.edgeCubicMorse]
  field_simp
  simp only [Complex.I_sq]
  ring

/-- **`eq:edge-uniformizer`.**  Chaining `EdgeResidues.edgeCubic_eq`: the `θ²` Taylor
coefficient of `t_+/τ` is `τf'''(τ)/(6f''(τ))`, which is the constant `a` the paper
names. -/
theorem edgeUniformizer_cubic_coeff {f ψ Lg uof : ℂ → ℂ} {κ τ : ℂ}
    (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = f τ + κ * w ^ 2) (hcrit : deriv f τ = 0)
    (hf2 : deriv (deriv f) τ ≠ 0) (hτ : τ ≠ 0) (hψ1 : deriv ψ 0 ≠ 0)
    (hLg : AnalyticAt ℂ Lg 0) (hLgd : deriv Lg 0 = deriv ψ 0 / τ)
    (hu : AnalyticAt ℂ uof 0) (hu0 : uof 0 = 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), edgeTheta Lg (uof z) = z) :
    deriv (fun z => ψ (uof z) / τ) 0 = Complex.I ∧
      deriv (deriv (fun z => ψ (uof z) / τ)) 0 / 2
        = τ * deriv (deriv (deriv f)) τ / (6 * deriv (deriv f) τ) :=
  ⟨deriv_edgeCoordinate hψ hτ hψ1 hLg hLgd hu hu0 hinv,
    (edgeCubic_eq_theta_coeff hψ hτ hψ1 hLg hLgd hu hu0 hinv).trans
      (EdgeResidues.edgeCubic_eq hf hψ hψ0 heq hcrit hf2 hψ1)⟩

end EdgeUniformizer

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.EdgeUniformizer.deriv_two_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.deriv_two_comp

/-- info: 'EdreiClass.EdgeUniformizer.deriv_two_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.deriv_two_eq_zero_of_odd

/-- info: 'EdreiClass.EdgeUniformizer.edgeTheta_deriv_two_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.edgeTheta_deriv_two_eq_zero

/-- info: 'EdreiClass.EdgeUniformizer.deriv_two_edgeInverse_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.deriv_two_edgeInverse_eq_zero

/-- info: 'EdreiClass.EdgeUniformizer.branchDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.branchDeriv_eq

/-- info: 'EdreiClass.EdgeUniformizer.deriv_edgeCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.deriv_edgeCoordinate

/-- info: 'EdreiClass.EdgeUniformizer.edgeCubic_eq_theta_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.edgeCubic_eq_theta_coeff

/-- info: 'EdreiClass.EdgeUniformizer.edgeUniformizer_cubic_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EdgeUniformizer.edgeUniformizer_cubic_coeff

end EdreiClass
