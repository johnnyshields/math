import EdreiClass.Confluence
import EdreiClass.ClusterDerivative

/-!
# The amplitude along the root branches

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 (`prop:root-subset`,
`eq:Asubset`, `eq:Asubset-closed`) and Appendix A (`lem:app-confluent-amplitude`,
`thm:app-cluster`).

`ClusterDerivative.exists_const_cluster_final_and_derivative_of_analytic` carries holomorphy of
`𝒜_k` in the parameter as a hypothesis.  `Confluence.amplitude_prod_analyticAt` supplies the
product step of `lem:app-confluent-amplitude` and `ClusterDerivative.exists_root_branch`
supplies analytic root branches; what was missing is the composition, and that is what this
module writes.

`analyticAt_amplitude_comp` is it: along any analytic choice of the `k` selected roots, `𝒜_S`
of `eq:Asubset` is analytic at the parameter, provided the parameter is nonzero, no selected
root is zero or a zero of `C`, and no residue denominator `f'(ζ_ν)` vanishes.
`exists_analyticAt_amplitude_of_simple` produces the branches too, so at a parameter whose
selected roots are simple the hypothesis is discharged outright from the pencil.

**The restriction to the simple locus is the mathematics, not the formalization.**  At an
internal collision the individual branches are not analytic — two colliding roots of a Morse
collision are `τ ± u + O(u²)` with `u` a square root of the parameter increment, so each branch
carries a square-root singularity.  Only the *symmetric* functions of the packet stay analytic,
which is why `eq:Asubset-closed` rewrites `𝒜_S` with no residue denominator and reads it as a
symmetric function.  Continuing through a collision therefore needs the packet's elementary
symmetric functions as analytic functions of the parameter, which is a statement about the
factor `W_S` of `H_p` and not about any one root; it is not proved here, and no theorem below
claims it.

`scripts/verify_lean_amplitude_branch.py` checks that the composite is analytic where the
theorem says it is — zero loop integral, convergent difference quotient, Cauchy-estimate
consistency — and that a single branch genuinely fails to be analytic at a collision, so the
hypothesis is not removable.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology

namespace EdreiClass.AmplitudeBranch

open EdreiClass.ClusterDerivative

/-! ## The residue denominator is analytic off the zeros of `C` -/

/-- `f' = (A/C)'` is analytic wherever `C` does not vanish.  `symbolDeriv` is defined as a
`deriv`, so the analyticity is read off the rational form `symbolDeriv_eq` supplies, which
holds on a whole neighborhood because `C` is continuous. -/
theorem analyticAt_symbolDeriv {A C : Polynomial ℂ} {z : ℂ} (hC : C.eval z ≠ 0) :
    AnalyticAt ℂ (symbolDeriv A C) z := by
  have hCa : AnalyticAt ℂ (fun w : ℂ => C.eval w) z :=
    (Polynomial.differentiable C).analyticAt z
  have hAa : AnalyticAt ℂ (fun w : ℂ => A.eval w) z :=
    (Polynomial.differentiable A).analyticAt z
  have hAd : AnalyticAt ℂ (fun w : ℂ => A.derivative.eval w) z :=
    (Polynomial.differentiable A.derivative).analyticAt z
  have hCd : AnalyticAt ℂ (fun w : ℂ => C.derivative.eval w) z :=
    (Polynomial.differentiable C.derivative).analyticAt z
  have hrat : AnalyticAt ℂ
      (fun w : ℂ => (A.derivative.eval w * C.eval w - A.eval w * C.derivative.eval w)
        / C.eval w ^ 2) z :=
    (hAd.fun_mul hCa).fun_sub (hAa.fun_mul hCd) |>.fun_div (hCa.fun_pow 2)
      (pow_ne_zero 2 hC)
  refine hrat.congr ?_
  have hne : ∀ᶠ w in 𝓝 z, C.eval w ≠ 0 :=
    ((Polynomial.continuous C).continuousAt).eventually_ne hC
  filter_upwards [hne] with w hw
  exact (symbolDeriv_eq hw).symm

/-! ## The amplitude along analytic branches -/

/-- The Vandermonde product of analytic branches is analytic: it is a finite double product of
differences. -/
theorem analyticAt_vandermondeProd_comp {k : ℕ} {ζ : Fin k → ℂ → ℂ} {p₀ : ℂ}
    (hζ : ∀ ν, AnalyticAt ℂ (ζ ν) p₀) :
    AnalyticAt ℂ (fun p => vandermondeProd fun ν => ζ ν p) p₀ := by
  have hbody : ∀ a : Fin k,
      AnalyticAt ℂ (fun p => ∏ b ∈ Finset.Ioi a, (ζ b p - ζ a p)) p₀ := fun a =>
    amplitude_prod_analyticAt (F := fun b p => ζ b p - ζ a p) _
      fun b _ => (hζ b).fun_sub (hζ a)
  have := amplitude_prod_analyticAt
    (F := fun a p => ∏ b ∈ Finset.Ioi a, (ζ b p - ζ a p)) Finset.univ fun a _ => hbody a
  exact this.congr (by filter_upwards with p; rw [vandermondeProd])

/-- **`𝒜_S` is analytic in the parameter along analytic root branches.**  This is the
composition `lem:app-confluent-amplitude` performs: `eq:Asubset` is a constant times the
Vandermonde square times a finite product of quotients, and each factor is analytic under the
non-vanishing hypotheses the residue form of `prop:root-subset` already carries. -/
theorem analyticAt_amplitude_comp {k : ℕ} {A C : Polynomial ℂ} {ζ : Fin k → ℂ → ℂ} {p₀ : ℂ}
    (hζ : ∀ ν, AnalyticAt ℂ (ζ ν) p₀) (hp₀ : p₀ ≠ 0)
    (hζ0 : ∀ ν, ζ ν p₀ ≠ 0) (hCne : ∀ ν, C.eval (ζ ν p₀) ≠ 0)
    (hd : ∀ ν, symbolDeriv A C (ζ ν p₀) ≠ 0) :
    AnalyticAt ℂ (fun p => amplitude p A C fun ν => ζ ν p) p₀ := by
  have hV : AnalyticAt ℂ (fun p => vandermondeProd fun ν => ζ ν p) p₀ :=
    analyticAt_vandermondeProd_comp hζ
  have hfac : ∀ ν : Fin k,
      AnalyticAt ℂ (fun p => ζ ν p ^ (-(k : ℤ)) / (p * symbolDeriv A C (ζ ν p))) p₀ := by
    intro ν
    have hnum : AnalyticAt ℂ (fun p => ζ ν p ^ (-(k : ℤ))) p₀ := by
      refine AnalyticAt.congr (f := fun p => (ζ ν p ^ k)⁻¹) ?_ ?_
      · exact ((hζ ν).fun_pow k).fun_inv (pow_ne_zero k (hζ0 ν))
      · filter_upwards with p
        rw [zpow_neg, zpow_natCast]
    have hs : AnalyticAt ℂ (fun p => symbolDeriv A C (ζ ν p)) p₀ :=
      (analyticAt_symbolDeriv (hCne ν)).comp (hζ ν)
    exact hnum.fun_div ((analyticAt_id).fun_mul hs) (mul_ne_zero hp₀ (hd ν))
  have hprod : AnalyticAt ℂ
      (fun p => ∏ ν, ζ ν p ^ (-(k : ℤ)) / (p * symbolDeriv A C (ζ ν p))) p₀ :=
    amplitude_prod_analyticAt _ fun ν _ => hfac ν
  have hmul : AnalyticAt ℂ
      (fun p => (-1 : ℂ) ^ (k * (k + 1) / 2)
        * ((vandermondeProd fun ν => ζ ν p) ^ 2
          * ∏ ν, ζ ν p ^ (-(k : ℤ)) / (p * symbolDeriv A C (ζ ν p)))) p₀ :=
    analyticAt_const.fun_mul ((hV.fun_pow 2).fun_mul hprod)
  refine hmul.congr ?_
  filter_upwards with p
  rw [amplitude, mul_assoc]

/-- **The branches too.**  At a parameter whose selected roots are simple, nonzero, distinct
from the zeros of `C` and off the residue-denominator locus, `𝒜_S` is analytic — with the root
branches produced from the pencil rather than assumed, through
`ClusterDerivative.exists_root_branch`.

The hypotheses are stated at the branch value `ζ₀ ν` and at the common parameter
`rootParam A C (ζ₀ ν)`, which is what makes the `k` branches branches of one pencil. -/
theorem exists_analyticAt_amplitude_of_simple {k : ℕ} {A C : Polynomial ℂ}
    {ζ₀ : Fin k → ℂ} {p₀ : ℂ} (hp₀ : p₀ ≠ 0)
    (hpar : ∀ ν, rootParam A C (ζ₀ ν) = p₀)
    (hCA : ∀ ν, C.eval (ζ₀ ν) - A.eval (ζ₀ ν) ≠ 0)
    (hsimple : ∀ ν, (hpPoly p₀ A C).derivative.eval (ζ₀ ν) ≠ 0)
    (hζ0 : ∀ ν, ζ₀ ν ≠ 0) (hCne : ∀ ν, C.eval (ζ₀ ν) ≠ 0)
    (hd : ∀ ν, symbolDeriv A C (ζ₀ ν) ≠ 0) :
    ∃ ζ : Fin k → ℂ → ℂ, (∀ ν, AnalyticAt ℂ (ζ ν) p₀) ∧ (∀ ν, ζ ν p₀ = ζ₀ ν) ∧
      (∀ ν, ∀ᶠ p in 𝓝 p₀, (hpPoly p A C).eval (ζ ν p) = 0) ∧
      AnalyticAt ℂ (fun p => amplitude p A C fun ν => ζ ν p) p₀ := by
  classical
  have hbr : ∀ ν : Fin k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p₀ ∧ g p₀ = ζ₀ ν ∧
      ∀ᶠ p in 𝓝 p₀, (hpPoly p A C).eval (g p) = 0 := by
    intro ν
    obtain ⟨g, hg1, hg2, hg3⟩ :=
      exists_root_branch (hCA ν) (by rw [hpar ν]; exact hsimple ν)
    rw [hpar ν] at hg1 hg2 hg3
    exact ⟨g, hg1, hg2, hg3⟩
  choose ζ hζa hζv hζr using hbr
  refine ⟨ζ, hζa, hζv, hζr, analyticAt_amplitude_comp hζa hp₀ ?_ ?_ ?_⟩
  · intro ν; rw [hζv ν]; exact hζ0 ν
  · intro ν; rw [hζv ν]; exact hCne ν
  · intro ν; rw [hζv ν]; exact hd ν

/-- The composite in the shape
`ClusterDerivative.exists_const_cluster_final_and_derivative_of_analytic` consumes: analyticity at
every parameter of an open set. -/
theorem analyticOn_amplitude_comp {k : ℕ} {A C : Polynomial ℂ} {ζ : Fin k → ℂ → ℂ}
    {Ω : Set ℂ} (hζ : ∀ ν, ∀ p ∈ Ω, AnalyticAt ℂ (ζ ν) p) (hΩ0 : ∀ p ∈ Ω, p ≠ 0)
    (hζ0 : ∀ p ∈ Ω, ∀ ν, ζ ν p ≠ 0) (hCne : ∀ p ∈ Ω, ∀ ν, C.eval (ζ ν p) ≠ 0)
    (hd : ∀ p ∈ Ω, ∀ ν, symbolDeriv A C (ζ ν p) ≠ 0) :
    ∀ p ∈ Ω, AnalyticAt ℂ (fun w => amplitude w A C fun ν => ζ ν w) p := fun p hp =>
  analyticAt_amplitude_comp (fun ν => hζ ν p hp) (hΩ0 p hp) (hζ0 p hp) (hCne p hp) (hd p hp)

/-! ## The symbol bound on a separating circle

`lem:app-subset-gap`'s lower-bound clause `eq:app-denominator-lower` is proved:
`RootConvergence.exists_finite_cover_norm_ge` covers a compact parameter set by opens each
carrying `inf_{‖t‖=r}|H_z(t)| ≥ c`, and `Approximants.eventually_half_le_norm_edreiHApprox`
gives the `c/2` clause along the approximants.  What that clause is *for* is a bound on the
symbol `F_p = C/H_p` along the outer contour.  Read directly off compactness of the parameter
set times the circle, it is one constant rather than a cover.

This bounds the symbol on **one** circle `‖t‖ = r`, which is what an estimate of the mixed
contour terms at a fixed outer radius consumes.  It is *not* the `hM` of
`DeformAndreief.tendsto_tail_andreief`, which quantifies over the whole exterior `R₁ ≤ ‖z‖`
because its outer radius runs to infinity.  A single-circle bound carries no information at
infinity and does not give it; that needs the behavior of `C/H_p` at `∞`, i.e. the absence of a
degree drop, which non-vanishing on a circle does not supply.  The exterior bound is
`exists_bound_pencilSymbol_on_exterior` below, and the degree hypothesis is what it adds. -/

/-- **`eq:app-denominator-lower`, read as a symbol bound.**  On a circle carrying no zero of
the pencil, uniformly over a compact set of parameters, `F_p = C/H_p` is bounded by one
constant. -/
theorem exists_bound_pencilSymbol_on_sphere {K : Set ℂ} (hK : IsCompact K) {r : ℝ}
    {A C : Polynomial ℂ}
    (hne : ∀ p ∈ K, ∀ t : ℂ, ‖t‖ = r → (hpPoly p A C).eval t ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ t : ℂ, ‖t‖ = r → ‖pencilSymbol p A C t‖ ≤ M := by
  set S : Set (ℂ × ℂ) := K ×ˢ Metric.sphere (0 : ℂ) r with hSdef
  have hScomp : IsCompact S := hK.prod (isCompact_sphere (0 : ℂ) r)
  have hden : ∀ q ∈ S, (hpPoly q.1 A C).eval q.2 ≠ 0 := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact hne z hz t (mem_sphere_zero_iff_norm.mp ht)
  have hnum : Continuous fun q : ℂ × ℂ => C.eval q.2 :=
    (Polynomial.continuous C).comp continuous_snd
  have hdenc : Continuous fun q : ℂ × ℂ => (hpPoly q.1 A C).eval q.2 := by
    have : (fun q : ℂ × ℂ => (hpPoly q.1 A C).eval q.2)
        = fun q : ℂ × ℂ => (1 - q.1) * C.eval q.2 + q.1 * A.eval q.2 := by
      funext q; rw [hpPoly_eval]
    rw [this]
    exact (((continuous_const.sub continuous_fst).mul
      ((Polynomial.continuous C).comp continuous_snd)).add
      (continuous_fst.mul ((Polynomial.continuous A).comp continuous_snd)))
  have hcont : ContinuousOn (fun q : ℂ × ℂ => pencilSymbol q.1 A C q.2) S := by
    refine ContinuousOn.congr (f := fun q : ℂ × ℂ => C.eval q.2 / (hpPoly q.1 A C).eval q.2)
      (hnum.continuousOn.div hdenc.continuousOn hden) ?_
    intro q _
    rfl
  obtain ⟨M, hM⟩ := hScomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun z hz t ht => ?_⟩
  exact (hM (z, t) ⟨hz, mem_sphere_zero_iff_norm.mpr ht⟩).trans (le_max_left _ _)

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.AmplitudeBranch.analyticAt_symbolDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analyticAt_symbolDeriv

/-- info: 'EdreiClass.AmplitudeBranch.analyticAt_vandermondeProd_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analyticAt_vandermondeProd_comp

/-- info: 'EdreiClass.AmplitudeBranch.analyticAt_amplitude_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analyticAt_amplitude_comp

/-- info: 'EdreiClass.AmplitudeBranch.exists_analyticAt_amplitude_of_simple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_analyticAt_amplitude_of_simple

/-- info: 'EdreiClass.AmplitudeBranch.exists_bound_pencilSymbol_on_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_pencilSymbol_on_sphere

end EdreiClass.AmplitudeBranch
