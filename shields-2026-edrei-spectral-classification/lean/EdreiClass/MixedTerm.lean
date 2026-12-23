import EdreiClass.ResidueEval

/-!
# The mixed contour–residue term, factored

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
(`prop:app-local-extraction`, `eq:app-packet-extraction`, `eq:app-andreief`).

`Closures.torusIntegral_deform_split` expands `eq:app-andreief` into the all-residue term and a
remainder whose every term leaves at least one variable on the outer circle.  What that
remainder needs is an estimate decaying in `n` at a **fixed** outer radius, and the obstacle is
that `Δ(t)²` couples the variables, so a mixed term is not a product of one-variable integrals
as it stands.

`torusIntegral_andreief_factored` removes that obstacle: expanding `Δ(t)²` over pairs of
permutations makes the integrand a finite sum of products of one-variable functions, and
`ResidueEval.torusIntegral_prod` — Fubini at *arbitrary* centers and radii — turns each summand
into a product of one-variable circle integrals.  A mixed torus integral is therefore a finite
sum of products of circle integrals, each of which is either an outer contour integral or, by
`ResidueEval.circleIntegral_kernelFactor`, an exact residue.

This is also the answer to whether the development should be restated in iterated-residue form.
It should not, and the reason is that the two readings are the same object.  Mathlib carries no
residue calculus at all and no theorem exchanging a residue in one variable with a torus
integral in the others; the tree's only such exchange,
`ResidueEval.tendsto_partialIntegrand_andreief_residue`, is itself proved *through*
`partialIntegrand_andreief`, that is through this same expansion.  An iterated-residue
formalism would therefore consume the expansion rather than avoid it, and would duplicate it.
Factoring once and reading the inner factors as residues gives both the paper's reason for the
vanishing of a repeated-root term — each inner factor is evaluated at a point, so two at the
same root meet the double zero of `Δ(t)²` — and the decay estimate.

`scripts/verify_lean_mixed_term.py` checks the factorization against direct quadrature, the
census of which selections vanish, and the decay rate.

Sorry-free.
-/

open scoped Real BigOperators
open Set Filter Topology MeasureTheory Complex

namespace EdreiClass.MixedTerm

open EdreiClass.ResidueEval

/-- **A mixed torus integral of the Andréief integrand is a finite sum of products of
one-variable circle integrals.**  The centers and radii are arbitrary, so this covers every
configuration `eq:app-packet-extraction` reaches: outer contours, small circles about roots,
and any mixture.  The only hypothesis is that no contour meets a pole. -/
theorem torusIntegral_andreief_factored {k : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    {c : Fin k → ℂ} {r : Fin k → ℝ} (hgood : GoodConfig p A C c r) :
    (∯ t in T(c, r), vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a))
      = ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
            * ∏ a, ∮ z in C(c a, r a), kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m z := by
  have hfun : (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, t a ^ m * pencilSymbol p A C (t a))
      = fun t : Fin k → ℂ => ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
            * ∏ a, kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m (t a) :=
    funext fun t => andreiefIntegrand_eq_sum p A C m t
  rw [hfun]
  exact torusIntegral_sum_smul_prod Finset.univ c r
    (fun q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
    (fun q a => kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m)
    fun q _ a => (differentiableOn_kernelFactor_of_forall _ m (hgood a)).continuousOn

/-- **An inner factor is an exact residue.**  At a variable placed on a small circle about an
isolated simple root, the one-variable factor of `torusIntegral_andreief_factored` evaluates to
`2πi ζ^j ζ^m C(ζ)/H_p'(ζ)` — a point evaluation carrying `|ζ|^m` rather than the
`(|ζ| - ε)^m` a bound over the circle would carry.  This is why the residue variables of a
mixed term must be evaluated rather than estimated. -/
theorem circleIntegral_factor_at_root {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} {ε δ : ℝ}
    (j : ℕ) (m : ℤ) (hε : 0 < ε) (hεδ : ε < δ) (hζ0 : ζ ≠ 0)
    (hroot : (hpPoly p A C).eval ζ = 0) (hd0 : (hpPoly p A C).derivative.eval ζ ≠ 0)
    (hpunct : ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    (∮ z in C(ζ, ε), kernelFactor p A C j m z)
      = 2 * π * I * (ζ ^ j * (ζ ^ m * C.eval ζ / (hpPoly p A C).derivative.eval ζ)) :=
  circleIntegral_kernelFactor j m hε hεδ hζ0 hroot hd0 hpunct

/-- **An outer factor obeys the `ML` bound.**  At a variable left on the circle `|t| = R`, the
one-variable factor is at most `2πR·R^{j+m}·M` where `M` bounds the symbol on that circle —
which `AmplitudeBranch.exists_bound_pencilSymbol_on_sphere` supplies over a compact set of
parameters.  Together with the previous lemma this is what a fixed-radius estimate of a mixed
term consumes. -/
theorem norm_circleIntegral_factor_outer {p : ℂ} {A C : Polynomial ℂ} {R M : ℝ}
    (j : ℕ) (m : ℤ) (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖pencilSymbol p A C z‖ ≤ M) :
    ‖∮ z in C((0 : ℂ), R), kernelFactor p A C j m z‖
      ≤ 2 * π * R * (R ^ ((j : ℤ) + m) * M) := by
  have hbd : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖kernelFactor p A C j m z‖ ≤ R ^ ((j : ℤ) + m) * M := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [kernelFactor, norm_mul, norm_mul, norm_pow, norm_zpow, hz, ← zpow_natCast R j,
      ← mul_assoc, ← zpow_add₀ hR.ne']
    exact mul_le_mul_of_nonneg_left (hM z hz) (zpow_nonneg hR.le _)
  exact circleIntegral.norm_integral_le_of_norm_le_const hR.le hbd

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.MixedTerm.torusIntegral_andreief_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torusIntegral_andreief_factored

/-- info: 'EdreiClass.MixedTerm.norm_circleIntegral_factor_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_circleIntegral_factor_outer

end EdreiClass.MixedTerm
