/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ReversedInverse
import Shields.RingTheory.PowerSeries.LagrangeInversion

/-!
# The dilation equivalence of `cor:scalar-rigidity`

`cor:scalar-rigidity` of `../shields-2026-exterior-sinc-hierarchies.tex` concludes
\[
  \mu_{f,1}=\mu_{g,1}\iff g(ct)=f(t)\ \text{for some } c>0,
\]
and its proof runs through the scalar moments: equality of the measures is equality of the
`m_ℓ`, which is `d₁(f)χ[f] = d₁(g)χ[g]`, which is `h_g(cs) = h_f(s)`.  `ScalarLimit` supplies the
first link — the limit measure's moments are the `m_ℓ`, and `Ξ` is determined by them.  This
module carries the other two, formally, over an arbitrary commutative ring.

The equivalence collapses to one observation.  With `h = Xu` and `χ = Xq` its compositional
inverse, `eq:scalar-moments` reads `m_ℓ = [w^{ℓ-1}](q'p)` with `p = q⁻¹` — a *logarithmic*
derivative.  A dilation multiplies `q` by a constant, and a logarithmic derivative does not see a
constant factor: `(cq)'(cq)⁻¹ = q'q⁻¹` exactly, coefficient by coefficient.  So the moments are
dilation invariant with no computation at all.  Conversely two series with the same logarithmic
derivative differ by a constant, because their quotient has zero derivative — and over a
torsion-free ring a series with zero derivative is its own constant term.

The passage between `χ_g = cχ_f` and `h_f = rescale c h_g` is uniqueness of the compositional
inverse, which `subst_comp_subst` gives in one line: substituting `a` into `χ.subst h = X` turns
the left side into `a` by associativity and the right into `χ`.

## Main results

* `eq_C_of_derivative_eq_zero` — a series with zero derivative is constant.
* `subst_eq_of_subst_eq_X` — **the compositional inverse is unique**.
* `subst_rescale` — substituting into a rescaled series scales the substituted series.
* `inverse_eq_smul_of_rescale`, `rescale_of_inverse_eq_smul` — **`h_f = rescale c h_g` and
  `χ_g = cχ_f` are the same statement**.
* `logDeriv_eq_of_C_mul` — **the scalar moments are dilation invariant**, term by term.
* `C_mul_of_logDeriv_eq` — **and conversely**: equal moments force `χ_g = cχ_f`.
* `moment_eq_iff_exists_dilation` — the two together, which is the equivalence
  `cor:scalar-rigidity` states, with the moments in the form `eq:scalar-moments` gives them.

Sorry-free.
-/

open PowerSeries Shields

namespace ExtSinc

namespace ScalarDilation

export Shields (C_mul_of_logDeriv_eq eq_C_of_derivative_eq_zero inv_eq_of_C_mul
  inverse_eq_smul_of_rescale logDeriv_eq_of_C_mul rescale_of_inverse_eq_smul
  subst_eq_of_subst_eq_X subst_rescale)

/-! ### A series with zero derivative is constant -/

section Constant

variable {A : Type*} [CommRing A] [IsAddTorsionFree A]

end Constant

/-! ### Uniqueness of the compositional inverse -/

section Uniqueness

variable {A : Type*} [CommRing A]

end Uniqueness

/-! ### The dilation on the inverse -/

section Rescale

variable {A : Type*} [CommRing A]

end Rescale

/-! ### The moments do not see the dilation -/

section LogDeriv

variable {A : Type*} [CommRing A]

variable [IsAddTorsionFree A]

end LogDeriv

/-! ### The equivalence -/

section Equivalence

variable {A : Type*} [CommRing A] [IsAddTorsionFree A]

/-- **`cor:scalar-rigidity`'s dilation equivalence**, with the measures replaced by the moments
they determine (`ScalarLimit.exists_scalarLimit` and `ScalarLimit.eq_xiTransform_of_hasSum` are
what make that replacement legitimate at rank one).

The scalar moments of `f` and `g` agree if and only if the symbols differ by a dilation, and the
dilation constant is exhibited: `c = d₁(f)/d₁(g)` read off the constant terms, which is what the
paper's `c = d₁(f)/d₁(g) > 0` says. -/
theorem moment_eq_iff_exists_dilation {uf ug qf qg pf pg : A⟦X⟧}
    (hqf : qf * pf = 1) (hqg : qg * pg = 1)
    (hfr : (X * uf).subst (X * qf) = X) (hfl : (X * qf).subst (X * uf) = X)
    (hgr : (X * ug).subst (X * qg) = X) (hgl : (X * qg).subst (X * ug) = X) :
    (d⁄dX qg * pg = d⁄dX qf * pf) ↔ ∃ c : A, X * uf = rescale c (X * ug) := by
  have hsubqf : HasSubst (X * qf : A⟦X⟧) := hasSubst_X_mul qf
  have hsubuf : HasSubst (X * uf : A⟦X⟧) := hasSubst_X_mul uf
  have hsubug : HasSubst (X * ug : A⟦X⟧) := hasSubst_X_mul ug
  constructor
  · intro hlog
    refine ⟨constantCoeff (qg * pf), ?_⟩
    have hq := C_mul_of_logDeriv_eq hqf hqg hlog
    have hsmul : (constantCoeff (qg * pf)) • (X * qf : A⟦X⟧) = X * qg := by
      rw [smul_eq_C_mul]
      calc C (constantCoeff (qg * pf)) * (X * qf)
          = X * (C (constantCoeff (qg * pf)) * qf) := by ring
        _ = X * qg := by rw [← hq]
    refine rescale_of_inverse_eq_smul hsubqf hsubuf hfl ?_
    rw [hsmul]
    exact hgr
  · rintro ⟨c, hres⟩
    have hsmul : c • (X * qf : A⟦X⟧) = X * qg :=
      inverse_eq_smul_of_rescale hsubqf hsubug hres hfr hgl
    have hq : qg = C c * qf := by
      refine X_mul_cancel ?_
      rw [← hsmul, smul_eq_C_mul]
      ring
    -- `c` is a unit, because both constant terms are
    have hcf : constantCoeff qf * constantCoeff pf = 1 := by
      rw [← map_mul, hqf, map_one]
    have hcg : constantCoeff qg * constantCoeff pg = 1 := by
      rw [← map_mul, hqg, map_one]
    have hcc : constantCoeff qg = c * constantCoeff qf := by
      rw [hq, map_mul, constantCoeff_C]
    have hunit : c * (constantCoeff qf * constantCoeff pg) = 1 := by
      calc c * (constantCoeff qf * constantCoeff pg)
          = (c * constantCoeff qf) * constantCoeff pg := by ring
        _ = 1 := by rw [← hcc, hcg]
    exact logDeriv_eq_of_C_mul hunit hqf hqg hq

end Equivalence

end ScalarDilation

/-! ### Axiom footprint -/

/--
info: 'Shields.subst_eq_of_subst_eq_X' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.subst_eq_of_subst_eq_X

/--
info: 'Shields.logDeriv_eq_of_C_mul' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.logDeriv_eq_of_C_mul

/--
info: 'Shields.C_mul_of_logDeriv_eq' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.C_mul_of_logDeriv_eq

/--
info: 'ExtSinc.ScalarDilation.moment_eq_iff_exists_dilation' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ScalarDilation.moment_eq_iff_exists_dilation

end ExtSinc
