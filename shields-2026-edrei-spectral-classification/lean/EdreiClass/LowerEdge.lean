/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.EdgeResidues

/-!
# The lower sinc edge, by exterior duality

Formalizes `shields-2026-edrei-spectral-classification.tex`, §9 «Generic bi-infinite bands
and two sinc edges» (`thm:two-sinc`, `eq:root-lower`, `eq:density-lower`,
`eq:sinc-lower`), and §4 «Exact exterior Edrei duality» (`eq:dual-symbol`,
`cor:zero-reflection`).

`SincEdge` treats one edge.  Everything it proves about the limiting profile is stated for
an abstract edge constant `𝒞 > 0` — `edgeProfile`, `edge_zero_iff`,
`eventually_exists_root_near_lattice`, `limit_zero_of_tendstoUniformlyOn` — so it applies
verbatim at `𝒞_{k,-}`, and none of it needs redoing here.  What is genuinely lower-edge is
the transport, and the paper's route is exterior duality: `f^∨(t) = 1/f(-t)` reflects the
band, the endpoints, and the zero indices, and `eq:root-lower` for `f` is `eq:root-upper`
for `f^∨`.

## The two constants

The duality `t ↦ -t` is an involution on critical points, `p ↦ 1-p` on parameters.  At a
negative critical point `τ` of `f`:

* `iteratedDeriv_two_dualSymbol` — `(f^∨)''(-τ) = -f''(τ)/f(τ)²`, and
* `iteratedDeriv_three_dualSymbol` — `(f^∨)'''(-τ) = f'''(τ)/f(τ)²`,

both at a critical point, from `(f^∨(t))·f(-t) = 1` differentiated three times.  Then

* `scaleConst_duality` — **`𝒞_{k,-}^f = 𝒞_{k,+}^{f^∨}`**.  `eq:Cpm` gives the lower edge
  the opposite sign, and the sign is supplied exactly by the inversion: the factor
  `(1-p_*)²/f(τ)² = p_*²` with `p_* = 1/(1-f(τ))` is what makes the two expressions equal.
* `betaShift_duality` — **`β_{k,-}^f = β_{k,+}^{f^∨}`**, the closing sentence of
  `thm:two-sinc`.  Term by term: `τf'''/(3f'')` is invariant because both the sign of `τ`
  and the sign of `f'''/f''` flip, and `2τ ∑(τ - t_ν)^{-1}` is invariant because the inner
  branches reflect with `τ`.

## `eq:root-lower`

* `root_lower_of_root_upper` — **the transport itself.**  With `cor:zero-reflection`
  `ρ_{n,j}^{f} = 1 - ρ_{n,n-k+1-j}^{f^∨}` (`EdreiDuality.roots_reflect` is its
  polynomial-level source) and the endpoint reflection `p_{k,-}^f = 1 - p_{k,+}^{f^∨}`,
  the lower-edge deviation of `f` **equals** the upper-edge deviation of `f^∨`:
  `ρ_{n,n-k+1-j}^f - p_{k,-}^f = p_{k,+}^{f^∨} - ρ_{n,j}^{f^∨}`.
  An identity, with no error term and no asymptotics.
* `root_lower_expansion` — `eq:root-lower` itself, obtained by substituting
  `eq:root-upper` for `f^∨` into that identity.  The remainder rides along untouched, so
  the `O_{k,j}(n^{-4})` of `eq:root-upper` is the `O_{k,j}(n^{-4})` of `eq:root-lower`.

## What this does not close

`eq:sinc-lower` and `eq:density-lower` are **not** transported here, and the obstruction is
not duality.  `SincEdge` carries `eq:sinc-upper` as the hypothesis `hunif` because the
microscopic limit is unproved (`TwoCluster` reduces it to local uniformity in `λ`); duality
would carry a *proved* `eq:sinc-upper` to `eq:sinc-lower`, and carries a hypothesis to a
hypothesis, which buys nothing.  The transport above is stated at the level of the zeros
for exactly that reason: `cor:zero-reflection` is proved (`EdreiDuality.roots_reflect`),
so the zero-level statement is unconditional, while `eq:root-upper` enters
`root_lower_expansion` as a hypothesis, precisely as `eq:sinc-upper` enters `SincEdge`.

`scripts/verify_lower_edge_duality.py` checks the two constant identities and the index
reflection numerically on rational symbols.

Sorry-free.
-/

open Set Filter Topology

namespace EdreiClass

namespace LowerEdge

/-! ## The dual symbol and its derivatives at a critical point -/

/-- Paper `eq:dual-symbol` — `f^∨(t) = 1/f(-t)`. -/
noncomputable def dualSymbol (f : ℂ → ℂ) (t : ℂ) : ℂ := (f (-t))⁻¹

@[simp] theorem dualSymbol_apply (f : ℂ → ℂ) (t : ℂ) : dualSymbol f t = (f (-t))⁻¹ := rfl

/-- `f^∨(t) f(-t) = 1` near `-τ`, which is the identity every derivative below comes
from. -/
private theorem eventually_dual_mul {f : ℂ → ℂ} {τ : ℂ} (hf : AnalyticAt ℂ f τ)
    (hfne : f τ ≠ 0) : ∀ᶠ t in 𝓝 (-τ), dualSymbol f t * f (-t) = 1 := by
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝 (-τ)) (𝓝 τ) := by
    simpa using (continuous_neg (G := ℂ)).tendsto (-τ)
  filter_upwards [hneg.eventually (hf.continuousAt.eventually_ne hfne)] with t ht
  exact inv_mul_cancel₀ ht

/-- The three differentiations of `f^∨(t) f(-t) = 1`, with the reflected derivatives of
`t ↦ f(-t)` — which alternate in sign — folded in. -/
private theorem dual_chain {f : ℂ → ℂ} {τ : ℂ} (hf : AnalyticAt ℂ f τ) (hfne : f τ ≠ 0) :
    (∀ᶠ t in 𝓝 (-τ), deriv (dualSymbol f) t * f (-t)
        + dualSymbol f t * -deriv f (-t) = 0) ∧
      (∀ᶠ t in 𝓝 (-τ), deriv (deriv (dualSymbol f)) t * f (-t)
        + 2 * (deriv (dualSymbol f) t * -deriv f (-t))
        + dualSymbol f t * deriv (deriv f) (-t) = 0) ∧
      (∀ᶠ t in 𝓝 (-τ), deriv (deriv (deriv (dualSymbol f))) t * f (-t)
        + 3 * (deriv (deriv (dualSymbol f)) t * -deriv f (-t))
        + 3 * (deriv (dualSymbol f) t * deriv (deriv f) (-t))
        + dualSymbol f t * -deriv (deriv (deriv f)) (-t) = 0) := by
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝 (-τ)) (𝓝 τ) := by
    simpa using (continuous_neg (G := ℂ)).tendsto (-τ)
  have hfn : ∀ᶠ t in 𝓝 (-τ), AnalyticAt ℂ f (-t) := hneg.eventually hf.eventually_analyticAt
  have hda : ∀ᶠ t in 𝓝 (-τ), AnalyticAt ℂ (dualSymbol f) t := by
    have hg : AnalyticAt ℂ (fun v : ℂ => f (-v)) (-τ) := by
      refine AnalyticAt.comp (g := f) (f := fun v : ℂ => -v) ?_ (analyticAt_id.neg)
      rwa [neg_neg]
    have h : AnalyticAt ℂ (fun v : ℂ => (f (-v))⁻¹) (-τ) := hg.inv (by rwa [neg_neg])
    exact h.eventually_analyticAt
  have E0 : (fun t => dualSymbol f t * f (-t)) =ᶠ[𝓝 (-τ)] fun _ => (1 : ℂ) :=
    eventually_dual_mul hf hfne
  -- level 1
  have L1 : ∀ᶠ t in 𝓝 (-τ), deriv (fun v => dualSymbol f v * f (-v)) t
      = deriv (dualSymbol f) t * f (-t) + dualSymbol f t * -deriv f (-t) := by
    filter_upwards [hda, hfn] with t ht hft
    have hgd : HasDerivAt (fun v : ℂ => f (-v)) (-deriv f (-t)) t := by
      refine (hft.differentiableAt.hasDerivAt.comp t
        (hasDerivAt_id' (x := t)).neg).congr_deriv ?_
      ring
    exact (ht.differentiableAt.hasDerivAt.fun_mul hgd).deriv
  have E1 : ∀ᶠ t in 𝓝 (-τ), deriv (dualSymbol f) t * f (-t)
      + dualSymbol f t * -deriv f (-t) = 0 := by
    filter_upwards [Filter.EventuallyEq.deriv E0, L1] with t ha hb
    rw [← hb, ha, deriv_const]
  -- level 2
  have L2 : ∀ᶠ t in 𝓝 (-τ), deriv (fun v => deriv (dualSymbol f) v * f (-v)
        + dualSymbol f v * -deriv f (-v)) t
      = deriv (deriv (dualSymbol f)) t * f (-t)
        + 2 * (deriv (dualSymbol f) t * -deriv f (-t))
        + dualSymbol f t * deriv (deriv f) (-t) := by
    filter_upwards [hda, hfn] with t ht hft
    have hgd : HasDerivAt (fun v : ℂ => f (-v)) (-deriv f (-t)) t := by
      refine (hft.differentiableAt.hasDerivAt.comp t
        (hasDerivAt_id' (x := t)).neg).congr_deriv ?_
      ring
    have hgd2 : HasDerivAt (fun v : ℂ => -deriv f (-v)) (deriv (deriv f) (-t)) t := by
      refine ((hft.deriv.differentiableAt.hasDerivAt.comp t
        (hasDerivAt_id' (x := t)).neg).fun_neg).congr_deriv ?_
      ring
    have h : HasDerivAt (fun v : ℂ => deriv (dualSymbol f) v * f (-v)
          + dualSymbol f v * -deriv f (-v))
        ((deriv (deriv (dualSymbol f)) t * f (-t)
            + deriv (dualSymbol f) t * -deriv f (-t))
          + (deriv (dualSymbol f) t * -deriv f (-t)
            + dualSymbol f t * deriv (deriv f) (-t))) t :=
      (ht.deriv.differentiableAt.hasDerivAt.fun_mul hgd).fun_add
        (ht.differentiableAt.hasDerivAt.fun_mul hgd2)
    rw [h.deriv]; ring
  have E2 : ∀ᶠ t in 𝓝 (-τ), deriv (deriv (dualSymbol f)) t * f (-t)
      + 2 * (deriv (dualSymbol f) t * -deriv f (-t))
      + dualSymbol f t * deriv (deriv f) (-t) = 0 := by
    filter_upwards [Filter.EventuallyEq.deriv E1, L2] with t ha hb
    rw [← hb, ha, deriv_const]
  -- level 3
  have L3 : ∀ᶠ t in 𝓝 (-τ), deriv (fun v => deriv (deriv (dualSymbol f)) v * f (-v)
        + 2 * (deriv (dualSymbol f) v * -deriv f (-v))
        + dualSymbol f v * deriv (deriv f) (-v)) t
      = deriv (deriv (deriv (dualSymbol f))) t * f (-t)
        + 3 * (deriv (deriv (dualSymbol f)) t * -deriv f (-t))
        + 3 * (deriv (dualSymbol f) t * deriv (deriv f) (-t))
        + dualSymbol f t * -deriv (deriv (deriv f)) (-t) := by
    filter_upwards [hda, hfn] with t ht hft
    have hgd : HasDerivAt (fun v : ℂ => f (-v)) (-deriv f (-t)) t := by
      refine (hft.differentiableAt.hasDerivAt.comp t
        (hasDerivAt_id' (x := t)).neg).congr_deriv ?_
      ring
    have hgd2 : HasDerivAt (fun v : ℂ => -deriv f (-v)) (deriv (deriv f) (-t)) t := by
      refine ((hft.deriv.differentiableAt.hasDerivAt.comp t
        (hasDerivAt_id' (x := t)).neg).fun_neg).congr_deriv ?_
      ring
    have hgd3 : HasDerivAt (fun v : ℂ => deriv (deriv f) (-v))
        (-deriv (deriv (deriv f)) (-t)) t := by
      refine (hft.deriv.deriv.differentiableAt.hasDerivAt.comp t
        (hasDerivAt_id' (x := t)).neg).congr_deriv ?_
      ring
    have h : HasDerivAt (fun v : ℂ => deriv (deriv (dualSymbol f)) v * f (-v)
          + 2 * (deriv (dualSymbol f) v * -deriv f (-v))
          + dualSymbol f v * deriv (deriv f) (-v))
        (((deriv (deriv (deriv (dualSymbol f))) t * f (-t)
              + deriv (deriv (dualSymbol f)) t * -deriv f (-t))
            + 2 * (deriv (deriv (dualSymbol f)) t * -deriv f (-t)
              + deriv (dualSymbol f) t * deriv (deriv f) (-t)))
          + (deriv (dualSymbol f) t * deriv (deriv f) (-t)
            + dualSymbol f t * -deriv (deriv (deriv f)) (-t))) t :=
      ((ht.deriv.deriv.differentiableAt.hasDerivAt.fun_mul hgd).fun_add
        ((ht.deriv.differentiableAt.hasDerivAt.fun_mul hgd2).const_mul 2)).fun_add
        (ht.differentiableAt.hasDerivAt.fun_mul hgd3)
    rw [h.deriv]; ring
  have E3 : ∀ᶠ t in 𝓝 (-τ), deriv (deriv (deriv (dualSymbol f))) t * f (-t)
      + 3 * (deriv (deriv (dualSymbol f)) t * -deriv f (-t))
      + 3 * (deriv (dualSymbol f) t * deriv (deriv f) (-t))
      + dualSymbol f t * -deriv (deriv (deriv f)) (-t) = 0 := by
    filter_upwards [Filter.EventuallyEq.deriv E2, L3] with t ha hb
    rw [← hb, ha, deriv_const]
  exact ⟨E1, E2, E3⟩

/-- **The dual symbol has the same critical points, reflected.**  `(f^∨)'(-τ) = 0` when
`f'(τ) = 0`. -/
theorem deriv_dualSymbol_eq_zero {f : ℂ → ℂ} {τ : ℂ} (hf : AnalyticAt ℂ f τ)
    (hfne : f τ ≠ 0) (hcrit : deriv f τ = 0) : deriv (dualSymbol f) (-τ) = 0 := by
  obtain ⟨E1, -, -⟩ := dual_chain hf hfne
  have h := E1.self_of_nhds
  rw [neg_neg, hcrit] at h
  simpa [hfne] using h

/-- **`eq:Cpm` under duality, second derivative.**  `(f^∨)''(-τ) = -f''(τ)/f(τ)²` at a
critical point. -/
theorem iteratedDeriv_two_dualSymbol {f : ℂ → ℂ} {τ : ℂ} (hf : AnalyticAt ℂ f τ)
    (hfne : f τ ≠ 0) (hcrit : deriv f τ = 0) :
    deriv (deriv (dualSymbol f)) (-τ) = -deriv (deriv f) τ / f τ ^ 2 := by
  obtain ⟨-, E2, -⟩ := dual_chain hf hfne
  have h := E2.self_of_nhds
  rw [neg_neg, hcrit, dualSymbol_apply, neg_neg] at h
  field_simp at h ⊢
  linear_combination h

/-- **`eq:beta-shift` under duality, third derivative.**  `(f^∨)'''(-τ) = f'''(τ)/f(τ)²`
at a critical point. -/
theorem iteratedDeriv_three_dualSymbol {f : ℂ → ℂ} {τ : ℂ} (hf : AnalyticAt ℂ f τ)
    (hfne : f τ ≠ 0) (hcrit : deriv f τ = 0) :
    deriv (deriv (deriv (dualSymbol f))) (-τ) = deriv (deriv (deriv f)) τ / f τ ^ 2 := by
  obtain ⟨-, -, E3⟩ := dual_chain hf hfne
  have h := E3.self_of_nhds
  rw [neg_neg, hcrit, dualSymbol_apply, neg_neg,
    deriv_dualSymbol_eq_zero hf hfne hcrit] at h
  field_simp at h ⊢
  linear_combination h

/-! ## The two edge constants under duality -/

/-- **`𝒞_{k,-}^f = 𝒞_{k,+}^{f^∨}`.**  `eq:Cpm` gives the lower edge the opposite sign,
and with `p_* = 1/(1-c)`, `c = f(τ) < 0`, the dual data `(1-p_*, -τ, -f''(τ)/c²)` produce
the same number: `(1-p_*)²/c² = p_*²` is the whole of it. -/
theorem scaleConst_duality {c f2 tau : ℝ} (hc : c ≠ 1) (hcne : c ≠ 0) :
    scaleConst (1 - (1 - c)⁻¹) (-tau) (-f2 / c ^ 2) = -scaleConst ((1 - c)⁻¹) tau f2 := by
  have h1 : (1 : ℝ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  rw [scaleConst, scaleConst]
  field_simp
  ring

/-- **`β_{k,-}^f = β_{k,+}^{f^∨}`**, the closing sentence of `thm:two-sinc`.  Both terms of
`eq:beta-shift` are invariant: `τ f'''/(3f'')` because the sign of `τ` and the sign of
`f'''/f''` both flip, and `2τ ∑(τ - t_ν)^{-1}` because the inner branches reflect with
`τ`. -/
theorem betaShift_duality {ι : Type*} (k : ℕ) (t : ι → ℂ) (s : Finset ι)
    {τ f2 f3 c : ℂ} (hc : c ≠ 0) (hf2 : f2 ≠ 0) :
    EdgeResidues.betaShift k (-τ) (-f2 / c ^ 2) (f3 / c ^ 2) (fun ν => -t ν) s
      = EdgeResidues.betaShift k τ f2 f3 t s := by
  rw [EdgeResidues.betaShift, EdgeResidues.betaShift]
  have hterm : (-τ) * (f3 / c ^ 2) / (3 * (-f2 / c ^ 2)) = τ * f3 / (3 * f2) := by
    field_simp
  have hsum : ∀ ν ∈ s, (-τ - -t ν)⁻¹ = -(τ - t ν)⁻¹ := by
    intro ν _
    rw [show -τ - -t ν = -(τ - t ν) by ring, inv_neg]
  rw [hterm, Finset.sum_congr rfl hsum, Finset.sum_neg_distrib]
  ring

/-! ## `eq:root-lower` -/

/-- **`eq:root-lower`, the transport.**  `cor:zero-reflection` reflects the zero indices
and the band endpoints reflect with them, so the lower-edge deviation of `f` **equals** the
upper-edge deviation of `f^∨`.  An identity: no error term, no asymptotics, nothing about
the sinc profile. -/
theorem root_lower_of_root_upper {ρ ρd : ℕ → ℕ → ℝ} {pm pp : ℝ} {k n j : ℕ}
    (hrefl : ∀ n i : ℕ, ρ n i = 1 - ρd n (n - k + 1 - i))
    (hend : pm = 1 - pp) (hj : j ≤ n - k + 1) :
    ρ n (n - k + 1 - j) - pm = pp - ρd n j := by
  rw [hrefl n (n - k + 1 - j), hend, Nat.sub_sub_self hj]
  ring

/-- **`eq:root-lower`.**  Substituting `eq:root-upper` for `f^∨` into the transport gives
`ρ_{n,n-k+1-j}^{(k)} - p_{k,-} = j²𝒞_{k,-}/(n + β_{k,-})² + O_{k,j}(n^{-4})`.  The
remainder is carried through untouched, so the two `O(n^{-4})` are the same object. -/
theorem root_lower_expansion {ρ ρd : ℕ → ℕ → ℝ} {pm pp C beta rem : ℝ} {k n j : ℕ}
    (hrefl : ∀ n i : ℕ, ρ n i = 1 - ρd n (n - k + 1 - i))
    (hend : pm = 1 - pp) (hj : j ≤ n - k + 1)
    (hupper : pp - ρd n j = (j : ℝ) ^ 2 * C / ((n : ℝ) + beta) ^ 2 + rem) :
    ρ n (n - k + 1 - j) - pm = (j : ℝ) ^ 2 * C / ((n : ℝ) + beta) ^ 2 + rem := by
  rw [root_lower_of_root_upper hrefl hend hj, hupper]

end LowerEdge

/-! ## Axiom footprint

The guards of `EdreiClass.AxiomCheck` for the declarations of this module. -/

/-- info: 'EdreiClass.LowerEdge.iteratedDeriv_two_dualSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LowerEdge.iteratedDeriv_two_dualSymbol

/-- info: 'EdreiClass.LowerEdge.iteratedDeriv_three_dualSymbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LowerEdge.iteratedDeriv_three_dualSymbol

/-- info: 'EdreiClass.LowerEdge.scaleConst_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LowerEdge.scaleConst_duality

/-- info: 'EdreiClass.LowerEdge.betaShift_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LowerEdge.betaShift_duality

/-- info: 'EdreiClass.LowerEdge.root_lower_of_root_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LowerEdge.root_lower_of_root_upper

/-- info: 'EdreiClass.LowerEdge.root_lower_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LowerEdge.root_lower_expansion

end EdreiClass
