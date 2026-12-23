/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.EdgeBranch
import EdreiClass.EdgeUniform
import EdreiClass.SincEdge

/-!
# The edge lattice with its uniformity discharged

`SincEdge.eventually_exists_root_near_lattice` locates a root of `F i` near each lattice point
`j²𝒞`, and states its uniformity input `hunif` as a hypothesis.  `EdgeUniform` proves exactly that
statement — `tendstoUniformlyOn_edgeProfile`'s conclusion is `hunif` at `L = atTop` — but the two
modules sit on disjoint import branches (`EdgeUniform` over `TwoCluster`, `SincEdge` over
`Transfer`), so nothing had joined them.  This module is that join, and it is the whole content
here: no new analysis, only the composition.

What the composition changes is the hypothesis surface.  Before it, the lattice statement was
conditional on `hunif`, a *uniform convergence assertion about the edge profile* — one of the
paper's own claims.  After it, the conditions are `hθ` and `hreal`, which are respectively the
scaling of the edge coordinate and the identification of the divided-sine ratio with the real
family, both structural inputs supplied at the call site rather than assertions about the limit.

The `0 < a` restriction is the one `SincEdge` already carries and `ZeroCounting` already
supplies: the lattice is instantiated at `a = ((j:ℝ)-δ)²𝒞` with `j ≥ 1` and `δ ≤ 1/2`, so
`a ≥ 𝒞/4 > 0` and the origin is never approached.

Sorry-free.
-/

open Filter Set Topology

namespace EdreiClass

namespace EdgeUniform

/-- **The edge lattice, with the uniform convergence discharged rather than assumed.**

`SincEdge.eventually_exists_root_near_lattice` with its `hunif` supplied by
`tendstoUniformlyOn_edgeProfile`. -/
theorem eventually_exists_root_near_lattice_of_edgeProfile
    {A Lg : ℂ → ℂ} {a' : ℂ} (hA : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0)
    (hLg : HasDerivAt Lg Complex.I 0)
    {F : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → ℂ} {C : ℝ} (hC : 0 < C)
    (hFc : ∀ n, Continuous (F n))
    (hθ : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * θ n x)
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b))
    (hreal : ∀ (n : ℕ) (x : ℝ),
      divSine (edgeProfileFn A Lg n) (θ n x) / divSine (edgeProfileFn A Lg n) 0
        = ((F n x : ℝ) : ℂ))
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ lam, |lam - (j : ℝ) ^ 2 * C| < ε ∧ F n lam = 0 :=
  eventually_exists_root_near_lattice hC hFc
    (fun a b ha =>
      tendstoUniformlyOn_edgeProfile hA hA0 hLg hC ha (hθ a b ha) fun n x _ => hreal n x)
    hj hε

/-! ### Axiom footprint -/

/--
info: 'EdreiClass.EdgeUniform.eventually_exists_root_near_lattice_of_edgeProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_exists_root_near_lattice_of_edgeProfile

/-! ### `hreal` discharged from Schwarz reflection

`tendstoUniformlyOn_edgeProfile` carries `hreal` — that the edge ratio is the complexification
of a real family — as a hypothesis, and `EdgeUniform` records it as the conjugation symmetry
`prop:two-cluster` states.  But `edgeRatio_ofReal` **proves** exactly that from
`EdgeReflective A` and `EdgeReflective Lg`, so `hreal` need not be assumed: the real family is
the real part of the ratio, and the reflection identity is what makes the identification hold.

What is left in the type is `hθ`, the uniform edge scaling, which
`tendstoUniformlyOn_edgeTheta_edgeArg` produces from the `eq:edge-morse` data. -/

/-- The real family the edge ratio complexifies, at a real edge parameter. -/
noncomputable def edgeRealFamily (A Lg : ℂ → ℂ) (θ : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (divSine (edgeProfileFn A Lg n) ((θ n x : ℝ) : ℂ)
    / divSine (edgeProfileFn A Lg n) 0).re

/-- **The edge lattice with both the uniformity and the reality discharged.**

`hunif` comes from `tendstoUniformlyOn_edgeProfile` and `hreal` from `edgeRatio_ofReal`, so the only
analytic hypothesis left is `hθ`.  The derivative of `Lg` at the edge is named once: a second,
unnormalized `HasDerivAt Lg l' 0` alongside `Lg'(0) = i` is redundant by uniqueness.  The
conjugation symmetry enters as `EdgeReflective` rather than as an assumed identity about the
ratio. -/
theorem eventually_exists_root_near_lattice_of_periodic
    {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA' : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLgI : HasDerivAt Lg Complex.I 0)
    (hAr : EdgeReflective A)
    (hLr : ∀ z : ℂ, ∃ c : ℤ, Lg (-z)
      = starRingEnd ℂ (Lg (starRingEnd ℂ z)) + (c : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    {θ : ℕ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hFc : ∀ n, Continuous (edgeRealFamily A Lg θ n))
    (hθ : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn
      (fun (n : ℕ) x => (n : ℂ) * ((θ n x : ℝ) : ℂ))
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b))
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ lam, |lam - (j : ℝ) ^ 2 * C| < ε ∧ edgeRealFamily A Lg θ n lam = 0 :=
  eventually_exists_root_near_lattice_of_edgeProfile hA' hA0 hLgI hC hFc hθ
    (fun n x => edgeRatio_ofReal hA' hLgI
      (edgeProfileFn_reflective_of_periodic n hAr hLr) (θ n x)) hj hε

/-- The on-the-nose form, for an edge where the branch reflects exactly.  It is the special case
`c = 0` of the periodic one, and it is **not** the form to instantiate at the lower edge, where
`𝔯_+(0) < 0` puts the defect at `1 × 2πi`. -/
theorem eventually_exists_root_near_lattice_of_reflective
    {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA' : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLgI : HasDerivAt Lg Complex.I 0)
    (hAr : EdgeReflective A) (hLr : EdgeReflective Lg)
    {θ : ℕ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hFc : ∀ n, Continuous (edgeRealFamily A Lg θ n))
    (hθ : ∀ a b : ℝ, 0 < a → TendstoUniformlyOn
      (fun (n : ℕ) x => (n : ℂ) * ((θ n x : ℝ) : ℂ))
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b))
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ lam, |lam - (j : ℝ) ^ 2 * C| < ε ∧ edgeRealFamily A Lg θ n lam = 0 :=
  eventually_exists_root_near_lattice_of_periodic hA' hA0 hLgI hAr
    (fun z => ⟨0, by simpa using hLr z⟩) hC hFc hθ hj hε

/-! ### Axiom footprint -/

/--
info: 'EdreiClass.EdgeUniform.eventually_exists_root_near_lattice_of_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_exists_root_near_lattice_of_periodic

/--
info: 'EdreiClass.EdgeUniform.eventually_exists_root_near_lattice_of_reflective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_exists_root_near_lattice_of_reflective

/-! ### `hθ` in real form

`tendstoUniformlyOn_edgeTheta_edgeArg` produces the uniform edge scaling with the *complex*
angle `edgeTheta Lg (u n x)`, while the lattice statement wants a real `θ`.  The gap is only
apparent: `TwoCluster.edgeTheta_eq_im` says `edgeTheta` **is** real — it equals
`(Lg u).im - (Lg 0).im` — under a conjugation hypothesis, and at a real argument that
hypothesis is exactly `EdgeReflective Lg`.  So the same reflection that discharged `hreal`
also puts `hθ` in real form, and no new analytic input is needed. -/

/-- Reflectivity makes `Lg 0` real. -/
theorem im_apply_zero_of_reflective {Lg : ℂ → ℂ} (hL : EdgeReflective Lg) : (Lg 0).im = 0 := by
  have h := hL 0
  simp only [neg_zero, map_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- At a real argument, reflectivity supplies the hypothesis `edgeTheta_eq_im` consumes. -/
theorem edgeTheta_conj_of_reflective {Lg : ℂ → ℂ} (hL : EdgeReflective Lg) (u : ℝ) :
    Lg (-((u : ℝ) : ℂ)) - Lg 0 = starRingEnd ℂ (Lg ((u : ℝ) : ℂ) - Lg 0) := by
  have h0 : starRingEnd ℂ (Lg 0) = Lg 0 :=
    Complex.conj_eq_iff_im.mpr (im_apply_zero_of_reflective hL)
  rw [map_sub, h0, hL.ofReal u]

/-- The real edge angle. -/
noncomputable def edgeThetaReal (Lg : ℂ → ℂ) (u : ℝ) : ℝ := (Lg ((u : ℝ) : ℂ)).im - (Lg 0).im

/-- **`edgeTheta` is real at a real argument**, for reflective `Lg`. -/
theorem edgeTheta_ofReal {Lg : ℂ → ℂ} (hL : EdgeReflective Lg) (u : ℝ) :
    edgeTheta Lg ((u : ℝ) : ℂ) = ((edgeThetaReal Lg u : ℝ) : ℂ) :=
  edgeTheta_eq_im (edgeTheta_conj_of_reflective hL u)

/-- **`hθ` in real form**, transported from the complex statement by `edgeTheta_ofReal`. -/
theorem tendstoUniformlyOn_edgeThetaReal {Lg : ℂ → ℂ} (hL : EdgeReflective Lg)
    {u : ℕ → ℝ → ℝ} {C a b : ℝ}
    (h : TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * edgeTheta Lg ((u n x : ℝ) : ℂ))
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b)) :
    TendstoUniformlyOn
      (fun (n : ℕ) x => (n : ℂ) * ((edgeThetaReal Lg (u n x) : ℝ) : ℂ))
      (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b) := by
  refine h.congr (Filter.Eventually.of_forall fun n x _ => ?_)
  change (n : ℂ) * edgeTheta Lg ((u n x : ℝ) : ℂ)
      = (n : ℂ) * ((edgeThetaReal Lg (u n x) : ℝ) : ℂ)
  rw [edgeTheta_ofReal hL]

/-- **The edge lattice with `hθ`, `hunif` and `hreal` all discharged.**  What is left is the
uniform edge scaling in its own `edgeTheta` form — which
`tendstoUniformlyOn_edgeTheta_edgeArg` produces from the `eq:edge-morse` data — and the
derivative data of `A` and `Lg`. -/
theorem eventually_exists_root_near_lattice_of_edgeTheta
    {A Lg : ℂ → ℂ} {a' : ℂ}
    (hA' : HasDerivAt A a' 0) (hA0 : A 0 ≠ 0) (hLgI : HasDerivAt Lg Complex.I 0)
    (hAr : EdgeReflective A) (hLr : EdgeReflective Lg)
    {u : ℕ → ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hFc : ∀ n, Continuous (edgeRealFamily A Lg (fun n x => edgeThetaReal Lg (u n x)) n))
    (hθ : ∀ a b : ℝ, 0 < a →
      TendstoUniformlyOn (fun (n : ℕ) x => (n : ℂ) * edgeTheta Lg ((u n x : ℝ) : ℂ))
        (fun x => ((edgeArg C x : ℝ) : ℂ)) atTop (Icc a b))
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ lam, |lam - (j : ℝ) ^ 2 * C| < ε ∧
      edgeRealFamily A Lg (fun n x => edgeThetaReal Lg (u n x)) n lam = 0 :=
  eventually_exists_root_near_lattice_of_reflective hA' hA0 hLgI hAr hLr hC hFc
    (fun a b ha => tendstoUniformlyOn_edgeThetaReal hLr (hθ a b ha)) hj hε

/-- info: 'EdreiClass.EdgeUniform.edgeTheta_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms edgeTheta_ofReal

/--
info: 'EdreiClass.EdgeUniform.eventually_exists_root_near_lattice_of_edgeTheta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_exists_root_near_lattice_of_edgeTheta

/-! ### Non-vacuity of the edge data

The reflection hypotheses and the derivative normalization are jointly satisfiable, and the
check is not idle: `EdgeReflective Lg` constrains `Lg'(0)`.  Differentiating
`Lg(-x) = conj(Lg x)` along the reals gives `-Lg'(0) = conj(Lg'(0))`, so `Lg'(0)` must be purely
imaginary — which `Lg'(0) = i` is.  Had the normalization been real and nonzero the bundle would
have been empty and every result above vacuous. -/

/-- **The edge data hypotheses are jointly satisfiable**, by `A ≡ 1` and `Lg z = iz`. -/
theorem exists_edge_data :
    ∃ A Lg : ℂ → ℂ, EdgeReflective A ∧ EdgeReflective Lg ∧ A 0 ≠ 0 ∧
      HasDerivAt Lg Complex.I 0 ∧ HasDerivAt A 0 0 := by
  refine ⟨fun _ => 1, fun z => Complex.I * z, fun z => by simp, fun z => ?_, one_ne_zero,
    ?_, hasDerivAt_const _ _⟩
  · rw [map_mul, Complex.conj_I, Complex.conj_conj]
    ring
  · simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I

/-- Reflectivity forces the derivative at the edge to be purely imaginary. -/
theorem im_deriv_of_reflective {Lg : ℂ → ℂ} {l' : ℂ} (hL : EdgeReflective Lg)
    (hd : HasDerivAt Lg l' 0) : -l' = starRingEnd ℂ l' := by
  have hneg : HasDerivAt (fun y : ℝ => Lg (-((y : ℝ) : ℂ))) (-l') 0 := by
    have h0 : HasDerivAt (fun z : ℂ => Lg (-z)) (-l') 0 := by
      have hdv0 : HasDerivAt Lg l' (-(0 : ℂ)) := by rw [neg_zero]; exact hd
      refine (hdv0.comp 0 ((hasDerivAt_id' (x := (0 : ℂ))).neg)).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun z : ℂ => Lg (-z)) (-l') (((0 : ℝ) : ℂ)) := by simpa using h0
    exact h1.comp_ofReal
  have hconj : HasDerivAt (fun y : ℝ => starRingEnd ℂ (Lg ((y : ℝ) : ℂ)))
      (starRingEnd ℂ l') 0 := by
    have hg : HasDerivAt (fun y : ℝ => Lg ((y : ℝ) : ℂ)) l' 0 := by
      have h0 : HasDerivAt Lg l' (((0 : ℝ) : ℂ)) := by simpa using hd
      exact h0.comp_ofReal
    have h := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
    simpa [Function.comp_def] using h
  have hfun : (fun y : ℝ => Lg (-((y : ℝ) : ℂ)))
      = fun y : ℝ => starRingEnd ℂ (Lg ((y : ℝ) : ℂ)) := funext fun y => hL.ofReal y
  exact (hfun ▸ hneg).unique hconj

/-- info: 'EdreiClass.EdgeUniform.exists_edge_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_edge_data

/-- info: 'EdreiClass.EdgeUniform.im_deriv_of_reflective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms im_deriv_of_reflective

end EdgeUniform

end EdreiClass
