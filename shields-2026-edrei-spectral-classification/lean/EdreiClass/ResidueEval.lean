/-
# The per-assignment residue evaluation at general rank

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`prop:app-local-extraction`, `eq:app-packet-extraction`,
`eq:app-A-H`, `eq:app-residue-cancellation`) and §7 (`prop:root-subset`, `eq:root-subset`).

`LocalFactor.circleIntegralPow_eq_rootTerm_sum` reduces the residue evaluation `hres` of
`AndreiefRep.det_staircase_eq_root_subset` to three inputs: the one-variable deformation at
every outer radius, one small-circle evaluation per assignment `v : Fin k → Fin N` of contour
variables to roots, and the vanishing of the terms leaving a variable on the outer contour.
`LocalFactor.smallCircle_rank_one` discharges the middle one at `k = 1`.
`torusIntegral_andreief_smallCircle` discharges it at every `k`, so `hres` now rests on the
deformation and the tail alone.

The route is not a `k`-variable residue theorem, which Mathlib has no substrate for.  It
factors the problem into one-variable residues instead, and what makes that possible is that
the only coupling between the variables of `eq:app-andreief` is the Vandermonde square.

* **`Δ(t)^2` is a finite sum of products of one-variable monomials.**  Squaring the Leibniz
  expansion of the alternant of `lem:andreief` gives `sum_sign_prod_pow_sq`, a sum over pairs
  of permutations `(σ,τ)` whose summand is `∏_a t_a^{σ(a)+τ(a)}`.  So the integrand of
  `eq:app-andreief` is a finite sum of products of one-variable functions.
* **A product of one-variable functions integrates over a polytorus to the product of its
  circle integrals.**  `torusIntegral_prod` is Fubini at arbitrary centers and radii, proved
  from `MeasureTheory.integral_fintype_prod_eq_prod` after the angular box is written as a
  product of intervals; `AndreiefRep.circleIntegralPow_prod` is the case of a common center
  and radius, which the small circles of `eq:app-packet-extraction` are not.
* **Each factor is a simple pole**, so `LocalFactor.circleIntegral_of_simplePole` evaluates
  its circle integral to `2πi` times `ζ^j ζ^m C(ζ)/∂_tH_p(ζ)`, and
  `eq:app-residue-cancellation` turns that into `ζ^m/(p f'(ζ))`.
* **Resumming reassembles `Δ(ζ∘v)^2`** through the same expansion read at the center vector.

The hypotheses are per root rather than per variable, so the assignment is arbitrary: one
that repeats a root is covered, and both sides then vanish with `Δ(ζ∘v)^2`.  That is what
makes `hsmall` dischargeable for every `v : Fin k → Fin N` and not only the injective ones.

The isolation of each root inside a punctured disc of radius above the small circle is
available as a theorem rather than only as a hypothesis: the zeros of a nonzero polynomial
pencil are finite in number, so `exists_uniform_isolation_radius` produces one radius serving
the whole packet, and `exists_radius_smallCircle_eval` restates the evaluation with no contour
hypothesis left in it.

The same expansion settles the regularity `Closures.DeformStep` was left waiting on.
Integrating out every contour but the `a`-th leaves a **finite linear combination of the
one-variable factors** `kernelFactor`, whose coefficients are the frozen contour integrals:
`partialIntegrand_andreief`.  Holomorphy off the origin and the zeros of `H_p`, the simple
pole at each root with its residue, the punctured disc about a root, and torus integrability
all follow from the corresponding statements about one factor, and
`torusIntegral_deform_andreief` assembles them into one deformation of one variable — one
field of `Closures.DeformStep` for the integrand of `eq:app-andreief`, under the hypotheses of
`prop:app-local-extraction`.

`Closures.DeformStep` quantifies its frozen contours over `Closures.MixedConfig`, the three
circles `eq:app-packet-extraction` puts a variable on, and those are exactly the
configurations `torusIntegral_deform_andreief` covers: `DeformAndreief.deformStep_andreief`
assembles the two.  The restriction is not a convenience — a frozen contour through a zero of
`H_p` carries a non-integrable singularity, every torus integral in the identity collapses to
the Bochner value of a non-integrable function, and what the identity would then assert is not
the deformation `eq:app-packet-extraction` states.  The tail hypothesis `htail` is untouched
here.

`scripts/verify_lean_residue_eval.py` checks the evaluation at `k = 1, 2, 3` for injective and
repeating assignments, the `(σ,τ)` expansion of `Δ^2` through `k = 4`, polytorus Fubini at
mixed centers and radii, `eq:app-residue-cancellation`, and the failure mode of a circle
enlarged until it encloses a second root.

Sorry-free.
-/
import Mathlib
import EdreiClass.AndreiefRep
import EdreiClass.Deformation
import EdreiClass.Closures
import EdreiClass.LocalFactor

open Filter Topology Set MeasureTheory Complex
open scoped Real

namespace EdreiClass.ResidueEval

/-! ### Fubini on a polytorus -/

/-- The interval of angles the torus integral runs over is a product of intervals. -/
theorem restrict_Icc_eq_pi (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (Set.Icc (0 : Fin k → ℝ) fun _ => 2 * π)
      = Measure.pi fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Icc 0 (2 * π)) := by
  rw [← Set.pi_univ_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  simp

theorem isCompact_angleBox (k : ℕ) :
    IsCompact (Set.Icc (0 : Fin k → ℝ) fun _ => 2 * π) := by
  rw [← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The `a`-th coordinate of the torus parametrization is the circle parametrization. -/
theorem torusMap_apply' {k : ℕ} (c : Fin k → ℂ) (r : Fin k → ℝ) (θ : Fin k → ℝ) (a : Fin k) :
    torusMap c r θ a = circleMap (c a) (r a) (θ a) := rfl

/-- **Fubini on a polytorus.**  A product of one-variable functions integrates to the product
of the one-variable circle integrals, at arbitrary centers and radii.  `AndreiefRep`'s
`circleIntegralPow_prod` is the case of a common center `0` and a common radius; the small
circles of `eq:app-packet-extraction` need one center and one radius per variable. -/
theorem torusIntegral_prod {k : ℕ} (c : Fin k → ℂ) (r : Fin k → ℝ) (f : Fin k → ℂ → ℂ) :
    (∯ t in T(c, r), ∏ a, f a (t a)) = ∏ a, ∮ z in C(c a, r a), f a z := by
  have hstep : (∯ t in T(c, r), ∏ a, f a (t a))
      = ∫ θ : Fin k → ℝ,
          ∏ a, deriv (circleMap (c a) (r a)) (θ a) * f a (circleMap (c a) (r a) (θ a))
          ∂(volume.restrict (Set.Icc (0 : Fin k → ℝ) fun _ => 2 * π)) := by
    rw [torusIntegral]
    refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    rw [smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [torusMap_apply', deriv_circleMap]
    simp [circleMap]
  rw [hstep, restrict_Icc_eq_pi k,
    integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun (a : Fin k) (x : ℝ) =>
        deriv (circleMap (c a) (r a)) x * f a (circleMap (c a) (r a) x))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [circleIntegral_def_Icc]
  simp only [smul_eq_mul]

/-- A function continuous on a polytorus is torus integrable. -/
theorem torusIntegrable_of_continuousOn {k : ℕ} {F : (Fin k → ℂ) → ℂ} {c : Fin k → ℂ}
    {r : Fin k → ℝ} (hF : ContinuousOn F (Set.univ.pi fun a => Metric.sphere (c a) |r a|)) :
    TorusIntegrable F c r := by
  refine ContinuousOn.integrableOn_compact (isCompact_angleBox k) ?_
  refine hF.comp (Continuous.continuousOn ?_) fun θ _ a _ => circleMap_mem_sphere' (c a) (r a) _
  exact continuous_pi fun a => (continuous_circleMap (c a) (r a)).comp (continuous_apply a)

/-- A product of one-variable functions, each continuous on its own circle, is torus
integrable. -/
theorem torusIntegrable_prod {k : ℕ} {c : Fin k → ℂ} {r : Fin k → ℝ} {f : Fin k → ℂ → ℂ}
    (hf : ∀ a, ContinuousOn (f a) (Metric.sphere (c a) |r a|)) :
    TorusIntegrable (fun t => ∏ a, f a (t a)) c r := by
  refine torusIntegrable_of_continuousOn (continuousOn_finsetProd _ fun a _ => ?_)
  exact (hf a).comp (continuous_apply a).continuousOn fun t ht => ht a (Set.mem_univ a)

/-- The torus integral of a finite sum is the sum of the torus integrals. -/
theorem torusIntegral_finset_sum {k : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin k → ℂ) → ℂ}
    {c : Fin k → ℂ} {r : Fin k → ℝ} (h : ∀ i ∈ s, TorusIntegrable (F i) c r) :
    (∯ t in T(c, r), ∑ i ∈ s, F i t) = ∑ i ∈ s, ∯ t in T(c, r), F i t := by
  simp only [torusIntegral, Finset.smul_sum]
  exact MeasureTheory.integral_finsetSum s fun i hi => (h i hi).function_integrable

/-- **The shape the Andréief integrand takes on a polytorus.**  A finite weighted sum of
products of one-variable functions integrates term by term, each term to the product of its
one-variable circle integrals. -/
theorem torusIntegral_sum_smul_prod {k : ℕ} {ι : Type*} (s : Finset ι) (c : Fin k → ℂ)
    (r : Fin k → ℝ) (w : ι → ℂ) (f : ι → Fin k → ℂ → ℂ)
    (hf : ∀ i ∈ s, ∀ a, ContinuousOn (f i a) (Metric.sphere (c a) |r a|)) :
    (∯ t in T(c, r), ∑ i ∈ s, w i * ∏ a, f i a (t a))
      = ∑ i ∈ s, w i * ∏ a, ∮ z in C(c a, r a), f i a z := by
  rw [torusIntegral_finset_sum (F := fun i t => w i * ∏ a, f i a (t a)) s
    fun i hi => (torusIntegrable_prod (hf i hi)).const_mul (w i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusIntegral_const_mul, torusIntegral_prod]

/-! ### The Vandermonde square as a sum of products of monomials -/

/-- **`Δ(u)^2` is a finite sum of products of one-variable monomials.**  Squaring the Leibniz
expansion of the alternant of `lem:andreief` gives a sum over pairs of permutations whose
summands are products over the variables, which is what makes the `k`-fold small circle of
`eq:app-packet-extraction` factor. -/
theorem sum_sign_prod_pow_sq {k : ℕ} (u W : Fin k → ℂ) :
    (∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
          * ∏ a, u a ^ ((q.1 a : ℕ) + (q.2 a : ℕ)) * W a)
      = vandermondeProd u ^ 2 * ∏ a, W a := by
  have hterm : ∀ σ τ : Equiv.Perm (Fin k),
      (∏ a, u a ^ ((σ a : ℕ) + (τ a : ℕ)) * W a)
        = (∏ a, u a ^ (σ a : ℕ)) * (∏ a, u a ^ (τ a : ℕ)) * ∏ a, W a := by
    intro σ τ
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [pow_add]
  rw [Fintype.sum_prod_type]
  calc (∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ))
          * ∏ a, u a ^ ((σ a : ℕ) + (τ a : ℕ)) * W a)
      = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ((((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a, u a ^ (σ a : ℕ))
            * (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ a, u a ^ (τ a : ℕ))) * ∏ a, W a := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [hterm σ τ]; ring
    _ = ((∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a, u a ^ (σ a : ℕ))
          * ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ a, u a ^ (τ a : ℕ))
          * ∏ a, W a := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm
    _ = vandermondeProd u ^ 2 * ∏ a, W a := by rw [sum_sign_prod_pow u]; ring

/-! ### The one-variable factor of the Andréief integrand -/

/-- The one-variable factor a term of the expansion carries in the variable `t_a`: a monomial
from `Δ(t)^2`, the common power `t_a^{-n-k}`, and the symbol `F_p = C/H_p`. -/
noncomputable def kernelFactor (p : ℂ) (A C : Polynomial ℂ) (j : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  z ^ j * (z ^ m * pencilSymbol p A C z)

/-- The factor is holomorphic on any set avoiding the origin and the zeros of `H_p`. -/
theorem differentiableOn_kernelFactor_of_forall {p : ℂ} {A C : Polynomial ℂ} {s : Set ℂ}
    (j : ℕ) (m : ℤ) (hs : ∀ z ∈ s, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    DifferentiableOn ℂ (kernelFactor p A C j m) s := by
  intro z hz
  obtain ⟨hz0, hzH⟩ := hs z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (differentiableAt_pow j).mul ?_
  refine (differentiableAt_zpow.mpr (Or.inl hz0)).mul ?_
  exact (Polynomial.differentiableAt (p := C) (x := z)).div
    (Polynomial.differentiableAt (p := hpPoly p A C) (x := z)) hzH

/-- The factor is holomorphic on a disc punctured at an isolated root. -/
theorem differentiableOn_kernelFactor {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} {δ : ℝ} (j : ℕ)
    (m : ℤ) (hpunct : ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    DifferentiableOn ℂ (kernelFactor p A C j m) (Metric.ball ζ δ \ {ζ}) :=
  differentiableOn_kernelFactor_of_forall j m fun z hz =>
    hpunct z hz.1 (by simpa using hz.2)

/-- A small circle about a root sits inside the punctured disc that isolates it. -/
theorem sphere_subset_punctured {ζ : ℂ} {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    Metric.sphere ζ |ε| ⊆ Metric.ball ζ δ \ {ζ} := by
  intro z hz
  rw [Metric.mem_sphere, abs_of_pos hε] at hz
  refine ⟨Metric.mem_ball.mpr (hz.trans_lt hεδ), ?_⟩
  intro hmem
  rw [Set.mem_singleton_iff] at hmem
  rw [hmem, dist_self] at hz
  exact hε.ne hz

/-- The factor is continuous on the small circle. -/
theorem continuousOn_kernelFactor {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} {ε δ : ℝ} (j : ℕ)
    (m : ℤ) (hε : 0 < ε) (hεδ : ε < δ)
    (hpunct : ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    ContinuousOn (kernelFactor p A C j m) (Metric.sphere ζ |ε|) :=
  ((differentiableOn_kernelFactor j m hpunct).continuousOn).mono
    (sphere_subset_punctured hε hεδ)

/-- **The residue of one factor.**  At a simple zero `ζ ≠ 0` of `H_p` the factor
`z^j z^m C(z)/H_p(z)` has a simple pole with residue `ζ^j ζ^m C(ζ)/H_p'(ζ)`.  This is
`Deformation.tendsto_pencilKernel_residue` carrying the extra monomial the expansion of
`Δ(t)^2` contributes. -/
theorem tendsto_kernelFactor_residue {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} (j : ℕ) (m : ℤ)
    (hζ0 : ζ ≠ 0) (hroot : (hpPoly p A C).eval ζ = 0)
    (hd0 : (hpPoly p A C).derivative.eval ζ ≠ 0) :
    Tendsto (fun z => (z - ζ) * kernelFactor p A C j m z) (𝓝[≠] ζ)
      (𝓝 (ζ ^ j * (ζ ^ m * C.eval ζ / (hpPoly p A C).derivative.eval ζ))) := by
  have hd : HasDerivAt (pencilFun (fun x => A.eval x) (fun x => C.eval x) p)
      ((hpPoly p A C).derivative.eval ζ) ζ := by
    rw [show pencilFun (fun x => A.eval x) (fun x => C.eval x) p
        = fun x => (hpPoly p A C).eval x from funext fun x => pencilFun_polynomial p A C x]
    exact (hpPoly p A C).hasDerivAt ζ
  have hHζ : pencilFun (fun x => A.eval x) (fun x => C.eval x) p ζ = 0 := by
    rw [pencilFun_polynomial]; exact hroot
  have h := tendsto_pencilKernel_residue (A := fun x => A.eval x) (C := fun x => C.eval x)
    (by fun_prop) (z := p) m hζ0 hHζ hd hd0
  have hj : Tendsto (fun z : ℂ => z ^ j) (𝓝[≠] ζ) (𝓝 (ζ ^ j)) :=
    ((continuous_pow j).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine (hj.mul h).congr fun z => ?_
  simp only [kernelFactor, pencilQuotFun_polynomial]
  ring

/-- The small circle about a root evaluates one factor. -/
theorem circleIntegral_kernelFactor {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} {ε δ : ℝ} (j : ℕ)
    (m : ℤ) (hε : 0 < ε) (hεδ : ε < δ) (hζ0 : ζ ≠ 0)
    (hroot : (hpPoly p A C).eval ζ = 0) (hd0 : (hpPoly p A C).derivative.eval ζ ≠ 0)
    (hpunct : ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    (∮ z in C(ζ, ε), kernelFactor p A C j m z)
      = 2 * π * I * (ζ ^ j * (ζ ^ m * C.eval ζ / (hpPoly p A C).derivative.eval ζ)) :=
  LocalFactor.circleIntegral_of_simplePole hε hεδ (differentiableOn_kernelFactor j m hpunct)
    (tendsto_kernelFactor_residue j m hζ0 hroot hd0)

/-! ### The per-assignment residue evaluation at general rank -/

/-- The residue of the Andréief kernel at the root the variable `a` is assigned to, in the
form `eq:app-A-H` writes it. -/
noncomputable def rootResidue (p : ℂ) (A C : Polynomial ℂ) (m : ℤ) (ζ : ℂ) : ℂ :=
  ζ ^ m * C.eval ζ / (hpPoly p A C).derivative.eval ζ

/-- **`eq:app-residue-cancellation` in the residue.**  At a simple zero of `H_p` that is not a
zero of `C`, the residue is `ζ^m/(p f'(ζ))` with `f = A/C`, which is the factor `rootTerm`
carries. -/
theorem rootResidue_eq {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ} (m : ℤ)
    (hroot : (hpPoly p A C).eval ζ = 0) (hCne : C.eval ζ ≠ 0) :
    rootResidue p A C m ζ = ζ ^ m / (p * symbolDeriv A C ζ) := by
  rw [rootResidue, mul_div_assoc, eval_div_derivative_hpPoly hroot hCne, div_eq_mul_inv]

/-- **The per-assignment residue evaluation of `eq:app-packet-extraction`, at every rank.**
The `k`-fold small circle about the roots an assignment `v` selects integrates the Andréief
integrand of `eq:app-andreief` to `(2πi)^k` times `Δ(ζ∘v)^2` times the product of the
one-variable residues.  This is the hypothesis `hsmall` of
`LocalFactor.circleIntegralPow_eq_rootTerm_sum`, which `LocalFactor.smallCircle_rank_one`
discharges at `k = 1`.

Three facts do it.  `Δ(t)^2` is a finite sum of products of one-variable monomials, so the
integrand is a finite sum of products of one-variable functions; a product of one-variable
functions integrates over a polytorus to the product of its circle integrals; and each of
those circle integrals is `2πi` times a residue at a simple pole.  Resumming reassembles
`Δ(ζ∘v)^2` from the same expansion read at the centers.

The hypotheses are per root, not per variable, so `v` is arbitrary: an assignment that
repeats a root is covered, and both sides then vanish with `Δ(ζ∘v)^2`. -/
theorem torusIntegral_andreief_smallCircle {k N : ℕ} (n : ℤ) {p : ℂ} {A C : Polynomial ℂ}
    {ε : ℝ} {δ : Fin N → ℝ} {ζ : Fin N → ℂ}
    (hε : 0 < ε) (hδ : ∀ i, ε < δ i) (hζ0 : ∀ i, ζ i ≠ 0)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hpunct : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) (δ i), z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0)
    (v : Fin k → Fin N) :
    (∯ t in T(fun a => ζ (v a), fun _ => ε), vandermondeProd t ^ 2
        * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
      = (2 * π * I) ^ k * LocalFactor.rootTerm n p A C ζ v := by
  classical
  have hexp : ∀ t : Fin k → ℂ,
      vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)
        = ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
              * ∏ a, kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) (-n - (k : ℤ)) (t a) := by
    intro t
    rw [← sum_sign_prod_pow_sq t
      fun a => t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)]
    simp only [kernelFactor]
  have hcontf : ∀ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), q ∈ Finset.univ → ∀ a : Fin k,
      ContinuousOn (kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) (-n - (k : ℤ)))
        (Metric.sphere ((fun a => ζ (v a)) a) |(fun _ : Fin k => ε) a|) := fun q _ a =>
    continuousOn_kernelFactor _ _ hε (hδ (v a)) (hpunct (v a))
  have hcirc : ∀ (q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) (a : Fin k),
      (∮ z in C(ζ (v a), ε), kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) (-n - (k : ℤ)) z)
        = 2 * π * I
          * (ζ (v a) ^ ((q.1 a : ℕ) + (q.2 a : ℕ))
              * rootResidue p A C (-n - (k : ℤ)) (ζ (v a))) := fun q a =>
    circleIntegral_kernelFactor _ _ hε (hδ (v a)) (hζ0 (v a)) (hroot (v a)) (hd0 (v a))
      (hpunct (v a))
  have hprod : ∀ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      (∏ a, ∮ z in C((fun a => ζ (v a)) a, (fun _ : Fin k => ε) a),
          kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) (-n - (k : ℤ)) z)
        = (2 * π * I) ^ k
          * ∏ a, ζ (v a) ^ ((q.1 a : ℕ) + (q.2 a : ℕ))
              * rootResidue p A C (-n - (k : ℤ)) (ζ (v a)) := by
    intro q
    rw [Finset.prod_congr rfl fun a _ => hcirc q a, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  simp only [hexp]
  rw [torusIntegral_sum_smul_prod Finset.univ (fun a => ζ (v a)) (fun _ : Fin k => ε)
    (fun q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
    (fun q a => kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) (-n - (k : ℤ))) hcontf]
  calc (∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ)
          * ∏ a, ∮ z in C((fun a => ζ (v a)) a, (fun _ : Fin k => ε) a),
              kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) (-n - (k : ℤ)) z)
      = (2 * π * I) ^ k * ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
            * ∏ a, ζ (v a) ^ ((q.1 a : ℕ) + (q.2 a : ℕ))
                * rootResidue p A C (-n - (k : ℤ)) (ζ (v a)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [hprod q]; ring
    _ = (2 * π * I) ^ k * (vandermondeProd (fun a => ζ (v a)) ^ 2
          * ∏ a, rootResidue p A C (-n - (k : ℤ)) (ζ (v a))) := by
        rw [sum_sign_prod_pow_sq (fun a => ζ (v a))
          fun a => rootResidue p A C (-n - (k : ℤ)) (ζ (v a))]
    _ = (2 * π * I) ^ k * LocalFactor.rootTerm n p A C ζ v := by
        rw [LocalFactor.rootTerm]
        congr 2
        exact Finset.prod_congr rfl fun a _ =>
          rootResidue_eq _ (hroot (v a)) (hCne (v a))

/-! ### The isolation radius is a theorem, not a hypothesis

`torusIntegral_andreief_smallCircle` asks that each root sit at the center of a punctured
disc of radius `δ i > ε` carrying no zero of `H_p` and not the origin.  For a polynomial
pencil that is automatic: the zeros of a nonzero polynomial are finite in number, so a disc
small enough about one of them meets no other, and misses the origin as soon as the root is
not the origin. -/

/-- One root of a nonzero polynomial pencil is isolated from the other roots and from the
origin. -/
theorem exists_isolation_radius {p : ℂ} {A C : Polynomial ℂ} (hH0 : hpPoly p A C ≠ 0)
    (ζ : ℂ) :
    ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball ζ δ, z ≠ ζ → z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
  classical
  have hfin : {z : ℂ | (hpPoly p A C).eval z = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot hH0
  set T : Set ℂ := ({z : ℂ | (hpPoly p A C).eval z = 0} ∪ {0}) \ {ζ} with hT
  have hTfin : T.Finite := (hfin.union (Set.finite_singleton 0)).subset Set.sdiff_subset
  have hζT : ζ ∉ T := fun h => h.2 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hTfin.isClosed.isOpen_compl ζ hζT
  refine ⟨δ, hδ, fun z hz hzζ => ?_⟩
  have hzT : z ∉ T := hball hz
  have hnot : z ∉ ({w : ℂ | (hpPoly p A C).eval w = 0} ∪ {0}) := fun h =>
    hzT ⟨h, fun hmem => hzζ (Set.mem_singleton_iff.mp hmem)⟩
  exact ⟨fun h => hnot (Or.inr (by simp [h])), fun h => hnot (Or.inl h)⟩

/-- One radius serves every root of the packet. -/
theorem exists_uniform_isolation_radius {N : ℕ} {p : ℂ} {A C : Polynomial ℂ}
    (hH0 : hpPoly p A C ≠ 0) (ζ : Fin N → ℂ) :
    ∃ δ₀ > (0 : ℝ), ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ₀, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
  classical
  choose δ hδpos hδ using fun i : Fin N => exists_isolation_radius hH0 (ζ i)
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin N)) with h | h
  · exact ⟨1, one_pos, fun i => absurd (Finset.mem_univ i) (by simp [h])⟩
  · refine ⟨Finset.univ.inf' h δ, (Finset.lt_inf'_iff h).mpr fun i _ => hδpos i,
      fun i z hz hzζ => ?_⟩
    exact hδ i z (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ i)) hz) hzζ

/-- **The per-assignment evaluation with no isolation hypothesis.**  For a nonzero polynomial
pencil whose selected roots are simple, nonzero and not zeros of `C`, every small enough
circle about the roots evaluates the Andréief integrand to `(2πi)^k` times the residue term
of `eq:root-subset`, at every rank and every assignment. -/
theorem exists_radius_smallCircle_eval {k N : ℕ} (n : ℤ) {p : ℂ} {A C : Polynomial ℂ}
    {ζ : Fin N → ℂ} (hH0 : hpPoly p A C ≠ 0) (hζ0 : ∀ i, ζ i ≠ 0)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0) (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ₀ → ∀ v : Fin k → Fin N,
      (∯ t in T(fun a => ζ (v a), fun _ => ε), vandermondeProd t ^ 2
          * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
        = (2 * π * I) ^ k * LocalFactor.rootTerm n p A C ζ v := by
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_uniform_isolation_radius hH0 ζ
  exact ⟨δ₀, hδ₀, fun ε hε hεδ v =>
    torusIntegral_andreief_smallCircle n hε (fun _ => hεδ) hζ0 hroot hCne hd0
      (fun i => hiso i) v⟩

/-! ### `hres` of `eq:root-subset`, discharged

`AndreiefRep.det_staircase_eq_root_subset` carries the `k`-variable residue evaluation as a
hypothesis in its type.  `LocalFactor.circleIntegralPow_eq_rootTerm_sum` reduces it to three
inputs: the one-variable deformation at every outer radius, the per-assignment small-circle
evaluation, and the vanishing of the terms that leave a variable on the outer contour.  The
middle one is now a theorem, so only the deformation and the tail remain. -/

/-- **The residue evaluation `hres`, from the deformation and the tail alone.** -/
theorem circleIntegralPow_eq_rootTerm_sum_of_isolated {k N : ℕ} {n : ℤ} {p : ℂ}
    {A C : Polynomial ℂ} {ρ ε : ℝ} {δ : Fin N → ℝ} {ζ : Fin N → ℂ}
    (hε : 0 < ε) (hδ : ∀ i, ε < δ i) (hζ0 : ∀ i, ζ i ≠ 0)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0) (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hpunct : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) (δ i), z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0)
    (hdef : ∀ᶠ R : ℝ in atTop, Closures.DeformStep (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)) ζ ρ R ε)
    (htail : Tendsto (fun R : ℝ =>
        ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
          Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
              (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
            vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
      atTop (𝓝 0)) :
    circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
        * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
      = (-1) ^ k * (2 * π * I) ^ k * (Nat.factorial k : ℂ)
        * ∑ s ∈ increasingSelections k N, LocalFactor.rootTerm n p A C ζ s :=
  LocalFactor.circleIntegralPow_eq_rootTerm_sum hdef
    (fun v => torusIntegral_andreief_smallCircle n hε hδ hζ0 hroot hCne hd0 hpunct v) htail

/-- **`eq:root-subset` from the deformation and the tail.**  `prop:root-subset` with its
residue hypothesis replaced by the two contour inputs of `eq:app-packet-extraction`: the
one-variable deformation `DeformStep` at every outer radius, and the vanishing of the terms
that leave at least one variable on the outer contour. -/
theorem det_staircase_eq_root_subset_of_isolated {k N : ℕ} (n : ℤ) {p : ℂ}
    {A C : Polynomial ℂ} {ρ ε : ℝ} {δ : Fin N → ℝ} {ζ : Fin N → ℂ} {D : ℂ}
    (hε : 0 < ε) (hδ : ∀ i, ε < δ i) (hζ0 : ∀ i, ζ i ≠ 0)
    (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0) (hCne : ∀ i, C.eval (ζ i) ≠ 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hpunct : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) (δ i), z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0)
    (hand : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)))
    (hdef : ∀ᶠ R : ℝ in atTop, Closures.DeformStep (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)) ζ ρ R ε)
    (htail : Tendsto (fun R : ℝ =>
        ∑ s ∈ Finset.univ \ Finset.univ.map (Closures.allResidueEmbedding k N),
          Closures.mixSign s * ∯ t in T((Closures.mixCentre ζ s : Fin k → ℂ),
              (Closures.mixRadius ρ R ε s : Fin k → ℝ)),
            vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
      atTop (𝓝 0)) :
    D = ∑ s ∈ increasingSelections k N,
          amplitude p A C (ζ ∘ s) * packetProduct (ζ ∘ s) ^ (-n) :=
  LocalFactor.det_staircase_eq_root_subset_of_deformation n hζ0 hand hdef
    (fun v => torusIntegral_andreief_smallCircle n hε hδ hζ0 hroot hCne hd0 hpunct v) htail

/-! ### The partially integrated Andréief integrand

`Closures.DeformStep` moves one contour at a time, and
`LocalFactor.deformStep_of_partialIntegrand` reduces one of its fields to regularity and
integrability of `LocalFactor.partialIntegrand`, the integrand with the other `k-1` contours
integrated out.  The expansion of `Δ(t)^2` settles that too: integrating out the other
variables leaves a *finite linear combination of the one-variable factors* `kernelFactor`,
whose coefficients are the frozen contour integrals.  Every regularity statement about the
partial integrand then reduces to the corresponding statement about `kernelFactor`. -/

/-- A configuration of contours meeting no pole of the Andréief integrand: no contour passes
through the origin or through a zero of `H_p`. -/
def GoodConfig (p : ℂ) (A C : Polynomial ℂ) {k : ℕ} (c : Fin k → ℂ) (r : Fin k → ℝ) : Prop :=
  ∀ (b : Fin k), ∀ z ∈ Metric.sphere (c b) |r b|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0

/-- The same, for the contours a one-variable deformation holds frozen.  The moving contour
is unconstrained, which is what lets the deformation change its center and radius. -/
def GoodOff (p : ℂ) (A C : Polynomial ℂ) {k : ℕ} (a : Fin k) (c : Fin k → ℂ) (r : Fin k → ℝ) :
    Prop :=
  ∀ b : Fin k, b ≠ a → ∀ z ∈ Metric.sphere (c b) |r b|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0

/-- Updating the moving contour keeps the frozen ones frozen. -/
theorem GoodOff.update {p : ℂ} {A C : Polynomial ℂ} {k : ℕ} {a : Fin k} {c : Fin k → ℂ}
    {r : Fin k → ℝ} (h : GoodOff p A C a c r) (w : ℂ) (s : ℝ)
    (hmove : ∀ z ∈ Metric.sphere w |s|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    GoodConfig p A C (Function.update c a w) (Function.update r a s) := by
  intro b z hz
  rcases eq_or_ne b a with rfl | hb
  · rw [Function.update_self, Function.update_self] at hz
    exact hmove z hz
  · rw [Function.update_of_ne hb, Function.update_of_ne hb] at hz
    exact h b hb z hz

/-- The Andréief integrand of `eq:app-andreief`, expanded over pairs of permutations. -/
theorem andreiefIntegrand_eq_sum {k : ℕ} (p : ℂ) (A C : Polynomial ℂ) (m : ℤ)
    (t : Fin k → ℂ) :
    vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)
      = ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
            * ∏ a, kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m (t a) := by
  rw [← sum_sign_prod_pow_sq t fun a => t a ^ m * pencilSymbol p A C (t a)]
  simp only [kernelFactor]

/-- A finite sum of torus integrable functions is torus integrable. -/
theorem torusIntegrable_finset_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin k → ℂ) → ℂ} {c : Fin k → ℂ} {r : Fin k → ℝ}
    (h : ∀ i ∈ s, TorusIntegrable (F i) c r) :
    TorusIntegrable (fun t => ∑ i ∈ s, F i t) c r :=
  MeasureTheory.integrable_finsetSum s fun i hi => h i hi

/-- **The Andréief integrand is torus integrable at a good configuration.**  This is the
hypothesis `hint` of `LocalFactor.deformStep_of_partialIntegrand`, at the configurations whose
contours meet no pole. -/
theorem torusIntegrable_andreief {k : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    {c : Fin k → ℂ} {r : Fin k → ℝ} (hgood : GoodConfig p A C c r) :
    TorusIntegrable
      (fun t => vandermondeProd t ^ 2 * ∏ a, t a ^ m * pencilSymbol p A C (t a)) c r := by
  have hfun : (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, t a ^ m * pencilSymbol p A C (t a))
      = fun t => ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
            * ∏ a, kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m (t a) :=
    funext fun t => andreiefIntegrand_eq_sum p A C m t
  rw [hfun]
  refine torusIntegrable_finset_sum _ fun q _ => ?_
  refine (torusIntegrable_prod (f := fun a =>
    kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m) fun a => ?_).const_mul _
  exact ((differentiableOn_kernelFactor_of_forall _ m (hgood a)).continuousOn)

/-- The coefficient the frozen contours contribute to a term of the partial integrand. -/
noncomputable def frozenCoeff (p : ℂ) (A C : Polynomial ℂ) (m : ℤ) {n : ℕ} (a : Fin (n + 1))
    (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ)
    (q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1))) : ℂ :=
  ((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ)
    * ∏ b : Fin n, ∮ z in C(c (a.succAbove b), r (a.succAbove b)),
        kernelFactor p A C ((q.1 (a.succAbove b) : ℕ) + (q.2 (a.succAbove b) : ℕ)) m z

/-- **The regularity statement `eq:app-packet-extraction` needs.**  Integrating out every
contour but the `a`-th leaves a finite linear combination of the one-variable factors
`kernelFactor`, with the frozen contour integrals as coefficients.  So the partial integrand
of the Andréief integrand is meromorphic in the remaining variable with no singularities but
the origin and the zeros of `H_p`, each of them simple — which is what
`LocalFactor.deformStep_of_partialIntegrand` asks about it. -/
theorem partialIntegrand_andreief {n : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    (a : Fin (n + 1)) {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ}
    (hgood : GoodOff p A C a c r) (x : ℂ) :
    LocalFactor.partialIntegrand
        (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
          * ∏ b, t b ^ m * pencilSymbol p A C (t b)) a c r x
      = ∑ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)),
          frozenCoeff p A C m a c r q
            * kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m x := by
  have hbody : ∀ y : Fin n → ℂ,
      (vandermondeProd (Fin.insertNth (α := fun _ => ℂ) a x y) ^ 2
          * ∏ b, (Fin.insertNth (α := fun _ => ℂ) a x y) b ^ m
              * pencilSymbol p A C ((Fin.insertNth (α := fun _ => ℂ) a x y) b))
        = ∑ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)),
            ((((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
                * kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m x)
              * ∏ b : Fin n,
                  kernelFactor p A C
                    ((q.1 (a.succAbove b) : ℕ) + (q.2 (a.succAbove b) : ℕ)) m (y b) := by
    intro y
    rw [andreiefIntegrand_eq_sum p A C m (Fin.insertNth (α := fun _ => ℂ) a x y)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.prod_univ_succAbove _ a, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    ring
  rw [LocalFactor.partialIntegrand]
  simp only [hbody]
  rw [torusIntegral_sum_smul_prod Finset.univ (c ∘ a.succAbove) (r ∘ a.succAbove)
    (fun q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)) =>
      (((Equiv.Perm.sign q.1 : ℤ) : ℂ) * ((Equiv.Perm.sign q.2 : ℤ) : ℂ))
        * kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m x)
    (fun q b => kernelFactor p A C
      ((q.1 (a.succAbove b) : ℕ) + (q.2 (a.succAbove b) : ℕ)) m)
    fun q _ b => (differentiableOn_kernelFactor_of_forall _ m
      (hgood (a.succAbove b) (Fin.succAbove_ne a b))).continuousOn]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [frozenCoeff]
  simp only [Function.comp_apply]
  ring

/-- **`hdiff` and `hcont` of `LocalFactor.deformStep_of_partialIntegrand`.**  On any set
avoiding the origin and the zeros of `H_p`, the partial integrand is holomorphic. -/
theorem differentiableOn_partialIntegrand_andreief {n : ℕ} {p : ℂ} {A C : Polynomial ℂ}
    (m : ℤ) (a : Fin (n + 1)) {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ} {s : Set ℂ}
    (hgood : GoodOff p A C a c r) (hs : ∀ z ∈ s, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    DifferentiableOn ℂ
      (LocalFactor.partialIntegrand
        (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
          * ∏ b, t b ^ m * pencilSymbol p A C (t b)) a c r) s := by
  refine DifferentiableOn.congr (f := fun x =>
    ∑ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)),
      frozenCoeff p A C m a c r q * kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m x) ?_
    fun x _ => partialIntegrand_andreief m a hgood x
  exact DifferentiableOn.fun_sum fun q _ =>
    (differentiableOn_kernelFactor_of_forall _ m hs).const_mul _

/-- **`hpole` of `LocalFactor.deformStep_of_partialIntegrand`.**  At a simple zero `ζ ≠ 0` of
`H_p` the partial integrand has a simple pole, and the residue is the same linear combination
of the one-variable residues. -/
theorem tendsto_partialIntegrand_andreief_residue {n : ℕ} {p : ℂ} {A C : Polynomial ℂ}
    (m : ℤ) (a : Fin (n + 1)) {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ} {ζ : ℂ}
    (hgood : GoodOff p A C a c r) (hζ0 : ζ ≠ 0)
    (hroot : (hpPoly p A C).eval ζ = 0) (hd0 : (hpPoly p A C).derivative.eval ζ ≠ 0) :
    Tendsto (fun x => (x - ζ) *
        LocalFactor.partialIntegrand
          (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
            * ∏ b, t b ^ m * pencilSymbol p A C (t b)) a c r x)
      (𝓝[≠] ζ)
      (𝓝 (∑ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)),
        frozenCoeff p A C m a c r q
          * (ζ ^ ((q.1 a : ℕ) + (q.2 a : ℕ)) * rootResidue p A C m ζ))) := by
  have hterm : ∀ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)),
      Tendsto (fun x => frozenCoeff p A C m a c r q
          * ((x - ζ) * kernelFactor p A C ((q.1 a : ℕ) + (q.2 a : ℕ)) m x))
        (𝓝[≠] ζ)
        (𝓝 (frozenCoeff p A C m a c r q
          * (ζ ^ ((q.1 a : ℕ) + (q.2 a : ℕ)) * rootResidue p A C m ζ))) := fun q =>
    (tendsto_kernelFactor_residue _ m hζ0 hroot hd0).const_mul _
  refine (tendsto_finsetSum Finset.univ fun q _ => hterm q).congr fun x => ?_
  rw [partialIntegrand_andreief m a hgood x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **`hpunct` of `LocalFactor.deformStep_of_partialIntegrand`.**  Each root of a nonzero
polynomial pencil carries a punctured disc, one radius serving the whole packet, on which the
partial integrand is holomorphic; `hpunct` is this with the small circle inside that disc. -/
theorem exists_punctured_partialIntegrand_andreief {n N : ℕ} {p : ℂ} {A C : Polynomial ℂ}
    (m : ℤ) (a : Fin (n + 1)) {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ} {ζ : Fin N → ℂ}
    (hgood : GoodOff p A C a c r) (hH0 : hpPoly p A C ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∀ i : Fin N, DifferentiableOn ℂ
      (LocalFactor.partialIntegrand
        (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
          * ∏ b, t b ^ m * pencilSymbol p A C (t b)) a c r)
      (Metric.ball (ζ i) δ₀ \ {ζ i}) := by
  obtain ⟨δ₀, hδ₀, hiso⟩ := exists_uniform_isolation_radius hH0 ζ
  refine ⟨δ₀, hδ₀, fun i => differentiableOn_partialIntegrand_andreief m a hgood ?_⟩
  exact fun z hz => hiso i z hz.1 (by simpa using hz.2)

/-! ### One deformation of the Andréief integrand

Everything `Closures.DeformStep` asks of one coordinate is now available at a configuration
whose frozen contours meet no pole.  What is not available is the deformation at an arbitrary
configuration, which is what `Closures.DeformStep` quantifies over: a frozen contour running
through a zero of `H_p` carries a non-integrable singularity, and neither side of the identity
is then the integral it is written as. -/

/-- **One deformation, in one variable, of the Andréief integrand.**  The `a`-th contour moves
from `|t_a| = ρ` out to `|t_a| = R`, leaving a small circle of radius `ε` about each root,
with the other contours held fixed on circles that meet no pole.  This is one field of
`Closures.DeformStep` for the integrand of `eq:app-andreief`, and it is
`eq:app-packet-extraction` at a single variable.

The hypotheses are those of `prop:app-local-extraction`: the packet `ζ` lists distinct roots
lying strictly between the two contours, each simple, nonzero and isolated in a disc of radius
above `ε`, and `H_p` has no other zero in the closed annulus. -/
theorem torusIntegral_deform_andreief {n N : ℕ} {p : ℂ} {A C : Polynomial ℂ} (m : ℤ)
    (a : Fin (n + 1)) {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ} {ζ : Fin N → ℂ}
    {ρ R ε δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hε : 0 < ε) (hεδ : ε < δ)
    (hc : c a = 0) (hr : r a = ρ) (hgood : GoodOff p A C a c r)
    (hζinj : Function.Injective ζ) (hin : ∀ i, ρ < ‖ζ i‖ ∧ ‖ζ i‖ < R)
    (hζ0 : ∀ i, ζ i ≠ 0) (hroot : ∀ i, (hpPoly p A C).eval (ζ i) = 0)
    (hd0 : ∀ i, (hpPoly p A C).derivative.eval (ζ i) ≠ 0)
    (hann : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → z ∉ Set.range ζ → (hpPoly p A C).eval z ≠ 0)
    (hiso : ∀ i : Fin N, ∀ z ∈ Metric.ball (ζ i) δ, z ≠ ζ i →
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0) :
    (∯ t in T(c, r), vandermondeProd t ^ 2 * ∏ b, t b ^ m * pencilSymbol p A C (t b))
      = (∯ t in T(c, Function.update r a R),
            vandermondeProd t ^ 2 * ∏ b, t b ^ m * pencilSymbol p A C (t b))
        - ∑ i : Fin N, ∯ t in T(Function.update c a (ζ i), Function.update r a ε),
            vandermondeProd t ^ 2 * ∏ b, t b ^ m * pencilSymbol p A C (t b) := by
  classical
  have hR : 0 < R := hρ.trans_le hρR
  -- the three moving contours meet no pole
  have hmoveρ : ∀ z ∈ Metric.sphere (0 : ℂ) |ρ|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hρ] at hz
    refine ⟨fun h => by rw [h, norm_zero] at hz; exact hρ.ne hz, hann z hz.ge ?_ ?_⟩
    · rw [hz]; exact hρR
    · rintro ⟨i, hi⟩
      rw [← hi] at hz
      exact absurd hz (hin i).1.ne'
  have hmoveR : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] at hz
    refine ⟨fun h => by rw [h, norm_zero] at hz; exact hR.ne hz, hann z ?_ hz.le ?_⟩
    · rw [hz]; exact hρR
    · rintro ⟨i, hi⟩
      rw [← hi] at hz
      exact absurd hz (hin i).2.ne
  have hmoveε : ∀ i : Fin N, ∀ z ∈ Metric.sphere (ζ i) |ε|,
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
    intro i z hz
    rw [Metric.mem_sphere, abs_of_pos hε] at hz
    refine hiso i z (Metric.mem_ball.mpr (hz.trans_lt hεδ)) ?_
    intro h; rw [h, dist_self] at hz; exact hε.ne hz
  -- integrability at the three configurations
  have hcr : c = Function.update c a 0 := by rw [← hc, Function.update_eq_self]
  have hrr : r = Function.update r a ρ := by rw [← hr, Function.update_eq_self]
  have hint : TorusIntegrable
      (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
        * ∏ b, t b ^ m * pencilSymbol p A C (t b)) c r := by
    rw [hcr, hrr]
    exact torusIntegrable_andreief m (hgood.update 0 ρ hmoveρ)
  have hintR : TorusIntegrable
      (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
        * ∏ b, t b ^ m * pencilSymbol p A C (t b)) c (Function.update r a R) := by
    rw [hcr]
    exact torusIntegrable_andreief m (hgood.update 0 R hmoveR)
  have hintε : ∀ i : Fin N, TorusIntegrable
      (fun t : Fin (n + 1) → ℂ => vandermondeProd t ^ 2
        * ∏ b, t b ^ m * pencilSymbol p A C (t b))
      (Function.update c a (ζ i)) (Function.update r a ε) := fun i =>
    torusIntegrable_andreief m (hgood.update (ζ i) ε (hmoveε i))
  -- the annulus carries no pole outside the packet
  have hset : ∀ z ∈ (Metric.closedBall (0 : ℂ) R \ Metric.ball 0 ρ) \
      ζ '' (Finset.univ : Finset (Fin N)),
      z ≠ 0 ∧ (hpPoly p A C).eval z ≠ 0 := by
    rintro z ⟨⟨hzR, hzρ⟩, hzζ⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hzR
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hzρ
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzρ; exact absurd hzρ (not_le.mpr hρ)
    refine ⟨hz0, hann z hzρ hzR ?_⟩
    rintro ⟨i, hi⟩
    exact hzζ ⟨i, by simp, hi⟩
  have hsub : (Metric.ball (0 : ℂ) R \ Metric.closedBall 0 ρ) \ ζ '' (Finset.univ : Finset (Fin N))
      ⊆ (Metric.closedBall (0 : ℂ) R \ Metric.ball 0 ρ) \ ζ '' (Finset.univ : Finset (Fin N)) := by
    rintro z ⟨⟨hzR, hzρ⟩, hzζ⟩
    exact ⟨⟨Metric.ball_subset_closedBall hzR, fun h => hzρ (Metric.ball_subset_closedBall h)⟩, hzζ⟩
  -- the one-variable deformation of the partial integrand
  have hone := LocalFactor.circleIntegral_deform_smallCircles hρ hρR hε
    (Finset.univ : Finset (Fin N)) ζ
    (fun i => ∑ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (n + 1)),
      frozenCoeff p A C m a c r q
        * (ζ i ^ ((q.1 a : ℕ) + (q.2 a : ℕ)) * rootResidue p A C m (ζ i)))
    (by rw [Finset.coe_univ]; exact hζinj.injOn) (fun i _ => hin i)
    ((differentiableOn_partialIntegrand_andreief m a hgood hset).continuousOn)
    (differentiableOn_partialIntegrand_andreief m a hgood fun z hz => hset z (hsub hz))
    (fun i _ => tendsto_partialIntegrand_andreief_residue m a hgood (hζ0 i) (hroot i) (hd0 i))
    (fun i _ => ⟨δ, hεδ, differentiableOn_partialIntegrand_andreief m a hgood
      fun z hz => hiso i z hz.1 (by simpa using hz.2)⟩)
  simp only [LocalFactor.partialIntegrand] at hone
  exact Closures.torusIntegral_deform_coord _ ζ ρ R ε a c r hc hr hint hintR hintε hone

/-! ### Axiom-footprint guards -/

/-- info: 'EdreiClass.ResidueEval.torusIntegral_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torusIntegral_prod

/-- info: 'EdreiClass.ResidueEval.torusIntegral_sum_smul_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torusIntegral_sum_smul_prod

/-- info: 'EdreiClass.ResidueEval.sum_sign_prod_pow_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_sign_prod_pow_sq

/-- info: 'EdreiClass.ResidueEval.circleIntegral_kernelFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleIntegral_kernelFactor

/-- info: 'EdreiClass.ResidueEval.torusIntegral_andreief_smallCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torusIntegral_andreief_smallCircle

/-- info: 'EdreiClass.ResidueEval.exists_radius_smallCircle_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_radius_smallCircle_eval

/-- info: 'EdreiClass.ResidueEval.circleIntegralPow_eq_rootTerm_sum_of_isolated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms circleIntegralPow_eq_rootTerm_sum_of_isolated

/-- info: 'EdreiClass.ResidueEval.det_staircase_eq_root_subset_of_isolated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms det_staircase_eq_root_subset_of_isolated

/-- info: 'EdreiClass.ResidueEval.torusIntegrable_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torusIntegrable_andreief

/-- info: 'EdreiClass.ResidueEval.partialIntegrand_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partialIntegrand_andreief

/-- info: 'EdreiClass.ResidueEval.differentiableOn_partialIntegrand_andreief' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms differentiableOn_partialIntegrand_andreief

/-- info: 'EdreiClass.ResidueEval.tendsto_partialIntegrand_andreief_residue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_partialIntegrand_andreief_residue

/-- info: 'EdreiClass.ResidueEval.exists_punctured_partialIntegrand_andreief' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_punctured_partialIntegrand_andreief

/-- info: 'EdreiClass.ResidueEval.torusIntegral_deform_andreief' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torusIntegral_deform_andreief

end EdreiClass.ResidueEval
