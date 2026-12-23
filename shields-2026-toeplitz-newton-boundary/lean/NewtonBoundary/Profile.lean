import NewtonBoundary.AndreiefRep
import NewtonBoundary.Residue
import Shields.Analysis.Complex.CircleIntegralLevel

/-!
# The rank-`k` profile and collision regularity

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), `eq:appNF-Jk`, `lem:appNF-collision`
(`eq:appNF-residue-sum`) and the recentering identity `eq:appNF-translation`.

The `k`-fold contour machinery — `polyCircle`, `circleIntegralPow`, `CircleIntegrablePow`, the
Vandermonde product and its Leibniz expansion — comes from `AndreiefRep`, itself copied from
the sibling development `exterior-sinc-hierarchies`, and is not re-derived here.  `Residue`
supplies the rank-one residue sum under `deg H < deg P`.

`Jk H P k ρ` is `eq:appNF-Jk`, the profile
`(k!)^{-1}(2πi)^{-k} ∫_{Γ^k} e^{z_1+⋯+z_k} Δ(z)² ∏_a H(z_a)/P(z_a)\,dz_a` over the circle
`Γ = \{|z| = ρ\}`.  Proved here:

* `circleIntegrablePow_profileIntegrand` — the removability clause of `lem:appNF-collision`.
  The integrand is continuous on the polycircle, hence integrable, for *every* `P` whose roots
  lie strictly inside `Γ`, repeated roots included.  So `𝒥_k` is a finite complex number on the
  whole parameter space and the poles that `eq:appNF-residue-sum` displays at the discriminant
  are removable by construction, not by a limiting argument.
* `Jk_eq_residue_sum` — `eq:appNF-residue-sum` for `P = ∏_{i∈s}(X-ζ_i)` with the `ζ_i`
  distinct and inside `Γ`, at every `k`, with no restriction on `deg H`.  The cancellation the
  paper's proof turns on is `vandermondeProd_eq_zero_of_eq`: a `k`-tuple selecting one root
  twice contributes `Δ = 0`.  The `k!` orders of each unordered `k`-subset are collected by
  `sum_piFinset_eq_powersetCard`, which is what cancels the prefactor `1/k!`.
  `exists_nodal_of_monic_of_nodup` shows this hypothesis class is exactly "monic with simple
  roots".
* `Jk_contour_independent`, `Jk_eq_zero_of_natDegree_lt` — the contour-independence clause of
  `lem:appNF-collision` and the vanishing of `rem:appNF-rank` past the number of distinct
  roots, both read off the residue formula.
* `profileIntegrand_translate`, `Jk_translate`, `Jk_eq_zero_iff_translate` —
  `eq:appNF-translation`, `𝒥_k(H,P) = e^{kα}𝒥_k(G,Q)` for `P = Q(\cdot-α)`, `H = G(\cdot-α)`,
  and the invariance of the zero set that the paper uses it for.

Along the way `residue_sum_of_distinct_roots_poly` frees the rank-one residue sum of its
`deg H < deg P` restriction by division with remainder, which expanding `Δ(z)²` forces: the
monomial `z_a^m` it puts in front of `H` is not bounded by `deg P`.

**Scope.**  `Jk_translate` here carries the distinct-root hypothesis, because it is read off
`eq:appNF-residue-sum`; `Recentering.Jk_translate_rootsInside` proves the same identity for
every nonzero denominator, and `profileIntegrand_translate` is unconditional either way.
Nothing else in `app:Newton-proof` — the Weierstrass preparation, the Newton-polygon
combinatorics, the Rouché count — is in this module.

Sorry-free.
-/

open scoped Real BigOperators
open Complex MeasureTheory Set Polynomial

namespace NewtonBoundary

/-! ## Admissible radii -/

/-- Every root of `P` lies strictly inside the circle `|z| = ρ`.  This is the admissibility
condition on the contour `Γ` of `eq:appNF-Jk`. -/
def RootsInside (P : ℂ[X]) (ρ : ℝ) : Prop := ∀ z : ℂ, P.eval z = 0 → ‖z‖ < ρ

theorem eval_ne_zero_of_rootsInside {P : ℂ[X]} {ρ : ℝ} (h : RootsInside P ρ) {z : ℂ}
    (hz : ‖z‖ = ρ) : P.eval z ≠ 0 := by
  intro hzero
  have := h z hzero
  rw [hz] at this
  exact lt_irrefl ρ this

theorem eval_ne_zero_of_mem_polyCircle {P : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : RootsInside P ρ) {z : Fin k → ℂ} (hz : z ∈ polyCircle k ρ) (a : Fin k) :
    P.eval (z a) ≠ 0 :=
  eval_ne_zero_of_rootsInside h (by rw [mem_polyCircle.mp hz a, abs_of_pos hρ])

/-- The roots of `Lagrange.nodal s v` are exactly the nodes, so a circle enclosing every node
is admissible. -/
theorem rootsInside_nodal {ι : Type*} {s : Finset ι} {v : ι → ℂ} {ρ : ℝ}
    (hv : ∀ i ∈ s, ‖v i‖ < ρ) : RootsInside (Lagrange.nodal s v) ρ := by
  intro z hz
  rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  rw [sub_eq_zero] at hzi
  rw [hzi]
  exact hv i hi

/-! ## The profile integral `eq:appNF-Jk` -/

/-- The integrand of `eq:appNF-Jk`: `e^{z_1+⋯+z_k} Δ(z)² ∏_a H(z_a)/P(z_a)`. -/
noncomputable def profileIntegrand (H P : ℂ[X]) (k : ℕ) : (Fin k → ℂ) → ℂ := fun z =>
  Complex.exp (∑ a, z a) * vandermondeProd z ^ 2 * ∏ a, H.eval (z a) / P.eval (z a)

/-- The rank-`k` profile `eq:appNF-Jk`,
`𝒥_k = (k!)⁻¹(2πi)^{-k} ∫_{Γ^k} e^{z_1+⋯+z_k} Δ(z)² ∏_a H(z_a)/P(z_a) dz_a`,
with `Γ` the circle `|z| = ρ`. -/
noncomputable def Jk (H P : ℂ[X]) (k : ℕ) (ρ : ℝ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ((2 * π * I : ℂ) ^ k)⁻¹ *
    circleIntegralPow k ρ (profileIntegrand H P k)

/-- The integrand of `eq:appNF-Jk` is continuous on the polycircle as soon as every root of `P`
lies strictly inside it.  No hypothesis on the multiplicities of the roots enters. -/
theorem continuousOn_profileIntegrand {H P : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : RootsInside P ρ) : ContinuousOn (profileIntegrand H P k) (polyCircle k ρ) := by
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact Complex.continuous_exp.continuousOn.comp
      (continuousOn_finsetSum _ fun a _ => (continuous_apply a).continuousOn)
      (fun _ _ => mem_univ _)
  · exact (continuous_vandermondeProd.continuousOn).pow 2
  · refine continuousOn_finsetProd _ fun a _ => ContinuousOn.div ?_ ?_ ?_
    · exact (Polynomial.continuous H).continuousOn.comp (continuous_apply a).continuousOn
        (fun _ _ => mem_univ _)
    · exact (Polynomial.continuous P).continuousOn.comp (continuous_apply a).continuousOn
        (fun _ _ => mem_univ _)
    · exact fun z hz => eval_ne_zero_of_mem_polyCircle hρ hP hz a

/-- **`lem:appNF-collision`, removability.**  The `k`-fold contour integral of `eq:appNF-Jk`
converges absolutely for *every* `P` whose roots lie inside the contour, repeated roots
included.  `Jk` is therefore a finite complex number on the whole parameter space, and the poles
displayed at the discriminant by the residue formula `eq:appNF-residue-sum` are removable by
construction rather than by a limit argument. -/
theorem circleIntegrablePow_profileIntegrand {H P : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : RootsInside P ρ) : CircleIntegrablePow k ρ (profileIntegrand H P k) :=
  CircleIntegrablePow.of_continuousOn (continuousOn_profileIntegrand hρ hP)

/-! ## Residues with a numerator of unrestricted degree

Expanding `Δ(z)²` puts a monomial `z_a^m` in front of `H` in each variable, and `m` is not
bounded by `deg P`.  `residue_sum_of_distinct_roots` carries the restriction `deg H < deg P`, so
it is first freed of it by division with remainder. -/

/-- `∮ e^z Q(z)\,dz = 0` over any circle: the integrand is entire. -/
theorem circleIntegral_exp_mul_poly_eq_zero (Q : ℂ[X]) {R : ℝ} (hR : 0 ≤ R) :
    (∮ z in C(0, R), Complex.exp z * Q.eval z) = 0 :=
  DiffContOnCl.circleIntegral_eq_zero hR
    (Complex.differentiable_exp.mul Q.differentiable).diffContOnCl

/-- `eq:appNF-residue-sum` at `k = 1`, with the degree restriction on the numerator removed.
Division with remainder by the monic `P` splits off an entire term, which integrates to zero and
leaves the values at the nodes unchanged. -/
theorem residue_sum_of_distinct_roots_poly {ι : Type*} {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (N : ℂ[X]) {R : ℝ} (hR0 : 0 < R) (hR : ∀ i ∈ s, ‖v i‖ < R) :
    (2 * π * I : ℂ)⁻¹ *
        (∮ z in C(0, R), Complex.exp z * N.eval z / (Lagrange.nodal s v).eval z)
      = ∑ i ∈ s, Complex.exp (v i) * N.eval (v i)
          / (derivative (Lagrange.nodal s v)).eval (v i) := by
  classical
  have hmonic : (Lagrange.nodal s v).Monic := Lagrange.nodal_monic
  have hin : RootsInside (Lagrange.nodal s v) R := rootsInside_nodal hR
  have hsplit : N %ₘ Lagrange.nodal s v
      + Lagrange.nodal s v * (N /ₘ Lagrange.nodal s v) = N :=
    Polynomial.modByMonic_add_div N (Lagrange.nodal s v)
  have hdeg : (N %ₘ Lagrange.nodal s v).degree < (s.card : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt N hmonic
    rwa [Lagrange.degree_nodal] at h
  have hval : ∀ i ∈ s, (N %ₘ Lagrange.nodal s v).eval (v i) = N.eval (v i) := by
    intro i hi
    have h0 : (Lagrange.nodal s v).eval (v i) = 0 := Lagrange.eval_nodal_at_node hi
    conv_rhs => rw [← hsplit]
    rw [Polynomial.eval_add, Polynomial.eval_mul, h0, zero_mul, add_zero]
  have hEq : Set.EqOn (fun z : ℂ => Complex.exp z * N.eval z / (Lagrange.nodal s v).eval z)
      (fun z : ℂ => Complex.exp z * (N /ₘ Lagrange.nodal s v).eval z
        + Complex.exp z * (N %ₘ Lagrange.nodal s v).eval z / (Lagrange.nodal s v).eval z)
      (Metric.sphere (0 : ℂ) R) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hne : (Lagrange.nodal s v).eval z ≠ 0 := eval_ne_zero_of_rootsInside hin hz
    have hN : N.eval z = (N %ₘ Lagrange.nodal s v).eval z
        + (Lagrange.nodal s v).eval z * (N /ₘ Lagrange.nodal s v).eval z := by
      conv_lhs => rw [← hsplit]
      rw [Polynomial.eval_add, Polynomial.eval_mul]
    change Complex.exp z * N.eval z / (Lagrange.nodal s v).eval z
        = Complex.exp z * (N /ₘ Lagrange.nodal s v).eval z
          + Complex.exp z * (N %ₘ Lagrange.nodal s v).eval z / (Lagrange.nodal s v).eval z
    rw [hN]
    field_simp
    ring
  have hint1 : CircleIntegrable
      (fun z : ℂ => Complex.exp z * (N /ₘ Lagrange.nodal s v).eval z) 0 R :=
    ContinuousOn.circleIntegrable hR0.le
      (Complex.continuous_exp.mul (Polynomial.continuous _)).continuousOn
  have hint2 : CircleIntegrable
      (fun z : ℂ => Complex.exp z * (N %ₘ Lagrange.nodal s v).eval z
        / (Lagrange.nodal s v).eval z) 0 R := by
    refine ContinuousOn.circleIntegrable hR0.le (ContinuousOn.div ?_ ?_ ?_)
    · exact (Complex.continuous_exp.mul (Polynomial.continuous _)).continuousOn
    · exact (Polynomial.continuous _).continuousOn
    · exact fun z hz =>
        eval_ne_zero_of_rootsInside hin (mem_sphere_zero_iff_norm.mp hz)
  rw [circleIntegral.integral_congr hR0.le hEq, circleIntegral.integral_add hint1 hint2,
    circleIntegral_exp_mul_poly_eq_zero _ hR0.le, zero_add,
    residue_sum_of_distinct_roots hv hdeg hR0 hR]
  exact Finset.sum_congr rfl fun i hi => by rw [hval i hi]

/-- One contour of `eq:appNF-Jk` after the expansion of `Δ(z)²`: a monomial times the profile
ratio `e^zH(z)/P(z)`, evaluated by residues at the nodes. -/
theorem circleIntegral_monomial_profile {ι : Type*} {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {R : ℝ} (hR0 : 0 < R) (hR : ∀ i ∈ s, ‖v i‖ < R) (m : ℕ) :
    (∮ z in C(0, R), z ^ m * (Complex.exp z * H.eval z / (Lagrange.nodal s v).eval z))
      = (2 * π * I : ℂ) * ∑ i ∈ s, v i ^ m * (Complex.exp (v i) * H.eval (v i)
          / (derivative (Lagrange.nodal s v)).eval (v i)) := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfun : (fun z : ℂ => z ^ m * (Complex.exp z * H.eval z / (Lagrange.nodal s v).eval z))
      = fun z : ℂ => Complex.exp z * ((X ^ m * H : ℂ[X]).eval z)
          / (Lagrange.nodal s v).eval z := by
    funext z
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  have hsum : ∑ i ∈ s, Complex.exp (v i) * ((X ^ m * H : ℂ[X]).eval (v i))
        / (derivative (Lagrange.nodal s v)).eval (v i)
      = ∑ i ∈ s, v i ^ m * (Complex.exp (v i) * H.eval (v i)
          / (derivative (Lagrange.nodal s v)).eval (v i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  rw [hfun, ← hsum, ← residue_sum_of_distinct_roots_poly hv (X ^ m * H) hR0 hR, ← mul_assoc,
    mul_inv_cancel₀ h2, one_mul]

/-- The `k` contours of `eq:appNF-Jk` separate: the integrand is a product of one-variable
functions, so Fubini and `circleIntegral_monomial_profile` evaluate it. -/
theorem circleIntegralPow_monomial_profile {ι : Type*} {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ i ∈ s, ‖v i‖ < ρ)
    {k : ℕ} (m : Fin k → ℕ) :
    circleIntegralPow k ρ (fun t => ∏ a, (t a ^ m a *
        (Complex.exp (t a) * H.eval (t a) / (Lagrange.nodal s v).eval (t a))))
      = (2 * π * I : ℂ) ^ k * ∏ a, ∑ i ∈ s, v i ^ m a * (Complex.exp (v i) * H.eval (v i)
          / (derivative (Lagrange.nodal s v)).eval (v i)) := by
  rw [circleIntegralPow_prod ρ fun a z =>
      z ^ m a * (Complex.exp z * H.eval z / (Lagrange.nodal s v).eval z),
    show ((2 * π * I : ℂ) ^ k) = ∏ _a : Fin k, (2 * π * I : ℂ) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => circleIntegral_monomial_profile hv H hρ hr (m a)

/-- Integrability of the separated integrand, for every `P` with roots inside the contour. -/
theorem circleIntegrablePow_monomial_profile {H P : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : RootsInside P ρ) (m : Fin k → ℕ) :
    CircleIntegrablePow k ρ (fun t => ∏ a, (t a ^ m a *
        (Complex.exp (t a) * H.eval (t a) / P.eval (t a)))) := by
  refine CircleIntegrablePow.of_continuousOn (continuousOn_finsetProd _ fun a _ => ?_)
  refine ContinuousOn.mul ((continuous_apply a).continuousOn.pow _) (ContinuousOn.div ?_ ?_ ?_)
  · exact ((Complex.continuous_exp.comp (continuous_apply a)).mul
      ((Polynomial.continuous H).comp (continuous_apply a))).continuousOn
  · exact ((Polynomial.continuous P).comp (continuous_apply a)).continuousOn
  · exact fun z hz => eval_ne_zero_of_mem_polyCircle hρ hP hz a

/-! ## The Vandermonde bookkeeping of `eq:appNF-residue-sum` -/

/-- Two equal arguments kill the Vandermonde product.  This is the cancellation that deletes
every `k`-tuple selecting one root twice, so that `eq:appNF-residue-sum` runs over subsets. -/
theorem vandermondeProd_eq_zero_of_eq {k : ℕ} {t : Fin k → ℂ} {a b : Fin k} (hab : a ≠ b)
    (h : t a = t b) : vandermondeProd t = 0 := by
  simp only [vandermondeProd]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact Finset.prod_eq_zero (Finset.mem_univ a)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [← h, sub_self]))
  · exact Finset.prod_eq_zero (Finset.mem_univ b)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [h, sub_self]))

/-- `Δ(t)²` as a double Leibniz sum over pairs of permutations.  Written this way the integrand
of `eq:appNF-Jk` becomes a finite sum of products of one-variable functions, one contour each. -/
theorem vandermondeProd_sq_expand {k : ℕ} (t : Fin k → ℂ) :
    vandermondeProd t ^ 2 = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
        ∏ a, t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) := by
  rw [sq, ← sum_sign_prod_pow t, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hp : (∏ a, t a ^ ((σ a : ℕ) + (τ a : ℕ)))
      = (∏ j, t j ^ ((σ j : ℕ))) * ∏ j, t j ^ ((τ j : ℕ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => pow_add _ _ _
  rw [hp]
  ring

/-- `Δ(ζ_I) = ∏_{i<j,\ i,j∈I}(ζ_j-ζ_i)` of `eq:appNF-residue-sum`, attached to a subset `I` of
the index set of the roots.  Only its square is used, so the choice of order is immaterial. -/
noncomputable def vandermondeOn {ι : Type*} [LinearOrder ι] (v : ι → ℂ) (I : Finset ι) : ℂ :=
  ∏ i ∈ I, ∏ j ∈ I.filter (fun j => i < j), (v j - v i)

/-- The subset form `vandermondeOn` agrees with the tuple form `vandermondeProd` along the
increasing enumeration of the subset. -/
theorem vandermondeProd_orderEmbOfFin {ι : Type*} [LinearOrder ι] (v : ι → ℂ) {k : ℕ}
    {I : Finset ι} (hI : I.card = k) :
    vandermondeProd (fun a => v (I.orderEmbOfFin hI a)) = vandermondeOn v I := by
  have hfil : ∀ a : Fin k, I.filter (fun j => I.orderEmbOfFin hI a < j)
      = Finset.map (I.orderEmbOfFin hI).toEmbedding (Finset.Ioi a) := by
    intro a
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Ioi, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hj, hlt⟩
      have hj' : j ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]
        exact_mod_cast hj
      obtain ⟨b, rfl⟩ := hj'
      exact ⟨b, (I.orderEmbOfFin hI).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨I.orderEmbOfFin_mem hI b, (I.orderEmbOfFin hI).lt_iff_lt.mpr hb⟩
  have houter := Finset.prod_map (Finset.univ : Finset (Fin k))
    (I.orderEmbOfFin hI).toEmbedding
    (fun i => ∏ j ∈ I.filter (fun j => i < j), (v j - v i))
  rw [Finset.map_orderEmbOfFin_univ I hI] at houter
  simp only [vandermondeProd, vandermondeOn, RelEmbedding.coe_toEmbedding] at houter ⊢
  rw [houter]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hfil a, Finset.prod_map]
  rfl

/-- The summand of the expanded profile attached to one `k`-tuple `φ` of root indices. -/
noncomputable def residueTerm {ι : Type*} (v f : ι → ℂ) {k : ℕ} (φ : Fin k → ι) : ℂ :=
  vandermondeProd (fun a => v (φ a)) ^ 2 * ∏ a, f (φ a)

theorem residueTerm_comp_perm {ι : Type*} (v f : ι → ℂ) {k : ℕ} (φ : Fin k → ι)
    (σ : Equiv.Perm (Fin k)) : residueTerm v f (fun a => φ (σ a)) = residueTerm v f φ := by
  have h1 : vandermondeProd (fun a => v (φ (σ a)))
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * vandermondeProd (fun a => v (φ a)) :=
    vandermondeProd_comp_perm (fun a => v (φ a)) σ
  have h2 : (∏ a, f (φ (σ a))) = ∏ a, f (φ a) := Equiv.prod_comp σ fun a => f (φ a)
  have h3 : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  simp only [residueTerm]
  rw [h1, h2, mul_pow, h3, one_mul]

/-- A `k`-tuple that repeats a root contributes nothing: its Vandermonde factor vanishes. -/
theorem residueTerm_eq_zero_of_not_injective {ι : Type*} (v f : ι → ℂ) {k : ℕ} (φ : Fin k → ι)
    (hφ : ¬ Function.Injective φ) : residueTerm v f φ = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hφ
  simp only [residueTerm]
  rw [vandermondeProd_eq_zero_of_eq (t := fun a => v (φ a)) hne (by simp [hab]),
    zero_pow (two_ne_zero), zero_mul]

theorem residueTerm_orderEmbOfFin {ι : Type*} [LinearOrder ι] (v f : ι → ℂ) {k : ℕ}
    {I : Finset ι} (hI : I.card = k) :
    residueTerm v f (fun a => I.orderEmbOfFin hI a) = vandermondeOn v I ^ 2 * ∏ i ∈ I, f i := by
  have hprod := Finset.prod_map (Finset.univ : Finset (Fin k))
    (I.orderEmbOfFin hI).toEmbedding f
  rw [Finset.map_orderEmbOfFin_univ I hI] at hprod
  simp only [residueTerm, RelEmbedding.coe_toEmbedding] at hprod ⊢
  rw [vandermondeProd_orderEmbOfFin v hI, hprod]

/-- **The `k!` collapse.**  A permutation-invariant weight that vanishes on repeated tuples sums
over all `k`-tuples of roots to `k!` times its sum over `k`-element subsets: each unordered
subset arises in `k!` orders, which is what cancels the prefactor `1/k!` of `eq:appNF-Jk`. -/
theorem sum_piFinset_eq_powersetCard {ι : Type*} [LinearOrder ι] {k : ℕ} (s : Finset ι)
    (W : (Fin k → ι) → ℂ) (V : Finset ι → ℂ)
    (hperm : ∀ (φ : Fin k → ι) (σ : Equiv.Perm (Fin k)), W (fun a => φ (σ a)) = W φ)
    (hzero : ∀ φ : Fin k → ι, ¬ Function.Injective φ → W φ = 0)
    (hV : ∀ (I : Finset ι) (hI : I.card = k), V I = W (fun a => I.orderEmbOfFin hI a)) :
    ∑ φ ∈ Fintype.piFinset (fun _ : Fin k => s), W φ
      = ∑ I ∈ s.powersetCard k, (Nat.factorial k : ℂ) * V I := by
  classical
  have hfilter : ∑ φ ∈ (Fintype.piFinset fun _ : Fin k => s).filter
        (fun φ => Function.Injective φ), W φ
      = ∑ φ ∈ Fintype.piFinset fun _ : Fin k => s, W φ :=
    Finset.sum_filter_of_ne fun φ _ hne => by
      by_contra hcon
      exact hne (hzero φ hcon)
  have hmaps : ∀ φ ∈ (Fintype.piFinset fun _ : Fin k => s).filter
      (fun φ => Function.Injective φ), Finset.image φ Finset.univ ∈ s.powersetCard k := by
    intro φ hφ
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hφ
    refine Finset.mem_powersetCard.mpr ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
      exact hφ.1 a
    · rw [Finset.card_image_of_injective _ hφ.2, Finset.card_univ, Fintype.card_fin]
  rw [← hfilter, ← Finset.sum_fiberwise_of_maps_to hmaps W]
  refine Finset.sum_congr rfl fun I hI' => ?_
  obtain ⟨hIs, hI⟩ := Finset.mem_powersetCard.mp hI'
  have hfib : ((Fintype.piFinset fun _ : Fin k => s).filter
        (fun φ => Function.Injective φ)).filter (fun φ => Finset.image φ Finset.univ = I)
      = Finset.image (fun σ : Equiv.Perm (Fin k) => fun a => I.orderEmbOfFin hI (σ a))
          Finset.univ := by
    ext φ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨hmem, hinj⟩, himg⟩
      have hmemI : ∀ a, φ a ∈ I := fun a => by
        rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      have hψe : ∀ a, I.orderEmbOfFin hI ((I.orderIsoOfFin hI).symm ⟨φ a, hmemI a⟩) = φ a := by
        intro a
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have hψinj : Function.Injective
          fun a => (I.orderIsoOfFin hI).symm ⟨φ a, hmemI a⟩ := by
        intro a b hab
        refine hinj ?_
        rw [← hψe a, ← hψe b]
        exact congrArg (I.orderEmbOfFin hI) hab
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hψinj),
        funext fun a => hψe a⟩
    · rintro ⟨σ, rfl⟩
      have hinj : Function.Injective fun a => I.orderEmbOfFin hI (σ a) :=
        (I.orderEmbOfFin hI).injective.comp σ.injective
      refine ⟨⟨fun a => hIs (I.orderEmbOfFin_mem hI (σ a)), hinj⟩, ?_⟩
      have himg : Finset.image (fun a => I.orderEmbOfFin hI (σ a)) Finset.univ
          = Finset.image (I.orderEmbOfFin hI) Finset.univ := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ => ⟨σ a, ha⟩, fun ⟨b, hb⟩ => ⟨σ.symm b, by simpa using hb⟩⟩
      rw [himg, Finset.image_orderEmbOfFin_univ]
  have hinj2 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      (fun a => I.orderEmbOfFin hI (σ a)) = (fun a => I.orderEmbOfFin hI (τ a)) → σ = τ := by
    intro σ _ τ _ h
    ext a
    exact congrArg Fin.val ((I.orderEmbOfFin hI).injective (congrFun h a))
  rw [hfib, Finset.sum_image hinj2,
    Finset.sum_congr rfl (fun σ _ => hperm (fun a => I.orderEmbOfFin hI a) σ),
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    hV I hI]

/-- The algebraic core of `eq:appNF-residue-sum`: after every contour has been evaluated by
residues, the double permutation sum reassembles into `Δ(ζ_I)²` on each `k`-subset. -/
theorem residue_sum_algebra {ι : Type*} [LinearOrder ι] (s : Finset ι) (v f : ι → ℂ) (k : ℕ) :
    ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
          ∏ a, ∑ i ∈ s, v i ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f i
      = ∑ I ∈ s.powersetCard k, (Nat.factorial k : ℂ) *
          (vandermondeOn v I ^ 2 * ∏ i ∈ I, f i) := by
  classical
  have h1 : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      (∏ a, ∑ i ∈ s, v i ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f i)
        = ∑ φ ∈ Fintype.piFinset fun _ : Fin k => s,
            ∏ a, v (φ a) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f (φ a) := fun p =>
    Finset.prod_univ_sum _ _
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ φ : Fin k → ι,
      (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, v (φ a) ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) * f (φ a))
        = residueTerm v f φ := by
    intro φ
    have hexp := vandermondeProd_sq_expand fun a => v (φ a)
    simp only [residueTerm, hexp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun φ _ => h2 φ]
  exact sum_piFinset_eq_powersetCard s (residueTerm v f)
    (fun I => vandermondeOn v I ^ 2 * ∏ i ∈ I, f i)
    (residueTerm_comp_perm v f) (residueTerm_eq_zero_of_not_injective v f)
    fun I hI => (residueTerm_orderEmbOfFin v f hI).symm

/-! ## `eq:appNF-residue-sum` -/

/-- **`lem:appNF-collision`, `eq:appNF-residue-sum`** in the form the residue calculus produces
it.  For `P = ∏_{i∈s}(X-ζ_i)` with the `ζ_i` distinct and inside the contour,
`𝒥_k = ∑_{|I|=k} Δ(ζ_I)² ∏_{i∈I} e^{ζ_i}H(ζ_i)/P'(ζ_i)`.

No bound on `deg H` and no bound relating `k` to `deg P` is needed: for `k > deg P` the index
set of `k`-subsets is empty and the sum is `0`. -/
theorem Jk_eq_residue_sum_weight {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ i ∈ s, ‖v i‖ < ρ) (k : ℕ) :
    Jk H (Lagrange.nodal s v) k ρ
      = ∑ I ∈ s.powersetCard k, vandermondeOn v I ^ 2 *
          ∏ i ∈ I, (Complex.exp (v i) * H.eval (v i)
            / (derivative (Lagrange.nodal s v)).eval (v i)) := by
  have hin : RootsInside (Lagrange.nodal s v) ρ := rootsInside_nodal hr
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hpow : ((2 * π * I : ℂ) ^ k) ≠ 0 := pow_ne_zero k h2
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprodg : ∀ t : Fin k → ℂ,
      (∏ a, Complex.exp (t a)) * ∏ a, (H.eval (t a) / (Lagrange.nodal s v).eval (t a))
        = ∏ a, (Complex.exp (t a) * H.eval (t a) / (Lagrange.nodal s v).eval (t a)) := by
    intro t
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
  -- expand `Δ(z)²` and separate the `k` contours
  have hcong : circleIntegralPow k ρ (profileIntegrand H (Lagrange.nodal s v) k)
      = circleIntegralPow k ρ (fun t => ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp (t a) * H.eval (t a) / (Lagrange.nodal s v).eval (t a)))) :=
    circleIntegralPow_congr fun t _ => by
      simp only [profileIntegrand, Complex.exp_sum, vandermondeProd_sq_expand t,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_mul_distrib, ← hprodg t]
      ring
  have hsum : circleIntegralPow k ρ (fun t => ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
          ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
            (Complex.exp (t a) * H.eval (t a) / (Lagrange.nodal s v).eval (t a))))
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), circleIntegralPow k ρ (fun t =>
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp (t a) * H.eval (t a) / (Lagrange.nodal s v).eval (t a)))) :=
    circleIntegralPow_finset_sum Finset.univ _ fun p _ =>
      (circleIntegrablePow_monomial_profile hρ hin _).const_mul _
  -- evaluate each contour by residues
  have heval : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      circleIntegralPow k ρ (fun t =>
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp (t a) * H.eval (t a) / (Lagrange.nodal s v).eval (t a))))
        = ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ((2 * π * I : ℂ) ^ k * ∏ a, ∑ i ∈ s, v i ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp (v i) * H.eval (v i)
                / (derivative (Lagrange.nodal s v)).eval (v i))) := fun p => by
    rw [circleIntegralPow_const_mul, circleIntegralPow_monomial_profile hv H hρ hr]
  have hpull : ∀ A : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ,
      (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ((2 * π * I : ℂ) ^ k * A p))
        = (2 * π * I : ℂ) ^ k * ∑ p, ((Equiv.Perm.sign p.1 : ℤ) : ℂ) *
            ((Equiv.Perm.sign p.2 : ℤ) : ℂ) * A p := by
    intro A
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hclear : ∀ S : ℂ, (Nat.factorial k : ℂ)⁻¹ * ((2 * π * I : ℂ) ^ k)⁻¹ *
      ((2 * π * I : ℂ) ^ k * ((Nat.factorial k : ℂ) * S)) = S := fun S => by
    field_simp
  rw [Jk, hcong, hsum, Finset.sum_congr rfl fun p _ => heval p, hpull,
    residue_sum_algebra s v (fun i => Complex.exp (v i) * H.eval (v i)
      / (derivative (Lagrange.nodal s v)).eval (v i)) k, ← Finset.mul_sum, hclear]

/-- **`eq:appNF-residue-sum`** in the form printed in `lem:appNF-collision`:
`𝒥_k = ∑_{|I|=k} e^{∑_{i∈I}ζ_i} Δ(ζ_I)² ∏_{i∈I} H(ζ_i)/P'(ζ_i)`. -/
theorem Jk_eq_residue_sum {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ i ∈ s, ‖v i‖ < ρ) (k : ℕ) :
    Jk H (Lagrange.nodal s v) k ρ
      = ∑ I ∈ s.powersetCard k, Complex.exp (∑ i ∈ I, v i) * vandermondeOn v I ^ 2 *
          ∏ i ∈ I, H.eval (v i) / (derivative (Lagrange.nodal s v)).eval (v i) := by
  rw [Jk_eq_residue_sum_weight hv H hρ hr k]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsplit : (∏ i ∈ I, (Complex.exp (v i) * H.eval (v i)
        / (derivative (Lagrange.nodal s v)).eval (v i)))
      = (∏ i ∈ I, Complex.exp (v i)) *
        ∏ i ∈ I, (H.eval (v i) / (derivative (Lagrange.nodal s v)).eval (v i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_div_assoc _ _ _
  rw [hsplit, ← Complex.exp_sum]
  ring

/-- The hypothesis class of `eq:appNF-residue-sum` is exactly "monic with simple roots": every
monic `p ∈ ℂ[X]` whose root multiset is squarefree is `∏_i (X - ζ_i)` for an injective family
of `deg p` nodes, which is the presentation `Jk_eq_residue_sum` consumes. -/
theorem exists_nodal_of_monic_of_nodup {p : ℂ[X]} (hp : p.Monic) (hnd : p.roots.Nodup) :
    ∃ v : Fin p.natDegree → ℂ, Function.Injective v ∧ p = Lagrange.nodal Finset.univ v := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hsplit : p = (p.roots.map fun a => X - C a).prod := hsplits.eq_prod_roots_of_monic hp
  have hscard : p.roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, Polynomial.splits_iff_card_roots.mp hsplits]
  have hval : p.roots.toFinset.val = p.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  have hprod : p = ∏ x ∈ p.roots.toFinset, (X - C x) := by
    rw [Finset.prod_eq_multiset_prod, hval]
    exact hsplit
  refine ⟨fun i => ((finCongr hscard.symm).trans p.roots.toFinset.equivFin.symm i : ℂ),
    Subtype.coe_injective.comp (Equiv.injective _), ?_⟩
  have he := Equiv.prod_comp ((finCongr hscard.symm).trans p.roots.toFinset.equivFin.symm)
    fun x : p.roots.toFinset => X - C (x : ℂ)
  rw [Finset.prod_coe_sort p.roots.toFinset fun x => X - C x] at he
  rw [Lagrange.nodal, he]
  exact hprod

/-! ## Contour independence at repeated roots

`Jk_contour_independent` reads the independence off the residue formula, so it carries the
distinct-root hypothesis the formula needs.  It holds for **every** `P` whose roots lie inside
both circles, repeated roots included, and for a different reason: expanding `Δ(z)²` separates
the integrand into a finite sum of products of one-variable functions, and each one-variable
factor `z^m e^z H(z)/P(z)` is holomorphic on the closed annulus between the two circles, where
`P` cannot vanish.  Cauchy--Goursat for the annulus then moves each factor. -/

/-- The separated form of the integrand: expanding `Δ(z)²` by `vandermondeProd_sq_expand` and
`e^{∑z_a}` by `Complex.exp_sum` writes `eq:appNF-Jk`'s integrand as a finite sum of products of
one-variable functions, one summand per pair of permutations. -/
theorem profileIntegrand_eq_sum {H P : ℂ[X]} {k : ℕ} (t : Fin k → ℂ) :
    profileIntegrand H P k t
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp (t a) * H.eval (t a) / P.eval (t a))) := by
  rw [profileIntegrand, vandermondeProd_sq_expand, Complex.exp_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsplit : ∏ a, (t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
        (Complex.exp (t a) * H.eval (t a) / P.eval (t a)))
      = (∏ a, Complex.exp (t a)) * (∏ a, t a ^ ((p.1 a : ℕ) + (p.2 a : ℕ))) *
        ∏ a, H.eval (t a) / P.eval (t a) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by ring
  rw [hsplit]
  ring

set_option maxHeartbeats 1000000 in
-- Same `k`-fold Fubini as `Expansion.circleIntegralPow_vandermondeSq_prod`, with the profile
-- integrand's quotient carried through every factor; it exceeds the default budget.
/-- The `k`-fold integral of `eq:appNF-Jk`, separated.  Every summand is integrable by
`circleIntegrablePow_monomial_profile`, and Fubini turns each product into a product of
one-variable contour integrals. -/
theorem circleIntegralPow_profileIntegrand_eq {H P : ℂ[X]} {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : RootsInside P ρ) :
    circleIntegralPow k ρ (profileIntegrand H P k)
      = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, ∮ z in C((0 : ℂ), ρ), z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp z * H.eval z / P.eval z) := by
  classical
  rw [circleIntegralPow_congr (fun t _ => profileIntegrand_eq_sum t),
    circleIntegralPow_finset_sum _ _ (fun p _ =>
      (circleIntegrablePow_monomial_profile hρ hP
        (fun a => (p.1 a : ℕ) + (p.2 a : ℕ))).const_mul _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [circleIntegralPow_const_mul,
    circleIntegralPow_prod (k := k) ρ (fun a z => z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
      (Complex.exp z * H.eval z / P.eval z))]

/-- **One admissible circle serves as well as another, at repeated roots too.**  Between two
circles both enclosing every root of `P`, the one-variable factor `z^m e^z H(z)/P(z)` is
holomorphic — `P` has no zero of modulus at least the smaller radius — so Cauchy--Goursat for
the annulus moves the contour.  No residue formula and no simplicity of the roots enters. -/
theorem circleIntegral_monomial_profile_indep {H P : ℂ[X]} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) (h₁ : RootsInside P ρ₁) (h₂ : RootsInside P ρ₂) (m : ℕ) :
    (∮ z in C((0 : ℂ), ρ₁), z ^ m * (Complex.exp z * H.eval z / P.eval z))
      = ∮ z in C((0 : ℂ), ρ₂), z ^ m * (Complex.exp z * H.eval z / P.eval z) := by
  -- The statement is symmetric in the two radii, so it is enough to treat `ρ₁ ≤ ρ₂`.
  have key : ∀ r R : ℝ, 0 < r → r ≤ R → RootsInside P r →
      (∮ z in C((0 : ℂ), R), z ^ m * (Complex.exp z * H.eval z / P.eval z))
        = ∮ z in C((0 : ℂ), r), z ^ m * (Complex.exp z * H.eval z / P.eval z) := by
    intro r R hr hle hPr
    have hne : ∀ z : ℂ, r ≤ ‖z‖ → P.eval z ≠ 0 := by
      intro z hz hzero
      have := hPr z hzero
      linarith
    have hHc : Continuous fun z : ℂ => H.eval z := Polynomial.continuous H
    have hPc : Continuous fun z : ℂ => P.eval z := Polynomial.continuous P
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle
      Set.countable_empty ?_ ?_
    · refine ContinuousOn.mul ((continuous_pow m).continuousOn) (ContinuousOn.div ?_ ?_ ?_)
      · exact (Complex.continuous_exp.mul hHc).continuousOn
      · exact hPc.continuousOn
      · intro z hz
        refine hne z ?_
        have hz2 := hz.2
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz2
        exact hz2
    · intro z hz
      have hzr : r ≤ ‖z‖ := by
        have hz1 := hz.1.2
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz1
        exact hz1.le
      have hH : DifferentiableAt ℂ (fun w : ℂ => H.eval w) z := (Polynomial.differentiable H) z
      have hPz : DifferentiableAt ℂ (fun w : ℂ => P.eval w) z := (Polynomial.differentiable P) z
      exact (differentiableAt_pow m).mul
        (((Complex.differentiable_exp z).mul hH).div hPz (hne z hzr))
  rcases le_total ρ₁ ρ₂ with hle | hle
  · exact (key ρ₁ ρ₂ hρ₁ hle h₁).symm
  · exact key ρ₂ ρ₁ hρ₂ hle h₂

/-- **`lem:appNF-collision`, contour independence, without the distinct-root hypothesis.**  Two
circles both enclosing every root of `P` give the same `𝒥_k`, repeated roots included.  This is
the clause the paper attaches to removability rather than to the discriminant: the integral is
defined for every face, and its value does not depend on which admissible circle computes it. -/
theorem Jk_contour_independent_of_rootsInside {H P : ℂ[X]} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) (h₁ : RootsInside P ρ₁) (h₂ : RootsInside P ρ₂) (k : ℕ) :
    Jk H P k ρ₁ = Jk H P k ρ₂ := by
  rw [Jk, Jk, circleIntegralPow_profileIntegrand_eq hρ₁ h₁,
    circleIntegralPow_profileIntegrand_eq hρ₂ h₂]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
  exact circleIntegral_monomial_profile_indep hρ₁ hρ₂ h₁ h₂ _

/-! ## One circle for a whole compact parameter set

`lem:appNF-collision` is stated uniformly for `λ` in a compact set: the same contour computes
`𝒥_k(λ)` for every parameter there.  That is a compactness statement about the nodes and
nothing else — a continuous family of nodes over a compact base is bounded, so one radius
encloses all of them at once.  Combined with `Jk_contour_independent_of_rootsInside` it says
the value does not depend on which admissible circle is used, at any parameter, repeated roots
included. -/

/-- **One radius encloses every node of every member.**  For nodes depending continuously on a
parameter ranging over a compact set, a single `ρ` works for the whole family.  The witness is
`1 + ∑_{i ∈ s} M_i` with `M_i` the maximum of `‖v_λ i‖` over the parameter set, which exists
because a continuous function on a compact set attains its bounds. -/
theorem exists_rootsInside_of_isCompact {ι : Type*} {K : Set ℂ}
    (hK : IsCompact K) {v : ℂ → ι → ℂ} (s : Finset ι)
    (hv : ∀ i, ContinuousOn (fun l => v l i) K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ l ∈ K, ∀ i ∈ s, ‖v l i‖ < ρ := by
  classical
  have hbdd : ∀ i : ι, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ l ∈ K, ‖v l i‖ ≤ Mi := by
    intro i
    rcases K.eq_empty_or_nonempty with hKe | hne
    · exact ⟨0, le_refl 0, by simp [hKe]⟩
    · obtain ⟨l₀, hl₀, hmax⟩ := hK.exists_isMaxOn hne (hv i).norm
      exact ⟨‖v l₀ i‖, norm_nonneg _, fun l hl => isMaxOn_iff.mp hmax l hl⟩
  choose M hM0 hM using hbdd
  refine ⟨1 + ∑ i ∈ s, M i, ?_, fun l hl i hi => ?_⟩
  · have : (0 : ℝ) ≤ ∑ i ∈ s, M i := Finset.sum_nonneg fun i _ => hM0 i
    linarith
  · have hle : M i ≤ ∑ j ∈ s, M j := Finset.single_le_sum (fun j _ => hM0 j) hi
    have := hM i l hl
    linarith

/-- **`lem:appNF-collision`, the uniform clause.**  One circle serves the whole compact
parameter set: there is a `ρ` inside which every node of every `P_λ` lies, so `𝒥_k(λ)` is
defined by that one contour for every `λ ∈ K` — and by
`Jk_contour_independent_of_rootsInside` its value is the same for any other admissible
choice. -/
theorem exists_uniform_contour {ι : Type*} {K : Set ℂ} (hK : IsCompact K)
    {v : ℂ → ι → ℂ} (s : Finset ι) (hv : ∀ i, ContinuousOn (fun l => v l i) K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ l ∈ K, RootsInside (Lagrange.nodal s (v l)) ρ := by
  obtain ⟨ρ, hρ, hall⟩ := exists_rootsInside_of_isCompact hK s hv
  exact ⟨ρ, hρ, fun l hl => rootsInside_nodal (hall l hl)⟩

/-- The uniform contour computes the same profile as any other admissible one, at every
parameter and with no hypothesis on the multiplicities. -/
theorem Jk_eq_of_uniform_contour {ι : Type*} {K : Set ℂ} {v : ℂ → ι → ℂ}
    {s : Finset ι} {ρ : ℝ} (hρ : 0 < ρ) (huni : ∀ l ∈ K, RootsInside (Lagrange.nodal s (v l)) ρ)
    (H : ℂ[X]) (k : ℕ) {l : ℂ} (hl : l ∈ K) {ρ' : ℝ} (hρ' : 0 < ρ')
    (h' : RootsInside (Lagrange.nodal s (v l)) ρ') :
    Jk H (Lagrange.nodal s (v l)) k ρ = Jk H (Lagrange.nodal s (v l)) k ρ' :=
  Jk_contour_independent_of_rootsInside hρ hρ' (huni l hl) h' k

/-! ## Holomorphy in the face parameter

`lem:appNF-collision` treats `𝒥_k` as holomorphic in the face parameter `λ`.  For the faces the
paper actually produces the parameter enters as a **level**: the transverse face of
`thm:repeated-factor` is `P_λ(z) = z^m + λ/K_+`, numerator face `1`, so `λ` appears only through
`1/(P₀(z) - λ)` after the constant is absorbed.

That is the resolvent shape, and `Shields.hasDerivAt_circleIntegral_inv_sub` differentiates it
with no differentiation under the integral sign.  Combined with the separation above — the
`k`-fold integral is a finite sum of products of one-variable integrals — holomorphy of `𝒥_k`
follows from holomorphy of each factor by the sum and product rules.

Nothing here asks the roots to be distinct: the separation holds at a collision and so does the
resolvent estimate. -/

/-- One separated factor is holomorphic in the level.  The weight `z^m e^z H(z)` is continuous
on the contour and carries no `λ`, so this is `Shields.hasDerivAt_circleIntegral_inv_sub` with
that weight. -/
theorem differentiableAt_circleIntegral_level {H P₀ : ℂ[X]} {ρ : ℝ} {l₀ : ℂ} (m : ℕ)
    (hρ : 0 < ρ) (hne : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, P₀.eval z - l₀ ≠ 0) :
    DifferentiableAt ℂ
      (fun l : ℂ => ∮ z in C((0 : ℂ), ρ), z ^ m * (Complex.exp z * H.eval z /
        (P₀ - Polynomial.C l).eval z)) l₀ := by
  have hK : ContinuousOn (fun z : ℂ => z ^ m * (Complex.exp z * H.eval z))
      (Metric.sphere (0 : ℂ) ρ) :=
    (((continuous_pow m).mul (Complex.continuous_exp.mul (Polynomial.continuous H)))).continuousOn
  have hf : ContinuousOn (fun z : ℂ => P₀.eval z) (Metric.sphere (0 : ℂ) ρ) :=
    (Polynomial.continuous P₀).continuousOn
  have hbase := Shields.differentiableAt_circleIntegral_inv_sub hρ (fun z => P₀.eval z)
    (fun z => z ^ m * (Complex.exp z * H.eval z)) hf hK hne
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards with l
  refine circleIntegral.integral_congr hρ.le fun z _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_C, div_eq_mul_inv]
  ring

/-- **`lem:appNF-collision`, holomorphy in the face parameter, at a level.**  `𝒥_k` is
holomorphic in `λ` when the face is `P₀ - λ`: the separated form is a finite sum of products of
one-variable integrals, each holomorphic in the level. -/
theorem differentiableAt_Jk_level {H P₀ : ℂ[X]} {k : ℕ} {ρ : ℝ} {l₀ : ℂ} (hρ : 0 < ρ)
    (hroot : ∀ᶠ l : ℂ in nhds l₀, RootsInside (P₀ - Polynomial.C l) ρ)
    (hne : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, P₀.eval z - l₀ ≠ 0) :
    DifferentiableAt ℂ (fun l : ℂ => Jk H (P₀ - Polynomial.C l) k ρ) l₀ := by
  classical
  have hsep : ∀ᶠ l : ℂ in nhds l₀, Jk H (P₀ - Polynomial.C l) k ρ
      = (Nat.factorial k : ℂ)⁻¹ * ((2 * π * I : ℂ) ^ k)⁻¹ *
        ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
            ∏ a, ∮ z in C((0 : ℂ), ρ), z ^ ((p.1 a : ℕ) + (p.2 a : ℕ)) *
              (Complex.exp z * H.eval z / (P₀ - Polynomial.C l).eval z) := by
    filter_upwards [hroot] with l hl
    rw [Jk, circleIntegralPow_profileIntegrand_eq hρ hl]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hsep
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun p _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun a _ =>
    differentiableAt_circleIntegral_level _ hρ hne

/-! ## Consequences of `lem:appNF-collision` -/

/-- **Contour independence.**  Two circles both enclosing every root give the same `𝒥_k`: the
residue formula `eq:appNF-residue-sum` has no `ρ` in it. -/
theorem Jk_contour_independent {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hr₁ : ∀ i ∈ s, ‖v i‖ < ρ₁) (hr₂ : ∀ i ∈ s, ‖v i‖ < ρ₂) (k : ℕ) :
    Jk H (Lagrange.nodal s v) k ρ₁ = Jk H (Lagrange.nodal s v) k ρ₂ := by
  rw [Jk_eq_residue_sum hv H hρ₁ hr₁ k, Jk_eq_residue_sum hv H hρ₂ hr₂ k]

/-- **`rem:appNF-rank`.**  Past the number of distinct roots the profile vanishes identically:
every `k`-tuple must then repeat a root, and `Δ(ζ_I)² = 0` kills it. -/
theorem Jk_eq_zero_of_card_lt {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ i ∈ s, ‖v i‖ < ρ) {k : ℕ}
    (hk : s.card < k) : Jk H (Lagrange.nodal s v) k ρ = 0 := by
  rw [Jk_eq_residue_sum hv H hρ hr k, Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty]

/-- `rem:appNF-rank` read off the degree: `k > deg P` forces `𝒥_k ≡ 0`, so the largest `k` with
`𝒥_k \not\equiv 0` is bounded by the number of distinct roots. -/
theorem Jk_eq_zero_of_natDegree_lt {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (H : ℂ[X]) {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ i ∈ s, ‖v i‖ < ρ) {k : ℕ}
    (hk : (Lagrange.nodal s v).natDegree < k) : Jk H (Lagrange.nodal s v) k ρ = 0 :=
  Jk_eq_zero_of_card_lt hv H hρ hr (by rwa [Lagrange.natDegree_nodal] at hk)

/-! ## The recentering identity `eq:appNF-translation` -/

theorem eval_comp_sub_C (p : ℂ[X]) (α z : ℂ) : (p.comp (X - C α)).eval z = p.eval (z - α) := by
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem derivative_comp_sub_C (p : ℂ[X]) (α : ℂ) :
    derivative (p.comp (X - C α)) = (derivative p).comp (X - C α) := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]

/-- Recentering the nodes: `∏_{i∈s}(X-ζ_i) = (∏_{i∈s}(X-(ζ_i-α))) ∘ (X-α)`. -/
theorem nodal_comp_sub_C {ι : Type*} (s : Finset ι) (v : ι → ℂ) (α : ℂ) :
    Lagrange.nodal s v = (Lagrange.nodal s fun i => v i - α).comp (X - C α) := by
  simp only [Lagrange.nodal, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_comp, X_comp, C_comp, map_sub]
  ring

/-- **`eq:appNF-translation` at the level of the integrand.**  With `P = Q(\cdot-α)` and
`H = G(\cdot-α)`, the integrand of `eq:appNF-Jk` at `z` equals `e^{kα}` times the integrand
for `(G,Q)` at `z-α`.  No hypothesis on the roots of `Q` enters. -/
theorem profileIntegrand_translate (G Q : ℂ[X]) (α : ℂ) (k : ℕ) (t : Fin k → ℂ) :
    profileIntegrand (G.comp (X - C α)) (Q.comp (X - C α)) k t
      = Complex.exp (k * α) * profileIntegrand G Q k fun a => t a - α := by
  simp only [profileIntegrand, eval_comp_sub_C]
  have hV : vandermondeProd (fun a => t a - α) = vandermondeProd t := by
    simp only [vandermondeProd]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => by ring
  have hS : Complex.exp (∑ a, t a)
      = Complex.exp (k * α) * Complex.exp (∑ a, (t a - α)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hV, hS]
  ring

/-- **`eq:appNF-translation`.**  `𝒥_k(H,P) = e^{kα}𝒥_k(G,Q)` for `P = Q(\cdot-α)`,
`H = G(\cdot-α)`, each profile taken on a circle enclosing its own roots.  The two contours are
unrelated: the translate of a circle about the origin is not one, and contour independence
(`Jk_contour_independent`) is what makes the statement well posed. -/
theorem Jk_translate {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (G : ℂ[X]) (α : ℂ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hr : ∀ i ∈ s, ‖v i‖ < ρ) (hr' : ∀ i ∈ s, ‖v i - α‖ < ρ') (k : ℕ) :
    Jk (G.comp (X - C α)) (Lagrange.nodal s v) k ρ
      = Complex.exp (k * α) * Jk G (Lagrange.nodal s fun i => v i - α) k ρ' := by
  have hv' : Set.InjOn (fun i => v i - α) (s : Set ι) := fun i hi j hj hij =>
    hv hi hj (sub_left_inj.mp hij)
  have hw : Lagrange.nodal s v = (Lagrange.nodal s fun i => v i - α).comp (X - C α) :=
    nodal_comp_sub_C s v α
  have hProd : ∀ i : ι, (G.comp (X - C α)).eval (v i)
        / (derivative (Lagrange.nodal s v)).eval (v i)
      = G.eval (v i - α) / (derivative (Lagrange.nodal s fun j => v j - α)).eval (v i - α) := by
    intro i
    rw [eval_comp_sub_C, hw, derivative_comp_sub_C, eval_comp_sub_C]
  rw [Jk_eq_residue_sum hv _ hρ hr k, Jk_eq_residue_sum hv' G hρ' hr' k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨-, hJcard⟩ := Finset.mem_powersetCard.mp hJ
  have hVan : vandermondeOn (fun i => v i - α) J = vandermondeOn v J := by
    simp only [vandermondeOn]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  have hExp : Complex.exp (∑ i ∈ J, v i)
      = Complex.exp (k * α) * Complex.exp (∑ i ∈ J, (v i - α)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, hJcard, nsmul_eq_mul]
    ring
  rw [hVan, hExp, Finset.prod_congr rfl fun i _ => hProd i]
  ring

/-- The zero set of the profile is unmoved by recentering, since `e^{kα} ≠ 0`.  This is the
form in which `eq:appNF-translation` is used: `r_eff` is a translation invariant. -/
theorem Jk_eq_zero_iff_translate {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) (G : ℂ[X]) (α : ℂ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hr : ∀ i ∈ s, ‖v i‖ < ρ) (hr' : ∀ i ∈ s, ‖v i - α‖ < ρ') (k : ℕ) :
    Jk (G.comp (X - C α)) (Lagrange.nodal s v) k ρ = 0
      ↔ Jk G (Lagrange.nodal s fun i => v i - α) k ρ' = 0 := by
  rw [Jk_translate hv G α hρ hρ' hr hr' k, mul_eq_zero]
  simp [Complex.exp_ne_zero]

end NewtonBoundary
