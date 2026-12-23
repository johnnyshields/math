/-
# Root packets: counting, power sums and coefficient convergence

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform
meromorphic Andréief and residue estimates» (`app:uniform-asymptotics`,
`lem:app-root-convergence`, `lem:app-subset-gap`).

The lemma tracks the zeros of the pencil `H_z(t) = (1 - z) C(t) + z A(t)` of `eq:app-Hz`
across a spectral neighborhood and along the polynomial approximants `H_{N,z}` of
`eq:app-approximants`.  Individual zeros collide, so nothing about them is holomorphic in
`z`; what is holomorphic, and what the paper actually uses, is the monic degree-`k`
**packet polynomial** `W_z` whose roots are the enclosed zeros.

Two departures from the paper's route, forced by what Mathlib carries:

* **Count stability is proved from uniform convergence of `H_N` and of `H_N'` on the
  contour, not by a Rouché homotopy.**  Both counts are circle integrals of a logarithmic
  derivative, the integrands converge uniformly on the contour, so the integrals converge,
  and two integers whose `2πi`-multiples lie within `2π` are equal.  Mathlib has no Rouché
  theorem, and the one in `ZeroCounting.lean` is conditional on exactly the count this step
  produces.
* **The local Weierstrass factorization is a hypothesis, not a theorem.**  Mathlib has no
  factorization of a holomorphic function over its zeros in a disc, so `PacketFactor`
  carries `f = (∏ j, (t - aⱼ)) * g` with `g` entire and zero-free on the closed disc.  Every
  result below is stated against that structure, which is what the analytic input supplies.

What is proved:

* **The weighted argument principle.**  For entire `φ`,
  `∮_{|t| = r} φ(t) f'(t)/f(t) dt = 2πi ∑_j φ(aⱼ)`, built from Cauchy's integral formula on
  each root factor and Cauchy–Goursat on the cofactor.  `φ = 1` is the count and `φ = t^m`
  the power sums `σ_m` of `eq:app-root-power-sums`.
* **Assertion 1 of `lem:app-root-convergence`.**  `exists_radius_norm_pencilFun_ge` of
  `Deformation.lean` already gives a radius `r₀ > 0` with `|H_z| ≥ 1/2` on `‖t‖ ≤ r₀`,
  uniformly over a compact set of spectral parameters; `exists_radius_norm_edreiH_ge`
  instantiates it at the pencil, so that disc is zero-free.  Assertion 1(iii), that the
  contour itself carries no zero, is `PacketFactor.ne_zero_of_norm_eq`.
* **Count stability.**  If the logarithmic derivatives converge uniformly on the contour,
  the packet cardinalities are eventually equal.
* **Convergence of the packet polynomial, `eq:app-Weierstrass-convergence`.**  Uniform
  convergence on the contour gives convergence of every power sum `σ_m`; Newton's identities
  over a field of characteristic zero turn that into convergence of the elementary symmetric
  functions, and Vieta into convergence of the coefficients of `W_{N,z} → W_z`.  This is the
  step that survives internal collisions: only symmetric functions of the packet appear.
* **`eq:app-R-products`.**  `(-1)^k W_z(0) = ∏_j aⱼ`, and that product converges too.
* **Covering half of `lem:app-subset-gap`.**  A compact set of spectral parameters on which
  the pencil is zero-free along a fixed contour is covered by finitely many open sets, each
  carrying its own `c_j > 0` with `|H_z| ≥ c_j` on the contour, which is
  `eq:app-denominator-lower`.  Feeding each `c_j` to `eventually_half_le_norm` of
  `Approximants.lean` gives the `c_j / 2` clause for the approximants.

Not formalized: holomorphy of `z ↦ W_z` in the spectral parameter, assertion 3.  It needs
differentiation under the circle integral with a complex parameter; Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` covers `RCLike` parameters, so the route
is open, but it is not carried out here and no result below asserts it.

`scripts/verify_lean_root_convergence.py` checks the weighted argument principle against
independently computed roots, the factored form, count stability without Rouché, the Newton
recursion and its forward solution, coefficientwise convergence of `W_{N,z}`, holomorphy of
the power sums in `z`, and that dropping either cofactor hypothesis breaks the count.

Sorry-free.
-/
import Mathlib
import EdreiClass.Approximants
import EdreiClass.Deformation
import Shields.Analysis.Complex.ArgumentPrinciple.Weighted

open Filter Topology Set

namespace EdreiClass

export Shields (PacketFactor card_eq_of_norm_circleIntegral_sub_lt esymmC esymmC_zero
  eval_psum eventually_card_eq mul_esymmC_eq_sum neg_one_pow_mul_packetPoly_coeff_zero
  norm_two_pi_I packetPoly_coeff packetPoly_coeff_of_lt packetPoly_monic packetPoly_natDegree
  tendstoUniformlyOn_logDeriv tendstoUniformlyOn_pow_mul tendsto_esymmC_of_tendsto_psum
  tendsto_packetPoly_coeff tendsto_psum_root tendsto_root_prod)

/-! ### The local Weierstrass factorization -/

/-! ### The weighted argument principle -/

/-! ### Newton's identities over the complex numbers -/

/-! ### The packet polynomial

`packetPoly` is `AndreiefRep`'s monic `∏_j (X - aⱼ)`; what is added here is its degree, its
Vieta coefficients and their convergence. -/

/-! ### `eq:app-Weierstrass-convergence` -/

/-! ### Assertion 1: the zero-free disc at the origin -/

/-- `lem:app-root-convergence` assertion 1 for the pencil of `eq:app-Hz`: a radius `r₀ > 0`,
uniform over a compact set of spectral parameters, inside which `H_z` has no zero. -/
theorem exists_radius_norm_edreiH_ge {α β : ℕ → ℝ} (hα : Summable fun i ↦ |α i|)
    (hβ : Summable fun j ↦ |β j|) (γ : ℝ) {U : Set ℂ} (hU : IsCompact U) :
    ∃ r₀ > (0 : ℝ), ∀ z ∈ U, ∀ t : ℂ, ‖t‖ ≤ r₀ → 2⁻¹ ≤ ‖edreiH γ α β z t‖ := by
  have hA0 : edreiA γ α 0 = 1 := by simp [edreiA, linTProd]
  have hC0 : edreiC β 0 = 1 := by simp [edreiC, linTProd]
  exact exists_radius_norm_pencilFun_ge (differentiable_edreiA hα γ).continuous
    (differentiable_edreiC hβ).continuous hA0 hC0 hU

/-! ### Covering half of `lem:app-subset-gap` -/

/-- **One constant, with no cover, at a fixed radius.**  On a compact set of parameters at each of
which a jointly continuous pencil is zero-free along `‖t‖ = r`, a *single* positive constant bounds
`‖g z t‖` from below over the whole set and the whole contour: `K ×ˢ sphere` is compact and `‖g‖`
is continuous and positive there, so it attains a positive minimum.

This is stronger than collapsing the cover produced below, and it locates what that cover is really
for.  A **constant** at a fixed radius needs no cover.  A **radius** does: no single `r` separates a
packet from the remaining roots over a whole compact parameter set even where the gap holds at every
point of it — packet modulus `1+z` against remainder `2+z` on `z ∈ [0,1]` has `sup = inf = 2`, so a
separating radius would have to exceed and fall below `2` at once, while one exists at each
individual parameter (`scripts/verify_lean_gap_bridge.py`, section 4).  That is why
`lem:app-subset-gap` carries a finite cover with its own `R_j` per piece.  The cover there is
structural; it is not needed for the constants. -/
theorem exists_uniform_norm_ge {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {g : ℂ → ℂ → ℂ} (hg : Continuous fun p : ℂ × ℂ ↦ g p.1 p.2) {r : ℝ} (hr : 0 < r)
    (hne : ∀ z ∈ K, ∀ t : ℂ, ‖t‖ = r → g z t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ t : ℂ, ‖t‖ = r → c ≤ ‖g z t‖ := by
  obtain ⟨z₀, hz₀⟩ := hKne
  have hprod : IsCompact (K ×ˢ Metric.sphere (0 : ℂ) r) := hK.prod (isCompact_sphere _ _)
  have hprodne : (K ×ˢ Metric.sphere (0 : ℂ) r).Nonempty :=
    ⟨(z₀, (r : ℂ)), hz₀, by simp [abs_of_pos hr]⟩
  obtain ⟨q, hq, hmin⟩ := hprod.exists_isMinOn hprodne hg.norm.continuousOn
  refine ⟨‖g q.1 q.2‖,
    norm_pos_iff.mpr (hne q.1 hq.1 q.2 (mem_sphere_zero_iff_norm.mp hq.2)),
    fun z hz t ht => isMinOn_iff.mp hmin (z, t) ⟨hz, mem_sphere_zero_iff_norm.mpr ht⟩⟩

/-- `eq:app-denominator-lower` with its covering: a compact set of spectral parameters on
which a jointly continuous pencil is zero-free along the contour `‖t‖ = r` is covered by
finitely many open sets, each carrying a positive lower bound for `‖g z t‖` on the contour.
Feeding each `c z` to `eventually_half_le_norm` gives the `c z / 2` clause. -/
theorem exists_finite_cover_norm_ge {K : Set ℂ} (hK : IsCompact K) {g : ℂ → ℂ → ℂ}
    (hg : Continuous fun p : ℂ × ℂ ↦ g p.1 p.2) {r : ℝ} (hr : 0 < r)
    (hne : ∀ z ∈ K, ∀ t : ℂ, ‖t‖ = r → g z t ≠ 0) :
    ∃ (S : Set ℂ) (V : ℂ → Set ℂ) (c : ℂ → ℝ),
      S.Finite ∧ (∀ z ∈ S, IsOpen (V z)) ∧ (K ⊆ ⋃ z ∈ S, V z) ∧
      ∀ z ∈ S, 0 < c z ∧ ∀ w ∈ V z, ∀ t : ℂ, ‖t‖ = r → c z ≤ ‖g w t‖ := by
  classical
  have hsph : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere _ _
  have hsphne : (Metric.sphere (0 : ℂ) r).Nonempty := ⟨(r : ℂ), by simp [abs_of_pos hr]⟩
  have key : ∀ z ∈ K, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ ∃ c : ℝ, 0 < c ∧
      ∀ w ∈ V, ∀ t : ℂ, ‖t‖ = r → c ≤ ‖g w t‖ := by
    intro z hz
    have hgz : Continuous fun t : ℂ ↦ g z t :=
      hg.comp (continuous_const.prodMk continuous_id)
    obtain ⟨t₀, ht₀, hmin⟩ := hsph.exists_isMinOn hsphne hgz.norm.continuousOn
    have hpos : 0 < ‖g z t₀‖ :=
      norm_pos_iff.2 (hne z hz t₀ (mem_sphere_zero_iff_norm.1 ht₀))
    have hSopen : IsOpen {p : ℂ × ℂ | ‖g z t₀‖ / 2 < ‖g p.1 p.2‖} :=
      isOpen_lt continuous_const hg.norm
    have hsub : ({z} : Set ℂ) ×ˢ Metric.sphere (0 : ℂ) r
        ⊆ {p : ℂ × ℂ | ‖g z t₀‖ / 2 < ‖g p.1 p.2‖} := by
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      rw [Set.mem_singleton_iff] at hw
      subst hw
      have hle := isMinOn_iff.1 hmin t ht
      change ‖g w t₀‖ / 2 < ‖g w t‖
      linarith
    obtain ⟨V, W, hV, _, hzV, hsphW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton hsph hSopen hsub
    refine ⟨V, hV, Set.singleton_subset_iff.1 hzV, ‖g z t₀‖ / 2, by linarith,
      fun w hw t ht ↦ ?_⟩
    have hmem : (w, t) ∈ {p : ℂ × ℂ | ‖g z t₀‖ / 2 < ‖g p.1 p.2‖} :=
      hVW ⟨hw, hsphW (mem_sphere_zero_iff_norm.2 ht)⟩
    exact le_of_lt hmem
  choose! V hVopen hVmem c hc0 hcbd using key
  obtain ⟨S, hSK, hSfin, hScov⟩ :=
    hK.elim_finite_subcover_image (b := K) (c := V) (fun z hz ↦ hVopen z hz)
      (fun z hz ↦ mem_iUnion₂.2 ⟨z, hz, hVmem z hz⟩)
  exact ⟨S, V, c, hSfin, fun z hz ↦ hVopen z (hSK hz), hScov,
    fun z hz ↦ ⟨hc0 z (hSK hz), hcbd z (hSK hz)⟩⟩

end EdreiClass
