/-
# The uniform Andréief deformation and local packet extraction

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`app:uniform-asymptotics`, `lem:app-andreief`,
`prop:app-local-extraction`).

Contents.

* The pencil `H_z = (1-z)C + zA` of `eq:app-Hz` as a function of the two variables,
  which `hpPoly` is the polynomial case of: `lem:app-andreief` runs the same
  identity on the Schoenberg--Edrei pencil and on the polynomial approximants
  `eq:app-approximants` at once.
* `eq:app-andreief` and `eq:app-andreief-N` are one theorem,
  `det_staircase_eq_andreief_of_taylor`: the Andréief representation of
  `AndreiefRep` with the symbol freed from being a quotient of polynomials.
* The radius `r_0` of `lem:app-andreief`: `H_z(0) = 1`, so on a compact parameter
  set one disc is free of zeros of `H_z` for every parameter at once, and of
  zeros of `H_{N,z}` for all large `N`, with the two lower bounds `c` and `c/2`
  of `eq:app-denominator-lower`.
* The last sentence of `lem:app-andreief`: uniform convergence of the kernels on
  the contour forces convergence of the `k`-fold integrals, hence of the
  determinants.
* The one-variable deformation past a cluster of simple poles, and the residue of
  the Andréief kernel at a simple zero of `H_z`, which
  `eq:app-residue-cancellation` rewrites as `ζ^m/(z f'(ζ))`.
* The ML bound for the `k`-fold contour integral and the geometric comparison
  `(s/R)^n` behind `eq:app-local-error`.
* `prop:app-local-extraction` at rank `k = 1`, proved with an explicit constant:
  `𝒟_{n,1} = 𝒜_1 ℜ_1^{-n} + e` with `|e| ≤ C q^n |ℜ_1|^{-n}`.
* `eq:app-relative-error`, the relative form of `eq:app-local-extraction` where
  the amplitude does not vanish.
* Two ingredients of `eq:app-packet-extraction` at general rank: the bound on a
  term leaving `ℓ ≥ 1` variables on the outer contour, and the vanishing of
  `Δ(ζ)^2` on a repeated selected root.  The `2^k`-term expansion of the `k`
  simultaneous deformations that assembles them is not formalized here;
  `det_staircase_eq_root_subset` of `AndreiefRep` states the exact-sum case at
  general rank with the `k`-variable residue evaluation as a hypothesis in its
  type, and the remainder form of that hypothesis is what is missing.

Sorry-free.
-/
import EdreiClass.AndreiefRep
import Mathlib
import Shields.MeasureTheory.Integral.CircleAndreief
import Shields.Analysis.Complex.ResidueDeformation
import Shields.MeasureTheory.Integral.CircleAndreiefBounds

open scoped Real BigOperators NNReal ENNReal Topology
open MeasureTheory Complex Set Filter Metric

namespace EdreiClass

export Shields (angleMeasure_univ instIsFiniteMeasureAngleMeasure
  norm_circleIntegralPow_outer_div_le norm_prod_zpow_of_mem_polyCircle
  tendsto_circleIntegralPow_outer)

export Shields (circleIntegral_deform_of_simplePoles circleIntegral_deform_simple_poles
  circleIntegral_deform_double_poles eq_principalPart_two
  circleIntegral_deform_double_pole_of_quotient circleIntegral_sub_sq_inv
  circleIntegral_finset_sum circleIntegral_sub_inv_of_gt differentiableAt_regularPart
  differentiableOn_update_sub_principalPart regularPart regularPart_at_pole
  regularPart_of_notMem)

export Shields (angleMeasure_eq_box circleIntegralPow_eq_torusIntegral)

/-! ## The pencil with a transcendental symbol

`lem:app-andreief` carries two pencils side by side: the Schoenberg--Edrei pencil
`H_z` of `eq:app-Hz`, whose factors are infinite products, and the polynomial
pencil `H_{N,z}` of `eq:app-HNz` built from the approximants
`eq:app-approximants`.  `hpPoly` covers only the second, so the pencil is taken
here as a function of `z` and `t`. -/

/-- `H_z(t) = (1-z)C(t) + zA(t)` of `eq:app-Hz`. -/
noncomputable def pencilFun (A C : ℂ → ℂ) (z t : ℂ) : ℂ := (1 - z) * C t + z * A t

/-- `F_z = C/H_z`, the kernel of `eq:app-andreief`; `F_{N,z}` of `eq:app-HNz` is
the same expression at the approximants. -/
noncomputable def pencilQuotFun (A C : ℂ → ℂ) (z t : ℂ) : ℂ := C t / pencilFun A C z t

@[simp] theorem pencilFun_polynomial (p : ℂ) (A C : Polynomial ℂ) (t : ℂ) :
    pencilFun (fun w => A.eval w) (fun w => C.eval w) p t = (hpPoly p A C).eval t := by
  simp [pencilFun]

@[simp] theorem pencilQuotFun_polynomial (p : ℂ) (A C : Polynomial ℂ) (t : ℂ) :
    pencilQuotFun (fun w => A.eval w) (fun w => C.eval w) p t = pencilSymbol p A C t := by
  simp [pencilQuotFun, pencilSymbol]

/-- The origin is never a zero of `H_z`.  The Schoenberg--Edrei factors are
normalized by `A(0) = C(0) = 1`, so `H_z(0) = 1` whatever `z` is. -/
@[simp] theorem pencilFun_zero {A C : ℂ → ℂ} (hA : A 0 = 1) (hC : C 0 = 1) (z : ℂ) :
    pencilFun A C z 0 = 1 := by simp [pencilFun, hA, hC]

theorem continuous_pencilFun_uncurry {A C : ℂ → ℂ} (hA : Continuous A) (hC : Continuous C) :
    Continuous fun q : ℂ × ℂ => pencilFun A C q.1 q.2 :=
  ((continuous_const.sub continuous_fst).mul (hC.comp continuous_snd)).add
    (continuous_fst.mul (hA.comp continuous_snd))

theorem differentiable_pencilFun {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) (z : ℂ) : Differentiable ℂ (pencilFun A C z) :=
  fun t => ((hC t).const_mul _).add ((hA t).const_mul _)

/-- `C/H_z` is holomorphic wherever `H_z` does not vanish. -/
theorem differentiableOn_pencilQuotFun {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) {z : ℂ} {s : Set ℂ} (hH : ∀ t ∈ s, pencilFun A C z t ≠ 0) :
    DifferentiableOn ℂ (pencilQuotFun A C z) s :=
  hC.differentiableOn.div (differentiable_pencilFun hA hC z).differentiableOn hH

/-- Replacing the symbols by approximants moves the pencil by at most the two
symbol discrepancies, weighted by `|1 - z|` and `|z|`. -/
theorem norm_pencilFun_sub_le (A C A' C' : ℂ → ℂ) (z t : ℂ) :
    ‖pencilFun A' C' z t - pencilFun A C z t‖
      ≤ (1 + ‖z‖) * ‖C' t - C t‖ + ‖z‖ * ‖A' t - A t‖ := by
  have hrw : pencilFun A' C' z t - pencilFun A C z t
      = (1 - z) * (C' t - C t) + z * (A' t - A t) := by
    simp only [pencilFun]; ring
  calc ‖pencilFun A' C' z t - pencilFun A C z t‖
      ≤ ‖(1 - z) * (C' t - C t)‖ + ‖z * (A' t - A t)‖ := by rw [hrw]; exact norm_add_le _ _
    _ = ‖1 - z‖ * ‖C' t - C t‖ + ‖z‖ * ‖A' t - A t‖ := by rw [norm_mul, norm_mul]
    _ ≤ (1 + ‖z‖) * ‖C' t - C t‖ + ‖z‖ * ‖A' t - A t‖ := by
        gcongr
        exact (norm_sub_le _ _).trans_eq (by rw [norm_one])

/-! ## The radius `r_0` of `lem:app-andreief` -/

/-- **The radius of `lem:app-andreief`, for one pencil.**  On a compact set of
parameters one circle serves them all: `H_z(0) = 1` and `H` is jointly
continuous in `(z,t)`, so `|H_z|` stays above `1/2` on a disc whose radius does
not depend on `z ∈ U`. -/
theorem exists_radius_norm_pencilFun_ge {A C : ℂ → ℂ} (hA : Continuous A) (hC : Continuous C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) {U : Set ℂ} (hU : IsCompact U) :
    ∃ r₀ > (0 : ℝ), ∀ z ∈ U, ∀ t : ℂ, ‖t‖ ≤ r₀ → 2⁻¹ ≤ ‖pencilFun A C z t‖ := by
  have hcont : Continuous fun q : ℂ × ℂ => ‖pencilFun A C q.1 q.2‖ :=
    (continuous_pencilFun_uncurry hA hC).norm
  set V : Set (ℂ × ℂ) := (fun q : ℂ × ℂ => ‖pencilFun A C q.1 q.2‖) ⁻¹' Set.Ioi 2⁻¹ with hVdef
  have hmemV : ∀ z t : ℂ, (z, t) ∈ V ↔ 2⁻¹ < ‖pencilFun A C z t‖ := fun _ _ => Iff.rfl
  have hVopen : IsOpen V := hcont.isOpen_preimage _ isOpen_Ioi
  have hsub : U ×ˢ ({0} : Set ℂ) ⊆ V := by
    rintro ⟨z, t⟩ ⟨-, ht⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    rw [hmemV, pencilFun_zero hA0 hC0, norm_one]
    norm_num
  obtain ⟨u, v, -, hvopen, hUu, hv0, huv⟩ :=
    generalized_tube_lemma hU isCompact_singleton hVopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hvopen 0 (hv0 rfl)
  refine ⟨ε / 2, by positivity, fun z hz t ht => ?_⟩
  have htv : t ∈ v := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact ht.trans_lt (by linarith))
  have hmem : (z, t) ∈ V := huv (Set.mk_mem_prod (hUu hz) htv)
  exact le_of_lt ((hmemV z t).mp hmem)

/-- **The radius of `lem:app-andreief`, for both pencils at once**, with the two
lower bounds `c` and `c/2` of `eq:app-denominator-lower`.  The hypotheses on the
approximants are `eq:app-Cm-convergence` of `lem:app-product-convergence` at
`m = 0`: uniform convergence of the two symbols on a fixed disc. -/
theorem exists_radius_norm_pencilFun_ge_approx {A C : ℂ → ℂ} {AN CN : ℕ → ℂ → ℂ}
    (hA : Continuous A) (hC : Continuous C) (hA0 : A 0 = 1) (hC0 : C 0 = 1)
    {U : Set ℂ} (hU : IsCompact U)
    (hAN : ∀ ε > (0 : ℝ), ∀ᶠ N in atTop, ∀ t : ℂ, ‖t‖ ≤ 1 → ‖AN N t - A t‖ ≤ ε)
    (hCN : ∀ ε > (0 : ℝ), ∀ᶠ N in atTop, ∀ t : ℂ, ‖t‖ ≤ 1 → ‖CN N t - C t‖ ≤ ε) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 ∧
      (∀ z ∈ U, ∀ t : ℂ, ‖t‖ ≤ r₀ → 2⁻¹ ≤ ‖pencilFun A C z t‖) ∧
      ∀ᶠ N in atTop, ∀ z ∈ U, ∀ t : ℂ, ‖t‖ ≤ r₀ → 4⁻¹ ≤ ‖pencilFun (AN N) (CN N) z t‖ := by
  obtain ⟨r₁, hr₁, hlow⟩ := exists_radius_norm_pencilFun_ge hA hC hA0 hC0 hU
  obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall (0 : ℂ)
  set M : ℝ := max R 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMz : ∀ z ∈ U, ‖z‖ ≤ M := fun z hz => by
    have := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  set ε : ℝ := 4⁻¹ / (2 + 2 * M) with hεdef
  have hden : (0 : ℝ) < 2 + 2 * M := by linarith
  have hε : 0 < ε := by rw [hεdef]; positivity
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, min_le_right _ _,
    fun z hz t ht => hlow z hz t (ht.trans (min_le_left _ _)), ?_⟩
  filter_upwards [hAN ε hε, hCN ε hε] with N hAe hCe z hz t ht
  have ht1 : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have hzM := hMz z hz
  have hdiff : ‖pencilFun (AN N) (CN N) z t - pencilFun A C z t‖ ≤ 4⁻¹ := by
    refine (norm_pencilFun_sub_le A C (AN N) (CN N) z t).trans ?_
    have h1 : (1 + ‖z‖) * ‖CN N t - C t‖ ≤ (1 + M) * ε := by
      gcongr
      exact hCe t ht1
    have h2 : ‖z‖ * ‖AN N t - A t‖ ≤ M * ε := by
      gcongr
      exact hAe t ht1
    have hsum : (1 + M) * ε + M * ε ≤ 4⁻¹ := by
      have : (1 + M) * ε + M * ε = (1 + 2 * M) * ε := by ring
      rw [this, hεdef, mul_div_assoc']
      rw [div_le_iff₀ hden]
      nlinarith [hε.le, hM0]
    linarith
  have hbase := hlow z hz t (ht.trans (min_le_left _ _))
  have := norm_sub_norm_le (pencilFun (AN N) (CN N) z t) (pencilFun A C z t)
  have hrev : ‖pencilFun A C z t‖ - ‖pencilFun (AN N) (CN N) z t‖ ≤ 4⁻¹ := by
    refine le_trans ?_ hdiff
    rw [← norm_neg (pencilFun (AN N) (CN N) z t - pencilFun A C z t)]
    simpa using norm_sub_norm_le (pencilFun A C z t) (pencilFun (AN N) (CN N) z t)
  linarith

/-! ## `lem:app-andreief`

`eq:app-andreief` and `eq:app-andreief-N` are the same identity.  The delta to
`lem:andreief`, whose `eq:andreief` is `det_staircase_eq_andreief`, is that the
symbol is no longer required to be a quotient of polynomials: freeing it makes
the Schoenberg--Edrei pencil and its polynomial approximants two instances of one
theorem. -/

/-- **`lem:app-andreief`, `eq:app-andreief` and `eq:app-andreief-N`.**  The
staircase minor of the Taylor coefficients of any symbol `F` holomorphic on the
closed disc `|t| ≤ ρ` is the `k`-fold contour integral
\[
  \frac{(-1)^{k(k-1)/2}}{k!(2\pi i)^k}
  \int_{|t_a| = \rho}\Delta(t)^2\prod_{a=1}^k t_a^{-n-k}F(t_a)\,dt_a .
\]
`eq:app-andreief` is `F = C/H_z`, `eq:app-andreief-N` is `F = C_N/H_{N,z}`, and
`eq:andreief` of `lem:andreief` is the polynomial case `det_staircase_eq_andreief`.
Indices are zero-based; the paper's one-based `\det[B_{n-i+j}]_{i,j=1}^k` is the
same matrix. -/
theorem det_staircase_eq_andreief_of_taylor {k : ℕ} (n : ℤ) {F : ℂ → ℂ} {r ρ : ℝ≥0}
    (hr : 0 < r) (hρ : 0 < ρ) {B : ℤ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 (ρ : ℝ)))
    (hneg : ∀ m : ℤ, m < 0 → B m = 0)
    (hB : ∀ w : ℂ, ‖w‖ < (r : ℝ) → HasSum (fun m : ℕ => B m * w ^ m) (F w)) :
    (Matrix.of fun i j : Fin k => B (n - (i.val : ℤ) + (j.val : ℤ))).det
      = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k (ρ : ℝ)
            (fun t => vandermondeProd t ^ 2
              * ∏ a, t a ^ (-n - (k : ℤ)) * F (t a)) := by
  have hG : ContinuousOn F (Metric.sphere 0 (ρ : ℝ)) :=
    hF.continuousOn.mono Metric.sphere_subset_closedBall
  have hswap : (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, F (t a) * t a ^ (-n - (k : ℤ)))
      = fun t : Fin k → ℂ => vandermondeProd t ^ 2
          * ∏ a, t a ^ (-n - (k : ℤ)) * F (t a) :=
    funext fun t => congrArg _ (Finset.prod_congr rfl fun a _ => mul_comm _ _)
  rw [det_staircase_eq_circleIntegralPow n (by exact_mod_cast hρ) hG
    (coeffInt_of_taylor hr hρ hneg hB hF), hswap]

/-- **`eq:app-andreief`.**  The same identity written at the pencil kernel
`C/H_z`, on a circle inside the zero-free disc supplied by
`exists_radius_norm_pencilFun_ge`.  Applying it to the approximants
`A_N, C_N, H_{N,z}` gives `eq:app-andreief-N`; there is no second theorem. -/
theorem det_staircase_eq_andreief_pencil {k : ℕ} (n : ℤ) {A C : ℂ → ℂ} {z : ℂ} {r ρ : ℝ≥0}
    (hr : 0 < r) (hρ : 0 < ρ) (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    (hH : ∀ t ∈ Metric.closedBall (0 : ℂ) (ρ : ℝ), pencilFun A C z t ≠ 0)
    {B : ℤ → ℂ} (hneg : ∀ m : ℤ, m < 0 → B m = 0)
    (hB : ∀ w : ℂ, ‖w‖ < (r : ℝ) → HasSum (fun m : ℕ => B m * w ^ m) (pencilQuotFun A C z w)) :
    (Matrix.of fun i j : Fin k => B (n - (i.val : ℤ) + (j.val : ℤ))).det
      = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k (ρ : ℝ)
            (fun t => vandermondeProd t ^ 2
              * ∏ a, t a ^ (-n - (k : ℤ)) * pencilQuotFun A C z (t a)) :=
  det_staircase_eq_andreief_of_taylor n hr hρ (differentiableOn_pencilQuotFun hA hC hH) hneg hB

/-! ## Uniform bounds for the `k`-fold contour integral

The ML bound on the polycircle and the geometric comparison `(s/R)^n` between a
variable left on the outer contour `|t| = R_j` and a residue taken at a selected
root of modulus `s`.  This is where the factor `q_j^n` of `eq:app-local-error`
comes from: a gap between two moduli, not a saddle point.

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourTail.lean
-/

section ContourTail

variable {k : ℕ} {ρ : ℝ}

/-! ### The total angular measure -/

/-! ### Relation to Mathlib's torus integral

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean
-/

/-! ### The ML bound -/

/-- **ML bound for the `k`-fold contour integral.**  The polycircle carries total
angular measure `(2π)^k` and each variable contributes a Jacobian of modulus `ρ`,
so an integrand bounded by `C` on the polycircle has integral of modulus at most
`(2πρ)^k C`. -/
theorem norm_circleIntegralPow_le (hρ : 0 ≤ ρ) {F : (Fin k → ℂ) → ℂ} {C : ℝ}
    (hF : ∀ t ∈ polyCircle k ρ, ‖F t‖ ≤ C) :
    ‖circleIntegralPow k ρ F‖ ≤ (2 * π * ρ) ^ k * C := by
  have hmap : ∀ θ : Fin k → ℝ,
      torusMap (0 : Fin k → ℂ) (fun _ => ρ) θ = fun a => circleMap 0 ρ (θ a) := by
    intro θ; funext a; simp [torusMap, circleMap]
  have h := norm_torusIntegral_le_of_norm_le_const (f := F) (c := 0) (R := fun _ => ρ)
    (C := C) fun θ => by
      rw [hmap θ]; exact hF _ (circleMap_mem_polyCircle k ρ θ)
  rw [circleIntegralPow_eq_torusIntegral]
  refine h.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_nonneg hρ]
  ring

/-! ### The geometric comparison -/

theorem norm_circleIntegralPow_outer_le {ℓ : ℕ} {R s M : ℝ} (hs : 0 < s) (hsR : s < R)
    (n k : ℕ) {F : (Fin ℓ → ℂ) → ℂ} (hF : ∀ t ∈ polyCircle ℓ R, ‖F t‖ ≤ M) :
    ‖circleIntegralPow ℓ R (fun t => F t * ∏ a, t a ^ (-(n : ℤ) - (k : ℤ)))‖
      ≤ (2 * π * R) ^ ℓ * M
        * ((s ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ * (s / R) ^ (ℓ * (n + k))) := by
  have hR : 0 < R := hs.trans hsR
  have hMnn : 0 ≤ M := by
    have hmem := circleMap_mem_polyCircle ℓ R (fun _ => 0)
    exact le_trans (norm_nonneg _) (hF _ hmem)
  have hpt : ∀ t ∈ polyCircle ℓ R,
      ‖F t * ∏ a, t a ^ (-(n : ℤ) - (k : ℤ))‖ ≤ M * (R ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ := by
    intro t ht
    rw [norm_mul, norm_prod_zpow_of_mem_polyCircle hR (-(n : ℤ) - (k : ℤ)) ht]
    exact mul_le_mul_of_nonneg_right (hF t ht)
      (pow_nonneg (zpow_nonneg hR.le _) ℓ)
  have hML := norm_circleIntegralPow_le hR.le hpt
  refine hML.trans_eq ?_
  rw [← mul_assoc]
  refine congrArg (fun x => (2 * π * R) ^ ℓ * M * x) ?_
  -- `s^{-(n+k)} · (s/R)^{n+k} = R^{-(n+k)}`, so the two right-hand sides agree.
  have hscale : (s ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ * (s / R) ^ (ℓ * (n + k))
      = (R ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ := by
    have hzs : s ^ (-(n : ℤ) - (k : ℤ)) = (s ^ (n + k))⁻¹ := by
      rw [show (-(n : ℤ) - (k : ℤ)) = -((n + k : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast]
    have hzR : R ^ (-(n : ℤ) - (k : ℤ)) = (R ^ (n + k))⁻¹ := by
      rw [show (-(n : ℤ) - (k : ℤ)) = -((n + k : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast]
    have hbase : s ^ (-(n : ℤ) - (k : ℤ)) * (s / R) ^ (n + k) = R ^ (-(n : ℤ) - (k : ℤ)) := by
      rw [hzs, hzR, div_pow]
      field_simp
    calc (s ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ * (s / R) ^ (ℓ * (n + k))
        = (s ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ * ((s / R) ^ (n + k)) ^ ℓ := by
          rw [mul_comm ℓ (n + k), pow_mul]
      _ = (s ^ (-(n : ℤ) - (k : ℤ)) * (s / R) ^ (n + k)) ^ ℓ := (mul_pow _ _ ℓ).symm
      _ = (R ^ (-(n : ℤ) - (k : ℤ))) ^ ℓ := by rw [hbase]
  exact hscale.symm

end ContourTail

/-! ## Deformation past a cluster of simple poles

The one-variable move behind `prop:app-local-extraction`: pushing a contour from
`|t| = r_0` out to `|t| = R_j` past the selected roots of `H_z` picks up their
residues.  No residue theorem is used -- the principal parts are subtracted, the
resulting removable singularities are filled, and Cauchy--Goursat is applied to
the annulus.

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ResidueDeform.lean
-/

section ResidueDeform

/-! ### Two facts about a single simple pole -/

/-! ### Linearity over a finite family -/

/-! ### The deformation -/

/-! ### Constructing the regular part

A caller in possession of `g` alone should not have to produce the decomposition
by hand.  Subtracting the principal parts leaves a function with removable
singularities at the poles, and Mathlib's removable-singularity theorem fills
them in. -/

open scoped Classical in
/-! ### The deformation, from punctured regularity alone -/

end ResidueDeform

/-! ## Convergence of the truncated representation

The last sentence of `lem:app-andreief`.  On the contour `|t| = r_0` the
truncated symbol `F_{N,z}` of `eq:app-HNz` converges to `F_z` uniformly
(`eq:app-Cm-convergence` of `lem:app-product-convergence`), and that alone forces
the `k`-fold integrals -- hence the determinants `𝒟^{(N)}_{n,k}` -- to converge. -/

theorem circleIntegralPow_sub {k : ℕ} {ρ : ℝ} {F G : (Fin k → ℂ) → ℂ}
    (hF : CircleIntegrablePow k ρ F) (hG : CircleIntegrablePow k ρ G) :
    circleIntegralPow k ρ (fun t => F t - G t)
      = circleIntegralPow k ρ F - circleIntegralPow k ρ G := by
  unfold CircleIntegrablePow at hF hG
  unfold circleIntegralPow
  rw [← MeasureTheory.integral_sub hF hG]
  congr 1
  funext θ
  ring

/-- The polycircle is compact: a finite product of spheres in a proper space. -/
theorem isCompact_polyCircle (k : ℕ) (ρ : ℝ) : IsCompact (polyCircle k ρ) := by
  unfold polyCircle
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

/-- `AndreiefRep` keeps its copy of this private, so it is restated here. -/
theorem continuous_vandermondeProd {k : ℕ} :
    Continuous (fun t : Fin k → ℂ => vandermondeProd t) := by
  refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
  exact (continuous_apply b).sub (continuous_apply a)

theorem mem_sphere_of_mem_polyCircle {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {t : Fin k → ℂ}
    (ht : t ∈ polyCircle k ρ) (a : Fin k) : t a ∈ Metric.sphere (0 : ℂ) ρ := by
  rw [mem_sphere_zero_iff_norm, mem_polyCircle.mp ht a, abs_of_pos hρ]

/-- The Andréief kernel of `eq:app-andreief` is continuous on the polycircle:
the negative powers are harmless because the origin is off the contour. -/
theorem continuousOn_andreiefKernel {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) {G : ℂ → ℂ}
    (hG : ContinuousOn G (Metric.sphere 0 ρ)) :
    ContinuousOn (fun t : Fin k → ℂ => vandermondeProd t ^ 2 * ∏ a, t a ^ m * G (t a))
      (polyCircle k ρ) := by
  refine (continuous_vandermondeProd.pow 2).continuousOn.mul ?_
  refine continuousOn_finsetProd _ fun a _ => ContinuousOn.mul ?_ ?_
  · exact (continuous_apply a).continuousOn.zpow₀ _ fun t ht =>
      Or.inl (ne_zero_of_mem_polyCircle hρ.ne' ht a)
  · exact hG.comp (continuous_apply a).continuousOn fun t ht =>
      mem_sphere_of_mem_polyCircle hρ ht a

/-- A telescoping bound: two products whose factors are bounded by `M ≥ 1` and
differ by at most `ε` differ by at most `card · M^card · ε`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (x y : ι → ℂ) {M ε : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    ∀ s : Finset ι, (∀ i ∈ s, ‖x i‖ ≤ M) → (∀ i ∈ s, ‖y i‖ ≤ M) →
      (∀ i ∈ s, ‖x i - y i‖ ≤ ε) →
      ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ s.card * M ^ s.card * ε := by
  classical
  have hM0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM
  intro s
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih hx hy hxy
  have hxs : ∀ i ∈ s, ‖x i‖ ≤ M := fun i hi => hx i (Finset.mem_insert_of_mem hi)
  have hys : ∀ i ∈ s, ‖y i‖ ≤ M := fun i hi => hy i (Finset.mem_insert_of_mem hi)
  have hxys : ∀ i ∈ s, ‖x i - y i‖ ≤ ε := fun i hi => hxy i (Finset.mem_insert_of_mem hi)
  have hprodx : ‖∏ i ∈ s, x i‖ ≤ M ^ s.card := by
    rw [norm_prod]
    calc ∏ i ∈ s, ‖x i‖ ≤ ∏ _i ∈ s, M :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hxs
      _ = M ^ s.card := by rw [Finset.prod_const]
  have key : ((∏ i ∈ insert a s, x i) - ∏ i ∈ insert a s, y i)
      = (x a - y a) * (∏ i ∈ s, x i) + y a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) := by
    rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring
  rw [key, Finset.card_insert_of_notMem ha]
  have h1 : ‖(x a - y a) * ∏ i ∈ s, x i‖ ≤ ε * M ^ s.card := by
    rw [norm_mul]
    exact mul_le_mul (hxy a (Finset.mem_insert_self a s)) hprodx (norm_nonneg _) hε
  have h2 : ‖y a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i)‖ ≤ M * ((s.card : ℝ) * M ^ s.card * ε) := by
    rw [norm_mul]
    exact mul_le_mul (hy a (Finset.mem_insert_self a s)) (ih hxs hys hxys) (norm_nonneg _) hM0
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [pow_succ]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg hε (pow_nonneg hM0 s.card)) (sub_nonneg.mpr hM),
    Nat.cast_nonneg (α := ℝ) s.card, pow_nonneg hM0 s.card]

/-- Uniform convergence of the symbol on the contour lifts to uniform
convergence of the `k`-variable Andréief kernel on the polycircle. -/
theorem tendstoUniformlyOn_andreiefKernel {k : ℕ} (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hG : ContinuousOn G (Metric.sphere 0 ρ))
    (huc : TendstoUniformlyOn F G atTop (Metric.sphere (0 : ℂ) ρ)) :
    TendstoUniformlyOn
      (fun N t => vandermondeProd t ^ 2 * ∏ a, t a ^ m * F N (t a))
      (fun t : Fin k → ℂ => vandermondeProd t ^ 2 * ∏ a, t a ^ m * G (t a))
      atTop (polyCircle k ρ) := by
  obtain ⟨V₀, hV₀⟩ := (isCompact_polyCircle k ρ).exists_bound_of_continuousOn
    (continuous_vandermondeProd.pow 2).continuousOn
  obtain ⟨Mg₀, hMg₀⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hG
  set V : ℝ := max V₀ 0 with hVdef
  set Mg : ℝ := max Mg₀ 0 with hMgdef
  have hV0 : (0 : ℝ) ≤ V := le_max_right _ _
  have hMg0 : (0 : ℝ) ≤ Mg := le_max_right _ _
  have hV : ∀ t ∈ polyCircle k ρ, ‖vandermondeProd t ^ 2‖ ≤ V :=
    fun t ht => (hV₀ t ht).trans (le_max_left _ _)
  have hMgb : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖G w‖ ≤ Mg :=
    fun w hw => (hMg₀ w hw).trans (le_max_left _ _)
  have hP : (0 : ℝ) < ρ ^ m := zpow_pos hρ m
  set M : ℝ := max 1 (ρ ^ m * (Mg + 1)) with hMdef
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hM0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  set K : ℝ := V * ((k : ℝ) * M ^ k * ρ ^ m) with hKdef
  have hK0 : (0 : ℝ) ≤ K :=
    mul_nonneg hV0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hM0 k)) hP.le)
  rw [Metric.tendstoUniformlyOn_iff] at huc ⊢
  intro ε hε
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  set δ : ℝ := min 1 (ε / (K + 1)) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hK1)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (K + 1) := min_le_right _ _
  filter_upwards [huc δ hδ0] with N hN
  intro t ht
  have hnt : ∀ a : Fin k, ‖t a ^ m‖ = ρ ^ m := fun a => by
    rw [norm_zpow, mem_polyCircle.mp ht a, abs_of_pos hρ]
  have hsp : ∀ a : Fin k, t a ∈ Metric.sphere (0 : ℂ) ρ :=
    fun a => mem_sphere_of_mem_polyCircle hρ ht a
  have hdiff : ∀ a : Fin k, ‖t a ^ m * F N (t a) - t a ^ m * G (t a)‖ ≤ ρ ^ m * δ := by
    intro a
    rw [← mul_sub, norm_mul, hnt a]
    have h := hN (t a) (hsp a)
    rw [dist_comm, dist_eq_norm] at h
    exact mul_le_mul_of_nonneg_left h.le hP.le
  have hy : ∀ a : Fin k, ‖t a ^ m * G (t a)‖ ≤ ρ ^ m * Mg := by
    intro a
    rw [norm_mul, hnt a]
    exact mul_le_mul_of_nonneg_left (hMgb _ (hsp a)) hP.le
  have hyM : ∀ a : Fin k, ‖t a ^ m * G (t a)‖ ≤ M := by
    intro a
    refine (hy a).trans (le_trans ?_ (le_max_right 1 (ρ ^ m * (Mg + 1))))
    nlinarith
  have hxM : ∀ a : Fin k, ‖t a ^ m * F N (t a)‖ ≤ M := by
    intro a
    have h1 : ‖t a ^ m * F N (t a)‖
        ≤ ‖t a ^ m * G (t a)‖ + ‖t a ^ m * F N (t a) - t a ^ m * G (t a)‖ := by
      have h2 := norm_add_le (t a ^ m * G (t a)) (t a ^ m * F N (t a) - t a ^ m * G (t a))
      simpa using h2
    refine h1.trans ?_
    have h3 : ρ ^ m * Mg + ρ ^ m * δ ≤ ρ ^ m * (Mg + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hδ1 hP.le]
    exact le_trans (add_le_add (hy a) (hdiff a))
      (h3.trans (le_max_right 1 (ρ ^ m * (Mg + 1))))
  have hprod : ‖(∏ a, t a ^ m * F N (t a)) - ∏ a, t a ^ m * G (t a)‖
      ≤ (k : ℝ) * M ^ k * (ρ ^ m * δ) := by
    have h := norm_prod_sub_prod_le (fun a : Fin k => t a ^ m * F N (t a))
      (fun a : Fin k => t a ^ m * G (t a)) hM1 (mul_nonneg hP.le hδ0.le)
      Finset.univ (fun a _ => hxM a) (fun a _ => hyM a) (fun a _ => hdiff a)
    simpa using h
  have hfin : ‖vandermondeProd t ^ 2 * (∏ a, t a ^ m * G (t a))
        - vandermondeProd t ^ 2 * ∏ a, t a ^ m * F N (t a)‖ ≤ K * δ := by
    rw [← mul_sub, norm_mul]
    have h2 : ‖(∏ a, t a ^ m * G (t a)) - ∏ a, t a ^ m * F N (t a)‖
        ≤ (k : ℝ) * M ^ k * (ρ ^ m * δ) := by rw [norm_sub_rev]; exact hprod
    calc ‖vandermondeProd t ^ 2‖ * ‖(∏ a, t a ^ m * G (t a)) - ∏ a, t a ^ m * F N (t a)‖
        ≤ V * ((k : ℝ) * M ^ k * (ρ ^ m * δ)) := mul_le_mul (hV t ht) h2 (norm_nonneg _) hV0
      _ = K * δ := by rw [hKdef]; ring
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hfin ?_
  calc K * δ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hδ2 hK0
    _ < ε := by
        rw [show K * (ε / (K + 1)) = ε * K / (K + 1) by ring, div_lt_iff₀ hK1]
        nlinarith

/-- Uniform convergence of the integrands on the polycircle passes to the
`k`-fold contour integral, by the ML bound applied to the difference. -/
theorem tendsto_circleIntegralPow_of_tendstoUniformlyOn {k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {F : ℕ → (Fin k → ℂ) → ℂ} {G : (Fin k → ℂ) → ℂ}
    (hFi : ∀ N, CircleIntegrablePow k ρ (F N)) (hGi : CircleIntegrablePow k ρ G)
    (h : TendstoUniformlyOn F G atTop (polyCircle k ρ)) :
    Tendsto (fun N => circleIntegralPow k ρ (F N)) atTop (𝓝 (circleIntegralPow k ρ G)) := by
  have hM0 : (0 : ℝ) ≤ (2 * π * ρ) ^ k :=
    pow_nonneg (mul_nonneg (by positivity) hρ) k
  set M : ℝ := (2 * π * ρ) ^ k with hMdef
  rw [Metric.tendsto_nhds, Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  filter_upwards [h (ε / (M + 1)) (div_pos hε hM1)] with N hN
  have hb : ‖circleIntegralPow k ρ (F N) - circleIntegralPow k ρ G‖ ≤ M * (ε / (M + 1)) := by
    rw [← circleIntegralPow_sub (hFi N) hGi]
    refine norm_circleIntegralPow_le hρ fun t ht => ?_
    have h1 := hN t ht
    rw [dist_comm, dist_eq_norm] at h1
    exact h1.le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hb ?_
  rw [show M * (ε / (M + 1)) = ε * M / (M + 1) by ring, div_lt_iff₀ hM1]
  nlinarith

/-- **`lem:app-andreief`, the integrals.**  For fixed `n` and `k`, the truncated
Andréief integral of `eq:app-andreief-N` converges to the untruncated one of
`eq:app-andreief`. -/
theorem tendsto_andreiefIntegral {k : ℕ} (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hFc : ∀ N, ContinuousOn (F N) (Metric.sphere 0 ρ))
    (hGc : ContinuousOn G (Metric.sphere 0 ρ))
    (huc : TendstoUniformlyOn F G atTop (Metric.sphere (0 : ℂ) ρ)) :
    Tendsto
      (fun N => circleIntegralPow k ρ
        (fun t => vandermondeProd t ^ 2 * ∏ a, t a ^ m * F N (t a)))
      atTop
      (𝓝 (circleIntegralPow k ρ
        (fun t => vandermondeProd t ^ 2 * ∏ a, t a ^ m * G (t a)))) :=
  tendsto_circleIntegralPow_of_tendstoUniformlyOn hρ.le
    (fun N => CircleIntegrablePow.of_continuousOn (continuousOn_andreiefKernel hρ m (hFc N)))
    (CircleIntegrablePow.of_continuousOn (continuousOn_andreiefKernel hρ m hGc))
    (tendstoUniformlyOn_andreiefKernel m hρ hGc huc)

/-- **`lem:app-andreief`, the determinants.**  "For fixed `n` these integrals,
and hence the determinants, converge": each determinant is a fixed constant
times its integral, so convergence transfers.  The two representation
hypotheses are what `det_staircase_eq_andreief_of_taylor` supplies. -/
theorem tendsto_det_staircase_of_tendstoUniformlyOn {k : ℕ} (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {DN : ℕ → ℂ} {D : ℂ}
    (hFc : ∀ N, ContinuousOn (F N) (Metric.sphere 0 ρ))
    (hGc : ContinuousOn G (Metric.sphere 0 ρ))
    (huc : TendstoUniformlyOn F G atTop (Metric.sphere (0 : ℂ) ρ))
    (hDN : ∀ N, DN N = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
      * circleIntegralPow k ρ
          (fun t => vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * F N (t a)))
    (hD : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
      * circleIntegralPow k ρ
          (fun t => vandermondeProd t ^ 2 * ∏ a, t a ^ (-n - (k : ℤ)) * G (t a))) :
    Tendsto DN atTop (𝓝 D) := by
  rw [hD]
  exact ((tendsto_andreiefIntegral (k := k) (-n - (k : ℤ)) hρ hFc hGc huc).const_mul _).congr
    fun N => (hDN N).symm

/-! ## The residue of the Andréief kernel at a simple zero of the pencil

`prop:app-local-extraction` picks up one residue per selected root.  For a simple
zero the residue is computed from the derivative alone, and
`eq:app-residue-cancellation` rewrites the resulting `C(ζ)/∂_t H_z(ζ)` as
`1/(z f'(ζ))` with `f = A/C`. -/

/-- At a simple zero the reciprocal difference quotient converges: this is the
slope characterization of the derivative, inverted.  In a field `(a/b)⁻¹ = b/a`
with no side condition, so nothing has to be assumed about `H t`. -/
theorem tendsto_sub_div_of_hasDerivAt {H : ℂ → ℂ} {ζ d : ℂ}
    (hH : H ζ = 0) (hd : HasDerivAt H d ζ) (hd0 : d ≠ 0) :
    Tendsto (fun t => (t - ζ) / H t) (𝓝[≠] ζ) (𝓝 d⁻¹) := by
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).inv₀ hd0).congr fun t => ?_
  rw [slope_def_field, hH, sub_zero, inv_div]

/-- **The residue of the Andréief kernel.**  At a simple zero `ζ ≠ 0` of `H_z`
the kernel `t^m C(t)/H_z(t)` has residue `ζ^m C(ζ)/∂_t H_z(ζ)`. -/
theorem tendsto_pencilKernel_residue {A C : ℂ → ℂ} (hC : Continuous C) {z ζ d : ℂ} (m : ℤ)
    (hζ0 : ζ ≠ 0) (hHζ : pencilFun A C z ζ = 0)
    (hd : HasDerivAt (pencilFun A C z) d ζ) (hd0 : d ≠ 0) :
    Tendsto (fun t => (t - ζ) * (t ^ m * pencilQuotFun A C z t)) (𝓝[≠] ζ)
      (𝓝 (ζ ^ m * C ζ / d)) := by
  have h1 : Tendsto (fun t : ℂ => t ^ m * C t) (𝓝[≠] ζ) (𝓝 (ζ ^ m * C ζ)) :=
    (((continuousAt_zpow₀ ζ m (Or.inl hζ0)).mul hC.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have h2 := h1.mul (tendsto_sub_div_of_hasDerivAt hHζ hd hd0)
  rw [div_eq_mul_inv]
  refine h2.congr fun t => ?_
  simp only [pencilQuotFun]
  ring

/-- **`eq:app-residue-cancellation`.**  At a zero of the pencil the factor `C(ζ)`
cancels against the pencil derivative: `∂_t H_z(ζ) = C(ζ) · z f'(ζ)` with
`f = A/C`, so `C(ζ)/∂_t H_z(ζ) = 1/(z f'(ζ))`. -/
theorem pencilDeriv_eq_symbol_deriv {A C : ℂ → ℂ} {z ζ a' c' : ℂ} (hC0 : C ζ ≠ 0)
    (hζ : pencilFun A C z ζ = 0) :
    (1 - z) * c' + z * a' = C ζ * (z * ((a' * C ζ - A ζ * c') / C ζ ^ 2)) := by
  have h : (1 - z) * C ζ + z * A ζ = 0 := hζ
  field_simp
  linear_combination c' * h

/-- The quotient form of `eq:app-residue-cancellation`. -/
theorem residue_cancellation {A C : ℂ → ℂ} {z ζ a' c' d : ℂ} (hC0 : C ζ ≠ 0)
    (hζ : pencilFun A C z ζ = 0) (hd : d = (1 - z) * c' + z * a')
    (hf0 : z * ((a' * C ζ - A ζ * c') / C ζ ^ 2) ≠ 0) :
    C ζ / d = 1 / (z * ((a' * C ζ - A ζ * c') / C ζ ^ 2)) := by
  rw [hd, pencilDeriv_eq_symbol_deriv hC0 hζ,
    div_eq_div_iff (mul_ne_zero hC0 hf0) hf0]
  ring

/-! ## `prop:app-local-extraction` at rank one

The rank-one case of `eq:app-local-extraction`, with the explicit constant of
`eq:app-local-error`.  The contour is pushed from `|t| = r_0` out to `|t| = R`;
the single selected root contributes its residue, and everything left on the
outer circle is the error `𝔢_{n,1}`, bounded by the ML estimate. -/

/-- **The ML bound on the outer circle**, which is the error term of `eq:app-local-error`.  The
`R^{-n-1}` from the monomial and the `2\pi R` from the contour leave `M_b/R^n`, and rewriting
that against the selected root's modulus gives the `q^n|ζ|^{-n}` shape with `q = |ζ|/R`. -/
theorem norm_outer_error_le {A C : ℂ → ℂ} {z ζ : ℂ} {R Mb : ℝ} (n : ℕ) (hR0 : 0 < R)
    (hs0 : 0 < ‖ζ‖) (hMb : ∀ t : ℂ, ‖t‖ = R → ‖pencilQuotFun A C z t‖ ≤ Mb) :
    ‖(2 * π * I : ℂ)⁻¹ * ∮ t in C(0, R), t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t‖
      ≤ Mb * (‖ζ‖ / R) ^ n / ‖ζ‖ ^ n := by
  have hml : ‖∮ t in C(0, R), t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t‖
      ≤ 2 * π * R * (R ^ (-(n : ℤ) - 1) * Mb) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun t ht => ?_
    rw [mem_sphere_zero_iff_norm] at ht
    rw [norm_mul, norm_zpow, ht]
    exact mul_le_mul_of_nonneg_left (hMb t ht) (zpow_nonneg hR0.le _)
  have hnormπ : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv]
    simp [abs_of_nonneg Real.pi_nonneg]
  have hRn : (R : ℝ) ^ n ≠ 0 := (pow_pos hR0 n).ne'
  have hζn : (‖ζ‖ : ℝ) ^ n ≠ 0 := (pow_pos hs0 n).ne'
  have heq : (2 * π)⁻¹ * (2 * π * R * (R ^ (-(n : ℤ) - 1) * Mb)) = Mb / R ^ n := by
    have hexp : (-(n : ℤ) - 1) = -((n : ℤ) + 1) := by ring
    have hzp : R ^ (-(n : ℤ) - 1) = (R ^ n * R)⁻¹ := by
      rw [hexp, zpow_neg, zpow_add₀ hR0.ne', zpow_natCast, zpow_one]
    rw [hzp]
    field_simp
  have hstep : ‖(2 * π * I : ℂ)⁻¹ * ∮ t in C(0, R), t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t‖
      ≤ Mb / R ^ n := by
    rw [norm_mul, hnormπ]
    exact le_trans (mul_le_mul_of_nonneg_left hml (by positivity)) (le_of_eq heq)
  refine hstep.trans (le_of_eq ?_)
  rw [div_pow]
  field_simp

/-- **`prop:app-local-extraction`, `k = 1`.**  `𝒟_{n,1} = 𝒜_1 ℜ_1^{-n} + 𝔢_{n,1}`
with `𝒜_1 ℜ_1^{-n} = -ζ^{-n-1} C(ζ)/∂_t H_z(ζ)` -- the `k = 1` instance of
`eq:app-A-H`, where `Δ(ζ) = 1`, `(-1)^{k(k+1)/2} = -1` and `ℜ_1 = ζ` -- and
`‖𝔢_{n,1}‖ ≤ C_1 q^n |ℜ_1|^{-n}` for `q = |ζ|/R` and `C_1` any bound for
`|C/H_z|` on the outer circle, which is `eq:app-local-error`. -/
theorem local_extraction_rank_one {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) {z ζ d : ℂ} {r₀ R Mb : ℝ} {Dn : ℂ} (n : ℕ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hζlo : r₀ < ‖ζ‖) (hζhi : ‖ζ‖ < R)
    (hHζ : pencilFun A C z ζ = 0)
    (hd : HasDerivAt (pencilFun A C z) d ζ) (hd0 : d ≠ 0)
    (hother : ∀ t : ℂ, r₀ ≤ ‖t‖ → ‖t‖ ≤ R → t ≠ ζ → pencilFun A C z t ≠ 0)
    (hMb : ∀ t : ℂ, ‖t‖ = R → ‖pencilQuotFun A C z t‖ ≤ Mb)
    (hDn : Dn = (2 * π * I)⁻¹ * ∮ t in C(0, r₀), t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t) :
    ∃ e : ℂ, Dn = -(ζ ^ (-(n : ℤ) - 1) * C ζ / d) + e ∧
      ‖e‖ ≤ Mb * (‖ζ‖ / R) ^ n / ‖ζ‖ ^ n := by
  set g : ℂ → ℂ := fun t => t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t with hgdef
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hr₀R
  have hs0 : 0 < ‖ζ‖ := lt_trans hr₀ hζlo
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hs0
  -- `g` is holomorphic off the origin and off the zeros of the pencil
  have hgdiff : ∀ t : ℂ, t ≠ 0 → pencilFun A C z t ≠ 0 → DifferentiableAt ℂ g t := by
    intro t ht hH
    refine (differentiableAt_zpow.mpr (Or.inl ht)).mul ?_
    exact (hC t).div (differentiable_pencilFun hA hC z t) hH
  have hkey : ∀ t : ℂ, r₀ ≤ ‖t‖ → ‖t‖ ≤ R → t ≠ ζ → DifferentiableAt ℂ g t := by
    intro t h1 h2 h3
    refine hgdiff t ?_ (hother t h1 h2 h3)
    intro h; rw [h, norm_zero] at h1; linarith
  have himg : (fun _ : Unit => ζ) '' ((({()} : Finset Unit) : Set Unit)) = {ζ} := by simp
  have hcont : ContinuousOn g
      ((closedBall 0 R \ ball 0 r₀) \ (fun _ : Unit => ζ) ''
        ((({()} : Finset Unit) : Set Unit))) := by
    rw [himg]
    rintro t ⟨⟨h1, h2⟩, h3⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact (hkey t h2 h1 h3).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℂ g
      ((ball 0 R \ closedBall 0 r₀) \ (fun _ : Unit => ζ) ''
        ((({()} : Finset Unit) : Set Unit))) := by
    rw [himg]
    rintro t ⟨⟨h1, h2⟩, h3⟩
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    exact (hkey t h2.le h1.le h3).differentiableWithinAt
  have hres : ∀ i ∈ ({()} : Finset Unit),
      Tendsto (fun t => (t - (fun _ : Unit => ζ) i) * g t) (𝓝[≠] ((fun _ : Unit => ζ) i))
        (𝓝 ((fun _ : Unit => ζ ^ (-(n : ℤ) - 1) * C ζ / d) i)) := by
    intro i _
    exact tendsto_pencilKernel_residue hC.continuous (-(n : ℤ) - 1) hζ0 hHζ hd hd0
  have hdeform := circleIntegral_deform_of_simplePoles hr₀ hr₀R ({()} : Finset Unit)
    (fun _ : Unit => ζ) (fun _ : Unit => ζ ^ (-(n : ℤ) - 1) * C ζ / d)
    (fun a _ b _ _ => Subsingleton.elim a b) (fun _ _ => ⟨hζlo, hζhi⟩) hcont hdiffOn hres
  rw [Finset.sum_singleton] at hdeform
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨(2 * π * I : ℂ)⁻¹ * ∮ t in C(0, R), g t, ?_, ?_⟩
  · rw [hDn, hdeform]
    field_simp
    ring
  · exact norm_outer_error_le n hR0 hs0 hMb

/-- **The rank-one extraction at a merged pair of selected roots.**
`prop:app-local-extraction` assumes the selected roots simple, "to permit explicit residue
notation".  At a Morse collision two of them merge and the Andréief kernel acquires a **double**
pole.  The deformation survives it: the second-order part of the principal part integrates to zero
around every circle, so only the residue reaches the contour.

`H` is the cofactor of the double zero, `H_z(t) = (t-ζ)²H(t)` with `H` holomorphic and
nonvanishing near `ζ`, and the extracted term is `-F'(ζ)` for `F(t) = t^{-n-1}C(t)/H(t)`.  That is
the order-two counterpart of the simple case's `-ζ^{-n-1}C(ζ)/∂_tH_z(ζ)`: with a simple zero the
cofactor is `(t-ζ)H(t)` and `F(ζ)` itself is the residue, whereas here `F(ζ)` is the second-order
coefficient and the residue has moved to `F'(ζ)`.

The error bound is untouched — `norm_outer_error_le` is a statement about the outer circle, where
nothing has happened. -/
theorem local_extraction_rank_one_double {A C : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hC : Differentiable ℂ C) {z ζ : ℂ} {r₀ R Mb : ℝ} {Dn : ℂ} {H : ℂ → ℂ} {s : Set ℂ} (n : ℕ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hζlo : r₀ < ‖ζ‖) (hζhi : ‖ζ‖ < R)
    (hso : IsOpen s) (hζs : ζ ∈ s) (hs0 : (0 : ℂ) ∉ s)
    (hHdiff : DifferentiableOn ℂ H s) (hH0 : ∀ t ∈ s, H t ≠ 0)
    (hfac : ∀ t ∈ s, pencilFun A C z t = (t - ζ) ^ 2 * H t)
    (hother : ∀ t : ℂ, r₀ ≤ ‖t‖ → ‖t‖ ≤ R → t ≠ ζ → pencilFun A C z t ≠ 0)
    (hMb : ∀ t : ℂ, ‖t‖ = R → ‖pencilQuotFun A C z t‖ ≤ Mb)
    (hDn : Dn = (2 * π * I)⁻¹ * ∮ t in C(0, r₀), t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t) :
    ∃ e : ℂ, Dn = -deriv (fun t => t ^ (-(n : ℤ) - 1) * C t / H t) ζ + e ∧
      ‖e‖ ≤ Mb * (‖ζ‖ / R) ^ n / ‖ζ‖ ^ n := by
  set g : ℂ → ℂ := fun t => t ^ (-(n : ℤ) - 1) * pencilQuotFun A C z t with hgdef
  set F : ℂ → ℂ := fun t => t ^ (-(n : ℤ) - 1) * C t / H t with hFdef
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hr₀R
  have hζpos : 0 < ‖ζ‖ := lt_trans hr₀ hζlo
  have hFdiff : DifferentiableOn ℂ F s := by
    intro t ht
    have ht0 : t ≠ 0 := fun hc => hs0 (hc ▸ ht)
    exact (((differentiableAt_zpow.mpr (Or.inl ht0)).mul (hC t)).div
      (hHdiff.differentiableAt (hso.mem_nhds ht)) (hH0 t ht)).differentiableWithinAt
  have hgs : ∀ t ∈ s, t ≠ ζ → g t = F t / (t - ζ) ^ 2 := by
    intro t ht hne
    have htζ : t - ζ ≠ 0 := sub_ne_zero.mpr hne
    have hHt : H t ≠ 0 := hH0 t ht
    have hpq : pencilQuotFun A C z t = C t / ((t - ζ) ^ 2 * H t) := by
      change C t / pencilFun A C z t = C t / ((t - ζ) ^ 2 * H t)
      rw [hfac t ht]
    simp only [hgdef, hFdef, hpq]
    field_simp
  -- off `ζ` the integrand is holomorphic wherever the pencil is nonzero, as in the simple case
  have hkey : ∀ t : ℂ, r₀ ≤ ‖t‖ → ‖t‖ ≤ R → t ≠ ζ → DifferentiableAt ℂ g t := by
    intro t h1 h2 h3
    have ht0 : t ≠ 0 := by
      intro hc; rw [hc, norm_zero] at h1; linarith
    refine (differentiableAt_zpow.mpr (Or.inl ht0)).mul ?_
    exact (hC t).div (differentiable_pencilFun hA hC z t) (hother t h1 h2 h3)
  have hcont : ContinuousOn g ((closedBall 0 R \ ball 0 r₀) \ {ζ}) := by
    rintro t ⟨⟨h1, h2⟩, h3⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact (hkey t h2 h1 (by simpa using h3)).continuousAt.continuousWithinAt
  have hdiffg : ∀ t ∈ ball (0 : ℂ) R \ closedBall (0 : ℂ) r₀, t ≠ ζ → DifferentiableAt ℂ g t := by
    rintro t ⟨h1, h2⟩ h3
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    exact hkey t h2.le h1.le h3
  have hdeform := circleIntegral_deform_double_pole_of_quotient hr₀ hr₀R hso hζs hζlo hζhi
    hFdiff hgs hcont hdiffg
  refine ⟨(2 * π * I : ℂ)⁻¹ * ∮ t in C(0, R), g t, ?_, ?_⟩
  · rw [hDn, hdeform]
    field_simp
    ring
  · exact norm_outer_error_le n hR0 hζpos hMb

/-- **`eq:app-relative-error` at rank one.**  Where the amplitude does not
vanish the error of `eq:app-local-extraction` is relative: the extracted term
carries a factor `1 + O(q^n)`, with the same `q` and a constant divided by the
amplitude. -/
theorem relative_error_rank_one {a ζ Dn e : ℂ} {Mb q : ℝ} (n : ℕ) (ha : a ≠ 0) (hζ0 : ζ ≠ 0)
    (hD : Dn = a * ζ ^ (-(n : ℤ)) + e) (he : ‖e‖ ≤ Mb * q ^ n / ‖ζ‖ ^ n) :
    ∃ w : ℂ, Dn = a * ζ ^ (-(n : ℤ)) * (1 + w) ∧ ‖w‖ ≤ Mb / ‖a‖ * q ^ n := by
  have hs0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hζpow : (0 : ℝ) < ‖ζ‖ ^ n := pow_pos hs0 n
  have hne : a * ζ ^ (-(n : ℤ)) ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hζ0)
  have hζn : ‖ζ ^ (-(n : ℤ))‖ = (‖ζ‖ ^ n)⁻¹ := by rw [norm_zpow, zpow_neg, zpow_natCast]
  refine ⟨e / (a * ζ ^ (-(n : ℤ))), ?_, ?_⟩
  · rw [hD]
    field_simp
  · rw [norm_div, norm_mul, hζn, div_le_iff₀ (by positivity)]
    have hrw : Mb / ‖a‖ * q ^ n * (‖a‖ * (‖ζ‖ ^ n)⁻¹) = Mb * q ^ n / ‖ζ‖ ^ n := by
      field_simp
    rw [hrw]
    exact he

/-! ## The diagonal of the residue sum

One line of the proof of `prop:app-local-extraction`: in the all-residue term of
the `k`-fold deformation each selected root is used at most once, because
`Δ(t)^2` vanishes as soon as two variables coincide. -/

theorem vandermondeProd_eq_zero_of_eq {k : ℕ} {t : Fin k → ℂ} {a b : Fin k}
    (hab : a < b) (h : t a = t b) : vandermondeProd t = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ a)
    (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hab) (by rw [h, sub_self]))

/-- **A repeated selected root contributes nothing.**  An assignment of the `k`
contour variables to selected roots that uses one root twice kills `Δ(ζ ∘ s)`,
hence the whole term of `eq:app-packet-extraction`. -/
theorem vandermondeProd_comp_eq_zero_of_not_injective {k N : ℕ} (ζ : Fin N → ℂ)
    {s : Fin k → Fin N} (hs : ¬ Function.Injective (ζ ∘ s)) :
    vandermondeProd (ζ ∘ s) = 0 := by
  rw [Function.not_injective_iff] at hs
  obtain ⟨a, b, hab, hne⟩ := hs
  rcases lt_or_gt_of_ne hne with h | h
  · exact vandermondeProd_eq_zero_of_eq h hab
  · exact vandermondeProd_eq_zero_of_eq h hab.symm

end EdreiClass
