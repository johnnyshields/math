/-
# The Andréief representation and the root-subset expansion

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic
exterior asymptotics» (`sec:exterior-asymptotics`, `subsec:asymptotic-cluster`,
`lem:andreief`, `prop:root-subset`).

Contents.

* Two unconditional alternant evaluations: `det[t_a^{i-1}] = ∏_{a<b}(t_b - t_a)`
  and its column-reversed form, whose sign is `(-1)^{k(k-1)/2}`.
* The Cauchy coefficient formula `B_m = (2πi)^{-1} ∮ F_p(t) t^{-m-1} dt`, for a
  function holomorphic on a closed disc, including the vanishing at negative `m`.
* The Andréief representation `eq:andreief` of `lem:andreief`, assembled from the
  coefficient formula and the `k`-fold contour integral over the polycircle.
* The pencil `H_p = (1-p)C + pA` of `eq:Hp` and `F_p = C/H_p`: the removable pole
  at a zero of `C`, and the nonvanishing of `H_p` there when `p ≠ 0`, `A ≠ 0`.
* The residue rewriting of `prop:root-subset`: `H_p'(ζ) = p f'(ζ) C(ζ)` at a zero
  of `H_p`, and the discriminant identity `Δ(ζ_S)^2 = (-1)^{k(k-1)/2} ∏ W_S'(ζ_ν)`.
* `eq:root-subset` itself, and the residue-free amplitude `eq:Asubset-closed`.
* The degree-at-infinity count under which the outer circles drop out, together
  with the ML bound that makes them do so.

`eq:root-subset` carries the `k`-variable residue evaluation as an explicit
hypothesis in its type; everything else is unconditional.

Sorry-free.
-/
import EdreiClass.Base
import EdreiClass.StaircaseLink
import Mathlib
import Shields.Analysis.Polynomial.BoundedExterior
import Shields.MeasureTheory.Integral.CircleAndreief

open scoped Real BigOperators NNReal ENNReal
open MeasureTheory Complex Set

namespace EdreiClass

export Shields (CircleIntegrablePow CircleIntegrablePow.comp_perm CircleIntegrablePow.const_mul
  CircleIntegrablePow.of_continuousOn angleMeasure circleIntegralPow circleIntegralPow_comp_perm
  circleIntegralPow_congr circleIntegralPow_const_mul circleIntegralPow_finset_sum
  circleIntegralPow_prod circleMap_mem_polyCircle det_staircase_eq_circleIntegralPow
  mapsTo_polyCircle
  mem_polyCircle ne_zero_of_mem_polyCircle polyCircle sum_sign_prod_pow sum_sign_prod_zpow_neg
  vandermondeProd vandermondeProd_eq_det)

/-! ## The polycircle and the `k`-fold contour integral

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean
-/

/-! ## The two alternants of `lem:andreief`

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean:
-- `vandermondeProd` and the four theorems through `sum_sign_prod_zpow_neg`.
-/

theorem vandermondeProd_comp_perm {k : ℕ} (t : Fin k → ℂ) (σ : Equiv.Perm (Fin k)) :
    vandermondeProd (t ∘ σ) = (Equiv.Perm.sign σ : ℤ) * vandermondeProd t := by
  rw [vandermondeProd_eq_det, vandermondeProd_eq_det,
    show Matrix.vandermonde (t ∘ σ) = (Matrix.vandermonde t).submatrix σ id from
      Matrix.ext fun _ _ => rfl,
    Matrix.det_permute]

theorem det_alternant_asc {k : ℕ} (t : Fin k → ℂ) :
    (Matrix.of fun i a : Fin k => t a ^ (i.val : ℕ)).det = vandermondeProd t := by
  rw [vandermondeProd_eq_det, ← Matrix.det_transpose (Matrix.vandermonde t)]
  congr 1

/-- **The descending alternant of `lem:andreief`.**
`det[t_a^{k-j}]_{j,a=1}^k = (-1)^{k(k-1)/2} Δ(t)`, written zero-based: row `j`
carries the exponent `k-1-j`.  The sign is that of the reversal permutation,
which is what converts descending powers into ascending ones. -/
theorem det_alternant_desc {k : ℕ} (t : Fin k → ℂ) :
    (Matrix.of fun j a : Fin k => t a ^ (k - 1 - j.val : ℕ)).det
      = (-1) ^ (k * (k - 1) / 2) * vandermondeProd t := by
  have hrev : ∀ j : Fin k, ((Fin.revPerm : Equiv.Perm (Fin k)) j).val = k - 1 - j.val := by
    intro j
    have := j.isLt
    change (Fin.rev j).val = k - 1 - j.val
    rw [Fin.val_rev]; omega
  have hM : (Matrix.of fun j a : Fin k => t a ^ (k - 1 - j.val : ℕ))
      = (Matrix.of fun i a : Fin k => t a ^ (i.val : ℕ)).submatrix
          (Fin.revPerm : Equiv.Perm (Fin k)) id := by
    refine Matrix.ext fun j a => ?_
    have h := hrev j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    rw [h]
  rw [hM, Matrix.det_permute, det_alternant_asc, sign_finRevPerm k]
  push_cast
  ring

/-! ## Cauchy coefficients

The step the proof of `lem:andreief` opens with: «write each entry `B_{n-i+j}`
as a Cauchy coefficient integral».  Nothing below is copied; the sibling
development takes the coefficient integral as its interface. -/

/-- A pointwise power-series expansion on a ball presents its coefficient
sequence as a formal power series there. -/
theorem hasFPowerSeriesOnBall_ofScalars {F : ℂ → ℂ} {B : ℕ → ℂ} {r : ℝ≥0} (hr : 0 < r)
    (hB : ∀ w : ℂ, ‖w‖ < (r : ℝ) → HasSum (fun m => B m * w ^ m) (F w)) :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ B) 0 r where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    have hsr : (s : ℝ) < (r : ℝ) := by exact_mod_cast hs
    have hnorm : ‖((s : ℝ) : ℂ)‖ < (r : ℝ) := by
      simpa [Complex.norm_real, NNReal.norm_eq] using hsr
    have hsum := (hB _ hnorm).summable
    have htend : Filter.Tendsto (fun m => ‖B m * ((s : ℝ) : ℂ) ^ m‖) Filter.atTop (nhds 0) := by
      simpa using hsum.tendsto_atTop_zero.norm
    obtain ⟨M, hM⟩ := htend.bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ M fun m => ?_
    have hrw : ‖FormalMultilinearSeries.ofScalars ℂ B m‖ * (s : ℝ) ^ m
        = ‖B m * ((s : ℝ) : ℂ) ^ m‖ := by
      simp [norm_pow, Complex.norm_real]
    rw [hrw]
    exact hM (Set.mem_range_self m)
  r_pos := by exact_mod_cast hr
  hasSum := by
    intro y hy
    rw [Metric.eball_coe, mem_ball_zero_iff] at hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hB y hy

/-- **The Cauchy coefficient formula.**  If `F` is holomorphic on the closed disc
of radius `ρ` and `B` is its Taylor coefficient sequence, then `B m` is the `m`th
coefficient integral of `F` over `|t| = ρ`. -/
theorem hasSum_coeff_eq_circleIntegral {F : ℂ → ℂ} {B : ℕ → ℂ} {r ρ : ℝ≥0}
    (hr : 0 < r) (hρ : 0 < ρ)
    (hB : ∀ w : ℂ, ‖w‖ < (r : ℝ) → HasSum (fun m => B m * w ^ m) (F w))
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 (ρ : ℝ))) (m : ℕ) :
    B m = (2 * π * I)⁻¹ * ∮ z in C(0, (ρ : ℝ)), F z * z ^ (-(m : ℤ) - 1) := by
  have heq : FormalMultilinearSeries.ofScalars ℂ B = cauchyPowerSeries F 0 (ρ : ℝ) :=
    (hasFPowerSeriesOnBall_ofScalars hr hB).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hF.hasFPowerSeriesOnBall hρ).hasFPowerSeriesAt
  have hcoeff : B m = (cauchyPowerSeries F 0 (ρ : ℝ)).coeff m := by
    rw [← heq, FormalMultilinearSeries.coeff_ofScalars]
  have hcongr : Set.EqOn (fun z : ℂ => (z - 0)⁻¹ ^ m • (z - 0)⁻¹ • F z)
      (fun z : ℂ => F z * z ^ (-(m : ℤ) - 1)) (Metric.sphere 0 (ρ : ℝ)) := by
    intro z _
    have hexp : (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [sub_zero, smul_eq_mul, hexp, zpow_neg, zpow_natCast]
    rw [pow_succ, mul_inv, ← inv_pow]
    ring
  rw [hcoeff, FormalMultilinearSeries.coeff, cauchyPowerSeries,
    ContinuousMultilinearMap.mkPiRing_apply]
  simp only [Pi.one_apply, Finset.prod_const_one, one_smul]
  rw [circleIntegral.integral_congr (by positivity) hcongr, smul_eq_mul]

/-- For a negative index the coefficient integral vanishes: the integrand is
holomorphic on the whole closed disc, so Cauchy's theorem applies. -/
theorem circleIntegral_mul_zpow_eq_zero {F : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 ρ)) {m : ℤ} (hm : m < 0) :
    (∮ z in C(0, ρ), F z * z ^ (-m - 1)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, -m - 1 = (j : ℤ) := ⟨(-m - 1).toNat, by omega⟩
  rw [hj]
  simp only [zpow_natCast]
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hρ Set.countable_empty
    (hF.continuousOn.mul (continuous_pow j).continuousOn) fun z hz => ?_
  have hball : Metric.closedBall (0 : ℂ) ρ ∈ nhds z :=
    mem_nhds_iff.mpr ⟨Metric.ball 0 ρ, Metric.ball_subset_closedBall, Metric.isOpen_ball, hz.1⟩
  exact (hF.differentiableAt hball).mul ((differentiable_pow j) z)

/-- **The coefficient interface of `lem:andreief`.**  The Taylor coefficients of
`F`, extended by zero to negative indices, are given at every integer index by
the Cauchy coefficient integral over `|t| = ρ`. -/
theorem coeffInt_of_taylor {F : ℂ → ℂ} {B : ℤ → ℂ} {r ρ : ℝ≥0} (hr : 0 < r) (hρ : 0 < ρ)
    (hneg : ∀ m : ℤ, m < 0 → B m = 0)
    (hB : ∀ w : ℂ, ‖w‖ < (r : ℝ) → HasSum (fun m : ℕ => B m * w ^ m) (F w))
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 (ρ : ℝ))) (m : ℤ) :
    B m = (2 * π * I)⁻¹ * ∮ z in C(0, (ρ : ℝ)), F z * z ^ (-m - 1) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [hneg m hm, circleIntegral_mul_zpow_eq_zero (by positivity) hF hm, mul_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hasSum_coeff_eq_circleIntegral hr hρ hB hF j

/-! ## The pencil denominator and the removable poles -/

/-- The pencil denominator `H_p = (1-p)C + pA` of `eq:Hp`. -/
noncomputable def hpPoly (p : ℂ) (A C : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (1 - p) * C + Polynomial.C p * A

@[simp] theorem hpPoly_eval (p : ℂ) (A C : Polynomial ℂ) (z : ℂ) :
    (hpPoly p A C).eval z = (1 - p) * C.eval z + p * A.eval z := by
  simp [hpPoly]

/-- The quotient symbol `F_p = C/H_p` of `eq:intro-pencil`. -/
noncomputable def pencilSymbol (p : ℂ) (A C : Polynomial ℂ) (z : ℂ) : ℂ :=
  C.eval z / (hpPoly p A C).eval z

/-- `F_p = 1/(1-p+pf)` with `f = A/C` (`eq:fAC`) is `C/H_p` (`eq:Hp`) away from the
zeros of `C`. -/
theorem inv_one_sub_add_eq_pencilSymbol {p : ℂ} {A C : Polynomial ℂ} {z : ℂ}
    (hC : C.eval z ≠ 0) :
    (1 - p + p * (A.eval z / C.eval z))⁻¹ = pencilSymbol p A C z := by
  have h : (1 - p + p * (A.eval z / C.eval z)) = (hpPoly p A C).eval z / C.eval z := by
    rw [hpPoly_eval]
    field_simp
  rw [h, inv_div, pencilSymbol]

/-- **The removable pole of `subsec:asymptotic-cluster`.**  At a zero `-y_j` of `C`
the numerator of `eq:andreief` vanishes while `H_p(-y_j) = pA(-y_j)`. -/
theorem hpPoly_eval_of_isRoot_C {p : ℂ} {A C : Polynomial ℂ} {y : ℂ}
    (hy : C.eval y = 0) : (hpPoly p A C).eval y = p * A.eval y := by
  simp [hy]

/-- The same pole is not a pole of `C/H_p`: `H_p(-y_j) = pA(-y_j) ≠ 0` as soon as
`p ≠ 0` and `A(-y_j) ≠ 0`, which holds because `A` and `C` share no zero. -/
theorem hpPoly_eval_ne_zero_of_isRoot_C {p : ℂ} {A C : Polynomial ℂ} {y : ℂ}
    (hy : C.eval y = 0) (hp : p ≠ 0) (hA : A.eval y ≠ 0) :
    (hpPoly p A C).eval y ≠ 0 := by
  rw [hpPoly_eval_of_isRoot_C hy]
  exact mul_ne_zero hp hA

/-- The quotient symbol vanishes at a zero of `C` rather than blowing up: the pole
of `f = A/C` there is removable in the reciprocal kernel. -/
theorem pencilSymbol_eq_zero_of_isRoot_C {p : ℂ} {A C : Polynomial ℂ} {y : ℂ}
    (hy : C.eval y = 0) : pencilSymbol p A C y = 0 := by
  simp [pencilSymbol, hy]

/-- A zero of `H_p` is not a zero of `C`, given `p ≠ 0` and that `A` and `C` have no
common zero. -/
theorem eval_C_ne_zero_of_isRoot_pencil {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ}
    (hζ : (hpPoly p A C).eval ζ = 0) (hp : p ≠ 0)
    (hcop : ¬(A.eval ζ = 0 ∧ C.eval ζ = 0)) : C.eval ζ ≠ 0 := by
  intro hC
  refine hcop ⟨?_, hC⟩
  have := hpPoly_eval_of_isRoot_C (p := p) (A := A) hC
  rw [hζ] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hp

/-- `C/H_p` is holomorphic wherever `H_p` does not vanish. -/
theorem differentiableOn_pencilSymbol {p : ℂ} {A C : Polynomial ℂ} {s : Set ℂ}
    (hH : ∀ z ∈ s, (hpPoly p A C).eval z ≠ 0) :
    DifferentiableOn ℂ (pencilSymbol p A C) s :=
  (Polynomial.differentiable C).differentiableOn.div
    (Polynomial.differentiable (hpPoly p A C)).differentiableOn hH

/-! ## The symbol on the exterior of a disc

A bound on `F_p = C/H_p` valid on a whole *exterior* `R₁ ≤ ‖z‖`, rather than on one circle, is
what an estimate whose outer radius runs to infinity consumes.  Non-vanishing of the pencil is not
enough for it: the behavior at `∞` is needed too, and that is the degree comparison
`deg C ≤ deg H_p`.

`H_p = (1-p)C + pA` is an affine combination of two fixed polynomials, so the comparison is
decided by **one coefficient** — the one in degree `deg C`, namely `(1-p)·lc C + p·A_{deg C}`.
The two specializations cover each way the degrees of `A` and `C` can compare; the family
`f = ∏(1+α_i t)/∏(1-β_j t)` constrains neither, since those degrees count the `α`'s and the `β`'s
separately.
-/

/-- The degree comparison `deg C ≤ deg H_p`, reduced to non-vanishing of a single coefficient.
No relation between `deg A` and `deg C` is assumed. -/
theorem degree_le_degree_hpPoly {p : ℂ} {A C : Polynomial ℂ} (hC : C ≠ 0)
    (hlead : (1 - p) * C.leadingCoeff + p * A.coeff C.natDegree ≠ 0) :
    C.degree ≤ (hpPoly p A C).degree := by
  have hcoeff : (hpPoly p A C).coeff C.natDegree ≠ 0 := by
    rw [hpPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    exact hlead
  rw [Polynomial.degree_eq_natDegree hC]
  exact Polynomial.le_degree_of_ne_zero hcoeff

/-- When `A` has strictly smaller degree than `C`, the coefficient test is just `p ≠ 1`: the
leading coefficient of `H_p` is `(1-p)·lc C`. -/
theorem degree_le_degree_hpPoly_of_degree_lt {p : ℂ} {A C : Polynomial ℂ} (hC : C ≠ 0)
    (hAC : A.degree < C.degree) (hp : p ≠ 1) :
    C.degree ≤ (hpPoly p A C).degree := by
  refine degree_le_degree_hpPoly hC ?_
  have hA : A.coeff C.natDegree = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rwa [← Polynomial.degree_eq_natDegree hC])
  rw [hA, mul_zero, add_zero]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hp)) (Polynomial.leadingCoeff_ne_zero.mpr hC)

/-- When `A` has strictly larger degree than `C`, the coefficient in degree `deg C` may cancel and
the comparison holds anyway, because `H_p` then has `A`'s degree.  The test is `p ≠ 0`. -/
theorem degree_le_degree_hpPoly_of_degree_gt {p : ℂ} {A C : Polynomial ℂ}
    (hCA : C.degree < A.degree) (hp : p ≠ 0) :
    C.degree ≤ (hpPoly p A C).degree := by
  have hright : (Polynomial.C p * A).degree = A.degree := Polynomial.degree_C_mul hp
  have hleft : (Polynomial.C (1 - p) * C).degree < (Polynomial.C p * A).degree := by
    rw [hright]
    rcases eq_or_ne (1 - p) 0 with h | h
    · rw [h, map_zero, zero_mul, Polynomial.degree_zero]
      exact lt_of_le_of_lt bot_le hCA
    · rw [Polynomial.degree_C_mul h]
      exact hCA
  rw [hpPoly, Polynomial.degree_add_eq_right_of_degree_lt hleft, hright]
  exact hCA.le

/-- **The exterior symbol bound.**  `F_p = C/H_p` is bounded on the whole exterior `R₁ ≤ ‖z‖` as
soon as the pencil has no zero there and `deg C ≤ deg H_p`.

The general statement behind it is `Shields.exists_bound_eval_div_of_degree_le` — a rational
function is bounded outside a disc containing its poles, provided the numerator's degree does not
exceed the denominator's — where the degree hypothesis is proved **sharp**
(`Shields.not_bddAbove_norm_eval_div_of_degree_lt`).  So the hypothesis carried here is not an
artifact of the route: without it the conclusion is false. -/
theorem exists_bound_pencilSymbol_on_exterior {p : ℂ} {A C : Polynomial ℂ} {R₁ : ℝ}
    (hdeg : C.degree ≤ (hpPoly p A C).degree)
    (hne : ∀ z : ℂ, R₁ ≤ ‖z‖ → (hpPoly p A C).eval z ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖pencilSymbol p A C z‖ ≤ M :=
  Shields.exists_bound_eval_div_of_degree_le hdeg hne

/-- The exterior bound with the degree hypothesis discharged, in the case `deg A < deg C`. -/
theorem exists_bound_pencilSymbol_on_exterior_of_degree_lt {p : ℂ} {A C : Polynomial ℂ} {R₁ : ℝ}
    (hC : C ≠ 0) (hAC : A.degree < C.degree) (hp : p ≠ 1)
    (hne : ∀ z : ℂ, R₁ ≤ ‖z‖ → (hpPoly p A C).eval z ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖pencilSymbol p A C z‖ ≤ M :=
  exists_bound_pencilSymbol_on_exterior (degree_le_degree_hpPoly_of_degree_lt hC hAC hp) hne

/-- The exterior bound with the degree hypothesis discharged, in the case `deg C < deg A`. -/
theorem exists_bound_pencilSymbol_on_exterior_of_degree_gt {p : ℂ} {A C : Polynomial ℂ} {R₁ : ℝ}
    (hCA : C.degree < A.degree) (hp : p ≠ 0)
    (hne : ∀ z : ℂ, R₁ ≤ ‖z‖ → (hpPoly p A C).eval z ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖pencilSymbol p A C z‖ ≤ M :=
  exists_bound_pencilSymbol_on_exterior (degree_le_degree_hpPoly_of_degree_gt hCA hp) hne

/-! ## The Andréief representation -/

section Andreief

variable {k : ℕ} {ρ : ℝ} {G : ℂ → ℂ}

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean
private theorem continuousOn_polyCircle_prod (hρ : 0 < ρ)
    (hG : ContinuousOn G (Metric.sphere 0 ρ)) (e : Fin k → ℤ) :
    ContinuousOn (fun t : Fin k → ℂ => ∏ a, G (t a) * t a ^ e a) (polyCircle k ρ) := by
  refine continuousOn_finsetProd _ fun a _ => ContinuousOn.mul ?_ ?_
  · exact hG.comp (continuous_apply a).continuousOn (mapsTo_polyCircle hρ a)
  · exact (continuous_apply a).continuousOn.zpow₀ _ fun t ht =>
      Or.inl (ne_zero_of_mem_polyCircle hρ.ne' ht a)

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean
private theorem continuous_vandermondeProd :
    Continuous (fun t : Fin k → ℂ => vandermondeProd t) := by
  refine continuous_finsetProd _ fun a _ => continuous_finsetProd _ fun b _ => ?_
  exact (continuous_apply b).sub (continuous_apply a)

-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean
end Andreief

/-- **`lem:andreief`, `eq:andreief`.**  The staircase minor
`𝒟_{n,k}(p) = det[B_{n-i+j}(p)]` of the Taylor coefficients of the pencil
`F_p = C/H_p` is the `k`-fold contour integral
\[
  \frac{(-1)^{k(k-1)/2}}{k!(2\pi i)^k}
  \int_{\Gamma^k}\Delta(t)^2\prod_{a=1}^k\frac{t_a^{-n-k}C(t_a)}{H_p(t_a)}\,dt_a .
\]
`Γ` is the circle `|t| = ρ`, on which — indeed on the whole closed disc — `H_p`
is assumed not to vanish, so `F_p` is holomorphic there.  Indices are zero-based;
the paper's one-based `\det[B_{n-i+j}]_{i,j=1}^k` is the same matrix. -/
theorem det_staircase_eq_andreief {k : ℕ} (n : ℤ) {p : ℂ} {A C : Polynomial ℂ} {r ρ : ℝ≥0}
    (hr : 0 < r) (hρ : 0 < ρ) {B : ℤ → ℂ}
    (hH : ∀ z ∈ Metric.closedBall (0 : ℂ) (ρ : ℝ), (hpPoly p A C).eval z ≠ 0)
    (hneg : ∀ m : ℤ, m < 0 → B m = 0)
    (hB : ∀ w : ℂ, ‖w‖ < (r : ℝ) →
        HasSum (fun m : ℕ => B m * w ^ m) (pencilSymbol p A C w)) :
    (Matrix.of fun i j : Fin k => B (n - (i.val : ℤ) + (j.val : ℤ))).det
      = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k (ρ : ℝ)
            (fun t => vandermondeProd t ^ 2
              * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)) := by
  have hF : DifferentiableOn ℂ (pencilSymbol p A C) (Metric.closedBall 0 (ρ : ℝ)) :=
    differentiableOn_pencilSymbol hH
  have hG : ContinuousOn (pencilSymbol p A C) (Metric.sphere 0 (ρ : ℝ)) :=
    hF.continuousOn.mono Metric.sphere_subset_closedBall
  have hswap : (fun t : Fin k → ℂ => vandermondeProd t ^ 2
        * ∏ a, pencilSymbol p A C (t a) * t a ^ (-n - (k : ℤ)))
      = fun t : Fin k → ℂ => vandermondeProd t ^ 2
          * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a) :=
    funext fun t => congrArg _ (Finset.prod_congr rfl fun a _ => mul_comm _ _)
  rw [det_staircase_eq_circleIntegralPow n (by exact_mod_cast hρ) hG
    (coeffInt_of_taylor hr hρ hneg hB hF), hswap]

/-! ## Triangular exponents

The three exponents `k(k-1)/2`, `k`, `k(k+1)/2` that the residue bookkeeping of
`prop:root-subset` moves between. -/

private theorem tri_add (k : ℕ) : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
  have h2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
  rw [Nat.choose_one_right, Nat.choose_two_right, Nat.choose_two_right] at h2
  simp only [Nat.add_sub_cancel] at h2
  rw [mul_comm k (k + 1), h2]
  exact Nat.add_comm _ _

private theorem tri_sum (k : ℕ) : k * (k + 1) / 2 + k * (k - 1) / 2 = k * k := by
  obtain ⟨m, hm⟩ : ∃ m, k * (k - 1) = m + m := by
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ q =>
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self q
      exact ⟨r, by simp only [Nat.add_sub_cancel]; rw [mul_comm]; omega⟩
  have hk : k * (k - 1) + k = k * k := by
    cases k with
    | zero => rfl
    | succ q => simp only [Nat.add_sub_cancel]; ring
  rw [hm] at hk
  rw [(tri_add k).symm, hm]
  omega

/-- `(-1)^{k(k-1)/2} · (-1)^k = (-1)^{k(k+1)/2}`: the `k` contour enlargements of
`prop:root-subset` turn the prefactor of `eq:andreief` into that of `eq:Asubset`. -/
theorem neg_one_pow_tri_add (k : ℕ) :
    (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1) ^ k = (-1) ^ (k * (k + 1) / 2) := by
  rw [← pow_add, tri_add]

/-- `(-1)^{k(k+1)/2} · (-1)^{k(k-1)/2} = (-1)^{k^2} = (-1)^k`: the two signs of
`eq:Asubset-closed`. -/
theorem neg_one_pow_tri_sum (k : ℕ) :
    (-1 : ℂ) ^ (k * (k + 1) / 2) * (-1) ^ (k * (k - 1) / 2) = (-1) ^ k := by
  rw [← pow_add, tri_sum]
  rcases Nat.even_or_odd k with h | h
  · rw [(h.mul_right k).neg_one_pow, h.neg_one_pow]
  · rw [(h.mul h).neg_one_pow, h.neg_one_pow]

/-! ## The residue rewriting of `prop:root-subset` -/

@[simp] theorem derivative_hpPoly_eval (p : ℂ) (A C : Polynomial ℂ) (z : ℂ) :
    (hpPoly p A C).derivative.eval z
      = (1 - p) * C.derivative.eval z + p * A.derivative.eval z := by
  simp [hpPoly]

/-! ### Uniform simplicity of a root along a continuous selection

A residue at a simple root carries `1/H_p'(ζ)`, so bounding it uniformly over a *set* of
parameters needs a **lower** bound on `|H_p'(ζ p)|` there.  Along a continuous choice of the root
on a compact parameter set at each point of which the root is simple, that is the extreme value
theorem: pointwise simplicity plus compactness gives uniform simplicity, and nothing about the
packet beyond a continuous selection is required.
-/

/-- `H_p'` is jointly continuous in the parameter and the point, because `H_p` is affine in `p`:
`H_p' = (1-p)C' + pA'`. -/
theorem continuous_derivative_hpPoly {A C : Polynomial ℂ} :
    Continuous fun q : ℂ × ℂ => (hpPoly q.1 A C).derivative.eval q.2 := by
  have h : (fun q : ℂ × ℂ => (hpPoly q.1 A C).derivative.eval q.2)
      = fun q : ℂ × ℂ => (1 - q.1) * C.derivative.eval q.2 + q.1 * A.derivative.eval q.2 := by
    funext q; rw [derivative_hpPoly_eval]
  rw [h]
  exact ((continuous_const.sub continuous_fst).mul
    ((Polynomial.continuous C.derivative).comp continuous_snd)).add
    (continuous_fst.mul ((Polynomial.continuous A.derivative).comp continuous_snd))

/-- **Uniform simplicity from pointwise simplicity.**  Along a continuous choice `ζ` of a root of
the pencil, on a compact nonempty set of parameters at each of which that root is simple,
`|H_p'(ζ p)|` is bounded below by a *single* positive constant.

This is the ingredient a residue bound uniform over a parameter set needs, and it is **not** a
further assumption about the packet: it follows from simplicity at every point by the extreme
value theorem.  What the hypotheses do require is a root selection continuous on the whole set,
and that is where the real content sits — across a collision no continuous selection of an
individual root exists, so the statement is empty there rather than false. -/
theorem exists_lower_bound_derivative_hpPoly {A C : Polynomial ℂ} {S : Set ℂ}
    (hS : IsCompact S) (hSne : S.Nonempty) {ζ : ℂ → ℂ} (hζ : ContinuousOn ζ S)
    (hd0 : ∀ p ∈ S, (hpPoly p A C).derivative.eval (ζ p) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S, c ≤ ‖(hpPoly p A C).derivative.eval (ζ p)‖ := by
  have hcont : ContinuousOn (fun p => ‖(hpPoly p A C).derivative.eval (ζ p)‖) S :=
    (continuous_derivative_hpPoly.comp_continuousOn (continuousOn_id.prodMk hζ)).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hSne hcont
  exact ⟨‖(hpPoly p₀ A C).derivative.eval (ζ p₀)‖, norm_pos_iff.mpr (hd0 p₀ hp₀),
    fun p hp => isMinOn_iff.mp hmin p hp⟩

/-- The derivative of the meromorphic symbol `f = A/C` of `eq:fAC`. -/
noncomputable def symbolDeriv (A C : Polynomial ℂ) (z : ℂ) : ℂ :=
  deriv (fun w => A.eval w / C.eval w) z

theorem hasDerivAt_symbolQuot {A C : Polynomial ℂ} {z : ℂ} (hC : C.eval z ≠ 0) :
    HasDerivAt (fun w => A.eval w / C.eval w)
      ((A.derivative.eval z * C.eval z - A.eval z * C.derivative.eval z) / C.eval z ^ 2) z :=
  (A.hasDerivAt z).div (C.hasDerivAt z) hC

theorem symbolDeriv_eq {A C : Polynomial ℂ} {z : ℂ} (hC : C.eval z ≠ 0) :
    symbolDeriv A C z
      = (A.derivative.eval z * C.eval z - A.eval z * C.derivative.eval z) / C.eval z ^ 2 :=
  (hasDerivAt_symbolQuot hC).deriv

/-- **The residue rewriting of `prop:root-subset`.**  At a zero `ζ` of
`H_p = C(1-p+pf)` one has `H_p'(ζ) = p f'(ζ) C(ζ)`. -/
theorem derivative_hpPoly_eval_of_isRoot {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ}
    (hζ : (hpPoly p A C).eval ζ = 0) (hC : C.eval ζ ≠ 0) :
    (hpPoly p A C).derivative.eval ζ = p * symbolDeriv A C ζ * C.eval ζ := by
  have hHz : (1 - p) * C.eval ζ + p * A.eval ζ = 0 := by
    rw [← hpPoly_eval p A C ζ]; exact hζ
  rw [derivative_hpPoly_eval, symbolDeriv_eq hC]
  set a := A.eval ζ
  set c := C.eval ζ
  set a' := A.derivative.eval ζ
  set c' := C.derivative.eval ζ
  have hc : c ≠ 0 := hC
  have hdiv : (a' * c - a * c') / c ^ 2 * c ^ 2 = a' * c - a * c' :=
    div_mul_cancel₀ _ (pow_ne_zero 2 hc)
  refine mul_right_cancel₀ (pow_ne_zero 2 hc) ?_
  calc ((1 - p) * c' + p * a') * c ^ 2
      = p * (a' * c - a * c') * c + c' * c * ((1 - p) * c + p * a) := by ring
    _ = p * (a' * c - a * c') * c := by rw [hHz, mul_zero, add_zero]
    _ = p * ((a' * c - a * c') / c ^ 2 * c ^ 2) * c := by rw [hdiv]
    _ = p * ((a' * c - a * c') / c ^ 2) * c * c ^ 2 := by ring

/-- The residue of `C/H_p` at a simple zero `ζ` of `H_p`, in the form
`C(ζ)/H_p'(ζ) = 1/(p f'(ζ))` used in the proof of `prop:root-subset`. -/
theorem eval_div_derivative_hpPoly {p : ℂ} {A C : Polynomial ℂ} {ζ : ℂ}
    (hζ : (hpPoly p A C).eval ζ = 0) (hC : C.eval ζ ≠ 0) :
    C.eval ζ / (hpPoly p A C).derivative.eval ζ = (p * symbolDeriv A C ζ)⁻¹ := by
  rw [derivative_hpPoly_eval_of_isRoot hζ hC]
  rcases eq_or_ne (p * symbolDeriv A C ζ) 0 with h | h
  · rw [h, zero_mul, inv_zero, div_zero]
  · field_simp

/-! ## The packet polynomial and the discriminant identity -/

/-- The monic packet polynomial `W_S(t) = ∏_{ν ∈ S}(t - ζ_ν)` of
`eq:Asubset-closed`. -/
noncomputable def packetPoly {k : ℕ} (ζ : Fin k → ℂ) : Polynomial ℂ :=
  ∏ b, (Polynomial.X - Polynomial.C (ζ b))

theorem packetPoly_eval_eq_zero {k : ℕ} (ζ : Fin k → ℂ) (a : Fin k) :
    (packetPoly ζ).eval (ζ a) = 0 := by
  rw [packetPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem derivative_packetPoly_eval {k : ℕ} (ζ : Fin k → ℂ) (a : Fin k) :
    (packetPoly ζ).derivative.eval (ζ a) = ∏ b ∈ Finset.univ.erase a, (ζ a - ζ b) := by
  rw [packetPoly, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single a]
  · simp [Polynomial.eval_prod]
  · intro b _ hba
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_left ?_ _
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hba (h ▸ rfl), Finset.mem_univ a⟩)
      (by simp)
  · simp

private theorem sum_card_Ioi (k : ℕ) :
    (∑ a : Fin k, (Finset.Ioi a).card) = k * (k - 1) / 2 := by
  have h1 : ∀ a : Fin k, (Finset.Ioi a).card = k - 1 - a.val := fun a => Fin.card_Ioi a
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => h1 a,
    Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k,
    Finset.sum_range_reflect (fun i => i) k, Finset.sum_range_id]

/-- **The discriminant identity of `eq:Asubset-closed`.**
`∏_ν W_S'(ζ_ν) = (-1)^{k(k-1)/2} Δ(ζ_S)^2`. -/
theorem prod_derivative_packetPoly {k : ℕ} (ζ : Fin k → ℂ) :
    (∏ a, (packetPoly ζ).derivative.eval (ζ a))
      = (-1) ^ (k * (k - 1) / 2) * vandermondeProd ζ ^ 2 := by
  have herase : ∀ a : Fin k, Finset.univ.erase a = Finset.Iio a ∪ Finset.Ioi a := by
    intro a
    ext b
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    constructor
    · exact fun h => (lt_or_gt_of_ne h).imp id id
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
  have hdisj : ∀ a : Fin k, Disjoint (Finset.Iio a) (Finset.Ioi a) := by
    intro a
    refine Finset.disjoint_left.mpr fun b hb hb' => ?_
    rw [Finset.mem_Iio] at hb
    rw [Finset.mem_Ioi] at hb'
    exact absurd (hb.trans hb') (lt_irrefl b)
  have hlow : (∏ a : Fin k, ∏ b ∈ Finset.Iio a, (ζ a - ζ b)) = vandermondeProd ζ := by
    rw [vandermondeProd]
    exact Finset.prod_comm' (by intro x y; simp)
  have hhigh : (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (ζ a - ζ b))
      = (-1) ^ (k * (k - 1) / 2) * vandermondeProd ζ := by
    have h1 : ∀ a : Fin k, (∏ b ∈ Finset.Ioi a, (ζ a - ζ b))
        = (-1) ^ (Finset.Ioi a).card * ∏ b ∈ Finset.Ioi a, (ζ b - ζ a) := by
      intro a
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun b _ => by ring
    rw [Finset.prod_congr rfl fun a (_ : a ∈ Finset.univ) => h1 a, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, sum_card_Ioi, vandermondeProd]
  calc (∏ a, (packetPoly ζ).derivative.eval (ζ a))
      = ∏ a : Fin k, (∏ b ∈ Finset.Iio a, (ζ a - ζ b)) * ∏ b ∈ Finset.Ioi a, (ζ a - ζ b) :=
        Finset.prod_congr rfl fun a _ => by
          rw [derivative_packetPoly_eval, herase a, Finset.prod_union (hdisj a)]
    _ = (-1) ^ (k * (k - 1) / 2) * vandermondeProd ζ ^ 2 := by
        rw [Finset.prod_mul_distrib, hlow, hhigh]
        ring

/-- `Δ(ζ_S)^2 = (-1)^{k(k-1)/2} ∏_ν W_S'(ζ_ν)`, the form used in
`eq:Asubset-closed`. -/
theorem vandermondeProd_sq_eq_prod_derivative {k : ℕ} (ζ : Fin k → ℂ) :
    vandermondeProd ζ ^ 2
      = (-1) ^ (k * (k - 1) / 2) * ∏ a, (packetPoly ζ).derivative.eval (ζ a) := by
  rw [prod_derivative_packetPoly, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- At a root `ζ_ν` of the packet, the derivative of `H_p = W_S Ψ_S` is
`W_S'(ζ_ν) Ψ_S(ζ_ν)`. -/
theorem derivative_eval_of_packet_factor {k : ℕ} {p : ℂ} {A C : Polynomial ℂ}
    {ζ : Fin k → ℂ} {Ψ : Polynomial ℂ} (hfac : hpPoly p A C = packetPoly ζ * Ψ)
    (ν : Fin k) :
    (hpPoly p A C).derivative.eval (ζ ν)
      = (packetPoly ζ).derivative.eval (ζ ν) * Ψ.eval (ζ ν) := by
  rw [hfac, Polynomial.derivative_mul]
  simp [packetPoly_eval_eq_zero ζ ν]

/-! ## The root-subset expansion -/

/-- `ℜ_S(p) = ∏_{ν ∈ S} ζ_ν(p)` of `eq:Rsubset`. -/
noncomputable def packetProduct {k : ℕ} (ζ : Fin k → ℂ) : ℂ := ∏ ν, ζ ν

/-- `𝒜_S(p)` of `eq:Asubset`. -/
noncomputable def amplitude {k : ℕ} (p : ℂ) (A C : Polynomial ℂ) (ζ : Fin k → ℂ) : ℂ :=
  (-1) ^ (k * (k + 1) / 2) * vandermondeProd ζ ^ 2
    * ∏ ν, ζ ν ^ (-(k : ℤ)) / (p * symbolDeriv A C (ζ ν))

private theorem prod_zpow_neg_natCast {k : ℕ} (ζ : Fin k → ℂ) (m : ℕ) :
    (∏ ν, ζ ν ^ (-(m : ℤ))) = (∏ ν, ζ ν) ^ (-(m : ℤ)) :=
  Finset.prod_zpow _ _ _

/-- **`eq:Asubset-closed`.**  The residue-free form of the amplitude:
`𝒜_S = (-1)^k ℜ_S^{-k} ∏_{ν ∈ S} C(ζ_ν)/Ψ_S(ζ_ν)`.  The hypotheses are the ones
`prop:root-subset` runs under: `H_p` factors as `W_S Ψ_S` over the packet, the
`ζ_ν` are simple zeros of `W_S`, and none of them is a zero of `C` or of the
complementary factor `Ψ_S`. -/
theorem amplitude_eq_residue_free {k : ℕ} {p : ℂ} {A C : Polynomial ℂ} {ζ : Fin k → ℂ}
    {Ψ : Polynomial ℂ}
    (hfac : hpPoly p A C = packetPoly ζ * Ψ)
    (hCne : ∀ ν, C.eval (ζ ν) ≠ 0)
    (hWne : ∀ ν, (packetPoly ζ).derivative.eval (ζ ν) ≠ 0)
    (hΨne : ∀ ν, Ψ.eval (ζ ν) ≠ 0) :
    amplitude p A C ζ
      = (-1) ^ k * packetProduct ζ ^ (-(k : ℤ)) * ∏ ν, C.eval (ζ ν) / Ψ.eval (ζ ν) := by
  have hroot : ∀ ν, (hpPoly p A C).eval (ζ ν) = 0 := fun ν => by
    rw [hfac, Polynomial.eval_mul, packetPoly_eval_eq_zero ζ ν, zero_mul]
  have hpf : ∀ ν, p * symbolDeriv A C (ζ ν)
      = (packetPoly ζ).derivative.eval (ζ ν) * Ψ.eval (ζ ν) / C.eval (ζ ν) := by
    intro ν
    have h := derivative_hpPoly_eval_of_isRoot (hroot ν) (hCne ν)
    rw [derivative_eval_of_packet_factor hfac ν] at h
    rw [h, mul_div_assoc, div_self (hCne ν), mul_one]
  have hterm : ∀ ν, ζ ν ^ (-(k : ℤ)) / (p * symbolDeriv A C (ζ ν))
      = ζ ν ^ (-(k : ℤ)) * (C.eval (ζ ν) / Ψ.eval (ζ ν))
        * ((packetPoly ζ).derivative.eval (ζ ν))⁻¹ := by
    intro ν
    have h1 := hCne ν
    have h2 := hΨne ν
    have h3 := hWne ν
    rw [hpf ν]
    generalize ζ ν ^ (-(k : ℤ)) = x
    field_simp
  have hWprod : (∏ a, (packetPoly ζ).derivative.eval (ζ a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ν _ => hWne ν
  rw [amplitude, vandermondeProd_sq_eq_prod_derivative,
    Finset.prod_congr rfl fun ν (_ : ν ∈ Finset.univ) => hterm ν,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    prod_zpow_neg_natCast, packetProduct, ← neg_one_pow_tri_sum k]
  generalize hW : (∏ a, (packetPoly ζ).derivative.eval (ζ a)) = W at hWprod ⊢
  generalize (∏ ν, ζ ν) ^ (-(k : ℤ)) = X
  generalize (∏ ν, C.eval (ζ ν) / Ψ.eval (ζ ν)) = Q
  field_simp

/-- **`eq:root-subset` of `prop:root-subset`.**  Given the Andréief representation
`eq:andreief` and the residue evaluation of the `k`-fold contour integral, the
staircase minor is the sum over `k`-subsets `S` of `𝒜_S ℜ_S^{-n}`.

The residue evaluation `hres` is a hypothesis rather than a conclusion: it is the
contour-enlargement step of `prop:root-subset`, which needs the residue theorem in
`k` variables.  Its shape records what that step delivers — each of the `k`
enlargements contributes a factor `-2πi` times the enclosed residues, and each
`k`-subset is met `k!` times, once per assignment of its roots to the `k`
variables.  What licenses the enlargement is the degree count of
`outer_degree_lt_neg_one_iff` below, `n ≥ k + deg C - deg H_p`. -/
theorem det_staircase_eq_root_subset {k N : ℕ} (n : ℤ) {p : ℂ} {A C : Polynomial ℂ}
    {ρ : ℝ} {ζ : Fin N → ℂ} {D : ℂ}
    (hζ0 : ∀ ν, ζ ν ≠ 0)
    (hand : D = (-1) ^ (k * (k - 1) / 2) / ((Nat.factorial k : ℂ) * (2 * π * I) ^ k)
        * circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a)))
    (hres : circleIntegralPow k ρ (fun t => vandermondeProd t ^ 2
            * ∏ a, t a ^ (-n - (k : ℤ)) * pencilSymbol p A C (t a))
        = (-1) ^ k * (2 * π * I) ^ k * (Nat.factorial k : ℂ)
          * ∑ s ∈ increasingSelections k N, vandermondeProd (ζ ∘ s) ^ 2
              * ∏ ν, ζ (s ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (s ν)))) :
    D = ∑ s ∈ increasingSelections k N,
          amplitude p A C (ζ ∘ s) * packetProduct (ζ ∘ s) ^ (-n) := by
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsplit : ∀ s : Fin k → Fin N,
      (∏ ν, ζ (s ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (s ν))))
        = packetProduct (ζ ∘ s) ^ (-n)
          * ∏ ν, (ζ ∘ s) ν ^ (-(k : ℤ)) / (p * symbolDeriv A C ((ζ ∘ s) ν)) := by
    intro s
    have hterm : ∀ ν : Fin k, ζ (s ν) ^ (-n - (k : ℤ)) / (p * symbolDeriv A C (ζ (s ν)))
        = ζ (s ν) ^ (-n) * (ζ (s ν) ^ (-(k : ℤ)) / (p * symbolDeriv A C (ζ (s ν)))) := by
      intro ν
      rw [show (-n - (k : ℤ)) = -n + -(k : ℤ) by ring, zpow_add₀ (hζ0 (s ν))]
      ring
    simp only [packetProduct, Function.comp_apply]
    rw [Finset.prod_congr rfl fun ν (_ : ν ∈ Finset.univ) => hterm ν, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_zpow _ _ _
  rw [hand, hres, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hsplit s, amplitude, ← neg_one_pow_tri_add]
  generalize packetProduct (ζ ∘ s) ^ (-n) = R
  generalize vandermondeProd (ζ ∘ s) ^ 2 = V
  generalize (∏ ν, (ζ ∘ s) ν ^ (-(k : ℤ)) / (p * symbolDeriv A C ((ζ ∘ s) ν))) = P
  field_simp

/-! ## The degree at infinity

The condition under which the outer circles of `prop:root-subset` drop out. -/

/-- **The degree count of `prop:root-subset`.**  In the enlarged variable the
integrand of `eq:andreief` has degree `d = 2(k-1) - (n+k) + deg C - deg H_p` at
infinity — the three terms coming from `Δ(t)^2`, from `t_1^{-n-k}` and from
`C/H_p` — and the outer circle of radius `ϱ` contributes `O(ϱ^{d+1})`.  It drops
out exactly when `d + 1 < 0`, which is the hypothesis `n ≥ k + deg C - deg H_p`. -/
theorem outer_degree_lt_neg_one_iff (k n dC dH : ℤ) :
    2 * (k - 1) - (n + k) + dC - dH + 1 < 0 ↔ k + dC - dH ≤ n := by omega

/-- `deg H_p ≥ deg C` unless the leading coefficients of `(1-p)C` and `pA` cancel,
and then the degree condition holds for every `n ≥ k`. -/
theorem outer_degree_lt_neg_one_of_le (k n dC dH : ℤ) (hd : dC ≤ dH) (hn : k ≤ n) :
    2 * (k - 1) - (n + k) + dC - dH + 1 < 0 := by omega

/-- The outer circle of radius `ϱ` contributes `O(ϱ^{d+1})`: an integrand bounded
by `M ϱ^d` on `|z| = ϱ` has circle integral bounded in modulus by `2π M ϱ^{d+1}`. -/
theorem norm_circleIntegral_le_of_degree_bound {F : ℂ → ℂ} {ϱ M : ℝ} {d : ℤ} (hϱ : 0 < ϱ)
    (hF : ∀ z ∈ Metric.sphere (0 : ℂ) ϱ, ‖F z‖ ≤ M * ϱ ^ d) :
    ‖∮ z in C(0, ϱ), F z‖ ≤ 2 * π * M * ϱ ^ (d + 1) := by
  have h := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := ϱ) (f := F)
    hϱ.le hF
  calc ‖∮ z in C(0, ϱ), F z‖ ≤ 2 * π * ϱ * (M * ϱ ^ d) := h
    _ = 2 * π * M * ϱ ^ (d + 1) := by
        rw [zpow_add₀ hϱ.ne' d 1, zpow_one]
        ring

end EdreiClass
