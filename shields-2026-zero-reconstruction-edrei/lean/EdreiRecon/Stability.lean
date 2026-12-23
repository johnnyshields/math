import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Shields.Analysis.Complex.ExponentialEstimates

/-!
# Topological stability of the scalar reconstruction

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.4 «Topological stability»
(`subsec:scalar-topology`, `cor:topological-embedding`, `cor:W1-stability`).

The analytic content of the section is carried by one absolute disk, and the whole file is
organized around it.  An `Exponent` bundles the three hypotheses that `eq:absolute-radius`
extracts from `0 ≤ m_ℓ(ν) ≤ 1`: a holomorphic `L` on `‖w‖ ≤ 1/6` with `‖L‖ ≤ log(6/5)` and
`‖L'‖ ≤ 6/5`.  Everything downstream is proved for an arbitrary `Exponent`, so no property of
the measure is used beyond those two bounds; `momentExponent` then exhibits the exponent
`L_ν(w) = -∫ log(1 - wp) dν(p)` of a probability measure on `[0,1]` as one.

What is proved, on the Kerov transform `Ξ(w) = w exp (L w)`:

* `eq:absolute-radius`, `‖Ξ'(w) - 1‖ ≤ 11/25` on `‖w‖ ≤ 1/6`, and the consequences
  `Re Ξ' > 1/2` and `‖Ξ w - w‖ ≤ 11/150`;
* an inverse branch `eta` on the closed disk `‖u‖ ≤ 1/12`, single-valued with `‖eta u‖ ≤ 1/6`;
* `eq:inverse-comparison`, `‖eta u - eta' u‖ ≤ 2 sup_{‖w‖ ≤ 1/6} ‖Ξ w - Ξ' w‖`;
* `cor:W1-stability`, `‖f_μ(u) - f_ν(u)‖ ≤ (2/25) W₁(μ, ν)` on `‖u‖ ≤ 1/12`, where
  `f_ν = 1 - eta_ν`;
* the quantitative implication (1) ⟹ (3) of `cor:topological-embedding`: `W₁(μ_i, ν) → 0`
  forces `f_{μ_i} → f_ν` uniformly on `‖u‖ ≤ 1/12`.

Three points where the Lean development departs from the paper, none of them silent.

*Rouché is replaced by a contraction.*  Mathlib has no argument principle and no winding
number, but `‖Ξ w - w‖ ≤ 11/150` makes `w ↦ u - (Ξ w - w)` a self-map of `‖w‖ ≤ 1/6` for
`‖u‖ ≤ 1/12`, contracting with constant `11/25 < 1`, so Banach gives existence.  Uniqueness
needs no fixed-point theory at all: `eq:absolute-radius` and the reverse triangle inequality
give `‖Ξ w₁ - Ξ w₂‖ ≥ (14/25) ‖w₁ - w₂‖` directly, which is stronger than the `1/2` the paper
reads off `Re Ξ' > 1/2`.  Both forms are recorded.  A consequence is that `eta` is defined on
the *closed* disk `‖u‖ ≤ 1/12`, where the paper's Rouché argument needs a fixed `r₀ < 1/12`.
The inverse branch is not shown to be holomorphic; it is constructed, and the Lipschitz bound
`‖eta u₁ - eta u₂‖ ≤ (25/14) ‖u₁ - u₂‖` is what the stability statements consume.

*Two paper constants are not sharp, and both forms are stated.*  `‖Ξ w - w‖ ≤ 1/12` holds with
`11/150 ≈ 0.0733` in place of `1/12 ≈ 0.0833`, and the factor `2` of `eq:inverse-comparison`
holds with `25/14 ≈ 1.786`.  The slack is deliberate in the paper: `1/12` is exactly the radius
the Rouché step consumes.  The sharp constants are proved and the paper's forms are corollaries
of them, so `cor:W1-stability` also holds with `1/14` in place of `2/25`.

*`W₁` is defined by the dual formula.*  Mathlib carries no Wasserstein distance and no
Kantorovich--Rubinstein duality theorem, so `W1` is the supremum of `∫ f dμ - ∫ f dν` over
globally `1`-Lipschitz `f` with `f 0 = 0`.  The paper uses `W₁` only through that side of the
duality; the equality with the transport-cost definition is classical and is not proved here.

Four statements this module leaves open are proved elsewhere in the development, and the
hypotheses here are met rather than assumed: weak convergence of probability measures on
`[0,1]` implies `W₁ → 0` — the bridge from `cor:topological-embedding` (1) to the hypothesis
proved against here — by `Embedding.tendsto_W1_of_tendsto`, with the converse in
`Embedding.tendsto_iff_tendsto_W1`; Hausdorff moment determinacy on `[0,1]` by
`Shields.eq_of_forall_integral_pow_eq`; the parameter measure `τ_μ` and with it condition (2)
by `InfiniteParamMeasure.tauEdrei` together with `ParamWeakLimit` and
`InfiniteParamWeakLimit`; and the implications out of (3) by `PickImage`.  What is genuinely
not proved here is only the duality above: `W1` is the dual supremum, and its equality with
the transport-cost definition is classical and unused.

Sorry-free.
-/

namespace EdreiRecon

export Shields (norm_cexp_sub_cexp_le norm_cexp_sub_one_le norm_clog_one_sub_le)

open Set Metric

/-! ## Two sharp scalar estimates

Mathlib carries `Complex.norm_exp_sub_one_le : ‖z‖ ≤ 1 → ‖exp z - 1‖ ≤ 2 * ‖z‖`, which is too
weak here, and no bound at all on `‖log (1 - ζ)‖`.  Both sharp bounds come from the same
fencing argument: compare the norm of a complex path derivative against the derivative of a
real boundary function along `[0,1]`.
-/

/-! ## The absolute disk

`eq:absolute-radius` reaches the measure `ν` only through two bounds on the exponent
`L_ν(w) = Σ_{ℓ ≥ 1} m_ℓ(ν) w^ℓ / ℓ`, valid on the closed disk of radius `r = 1/6`:

  `‖L_ν‖ ≤ -log (1 - r) = log (6/5)`   and   `‖L_ν'‖ ≤ (1 - r)⁻¹ = 6/5`,

and those are exactly what `0 ≤ m_ℓ(ν) ≤ 1` delivers.  Abstracting the measure into these two
bounds is what makes the radius `μ`-independent, which is the content of the paragraph: every
statement up to `eq:inverse-comparison` is uniform over the class.  `Exponent` packages them.
-/

/-- An exponent on the absolute disk `‖w‖ ≤ 1/6`: a function `L` with derivative `dL`, subject
to the two bounds `‖L‖ ≤ log (6/5)` and `‖dL‖ ≤ 6/5` that `0 ≤ m_ℓ(ν) ≤ 1` supplies for
`L_ν(w) = -∫ log (1 - wp) dν(p)`. -/
structure Exponent where
  /-- The exponent, the paper's `L_ν`. -/
  L : ℂ → ℂ
  /-- Its derivative on the absolute disk. -/
  dL : ℂ → ℂ
  hasDerivAt_L : ∀ w : ℂ, ‖w‖ ≤ 1 / 6 → HasDerivAt L (dL w) w
  norm_L_le : ∀ w : ℂ, ‖w‖ ≤ 1 / 6 → ‖L w‖ ≤ Real.log (6 / 5)
  norm_dL_le : ∀ w : ℂ, ‖w‖ ≤ 1 / 6 → ‖dL w‖ ≤ 6 / 5

namespace Exponent

variable (E E' : Exponent) {w w₁ w₂ : ℂ}

/-- The Kerov transform `Ξ_ν(w) = w e^{L_ν(w)}` of `eq:Xi-mu`. -/
noncomputable def Xi (w : ℂ) : ℂ := w * Complex.exp (E.L w)

/-- The derivative of `Ξ_ν` on the absolute disk. -/
noncomputable def dXi (w : ℂ) : ℂ := Complex.exp (E.L w) * (1 + w * E.dL w)

@[simp] theorem Xi_zero : E.Xi 0 = 0 := by simp [Xi]

theorem norm_exp_L_le (hw : ‖w‖ ≤ 1 / 6) : ‖Complex.exp (E.L w)‖ ≤ 6 / 5 := by
  have h : (E.L w).re ≤ Real.log (6 / 5) :=
    le_trans (Complex.re_le_norm _) (E.norm_L_le w hw)
  calc ‖Complex.exp (E.L w)‖ = Real.exp (E.L w).re := Complex.norm_exp _
    _ ≤ Real.exp (Real.log (6 / 5)) := Real.exp_le_exp.2 h
    _ = 6 / 5 := Real.exp_log (by norm_num)

theorem norm_exp_L_sub_one_le (hw : ‖w‖ ≤ 1 / 6) : ‖Complex.exp (E.L w) - 1‖ ≤ 1 / 5 := by
  have h := norm_cexp_sub_one_le (E.L w)
  have h2 : Real.exp ‖E.L w‖ ≤ 6 / 5 := by
    calc Real.exp ‖E.L w‖ ≤ Real.exp (Real.log (6 / 5)) :=
          Real.exp_le_exp.2 (E.norm_L_le w hw)
      _ = 6 / 5 := Real.exp_log (by norm_num)
  linarith

theorem hasDerivAt_Xi (hw : ‖w‖ ≤ 1 / 6) : HasDerivAt E.Xi (E.dXi w) w := by
  have h := (hasDerivAt_id w).mul (E.hasDerivAt_L w hw).cexp
  have heq : (1 : ℂ) * Complex.exp (E.L w) + w * (Complex.exp (E.L w) * E.dL w) = E.dXi w := by
    unfold dXi; ring
  rw [← heq]
  exact h

/-- `eq:absolute-radius`: on `‖w‖ ≤ 1/6`,

  `‖Ξ_ν'(w) - 1‖ ≤ r/(1-r) + r/(1-r)² = 1/5 + 6/25 = 11/25 < 1/2`,

uniformly in the measure. -/
theorem norm_dXi_sub_one_le (hw : ‖w‖ ≤ 1 / 6) : ‖E.dXi w - 1‖ ≤ 11 / 25 := by
  have hsplit : E.dXi w - 1 = (Complex.exp (E.L w) - 1) + w * E.dL w * Complex.exp (E.L w) := by
    simp [dXi]; ring
  have h1 : ‖Complex.exp (E.L w) - 1‖ ≤ 1 / 5 := E.norm_exp_L_sub_one_le hw
  have h2 : ‖w * E.dL w * Complex.exp (E.L w)‖ ≤ 6 / 25 := by
    have hd := E.norm_dL_le w hw
    have he := E.norm_exp_L_le hw
    have hpair : ‖w‖ * ‖E.dL w‖ ≤ (1 / 6) * (6 / 5) :=
      mul_le_mul hw hd (norm_nonneg _) (by norm_num)
    calc ‖w * E.dL w * Complex.exp (E.L w)‖ = ‖w‖ * ‖E.dL w‖ * ‖Complex.exp (E.L w)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (1 / 6) * (6 / 5) * (6 / 5) :=
          mul_le_mul hpair he (norm_nonneg _) (by norm_num)
      _ = 6 / 25 := by norm_num
  calc ‖E.dXi w - 1‖ ≤ ‖Complex.exp (E.L w) - 1‖ + ‖w * E.dL w * Complex.exp (E.L w)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ 1 / 5 + 6 / 25 := add_le_add h1 h2
    _ = 11 / 25 := by norm_num

/-- `Re Ξ_ν' > 1/2` on the absolute disk, with the sharper value `14/25`. -/
theorem re_dXi_ge (hw : ‖w‖ ≤ 1 / 6) : 14 / 25 ≤ (E.dXi w).re := by
  have h := E.norm_dXi_sub_one_le hw
  have h2 : (1 - E.dXi w).re ≤ ‖1 - E.dXi w‖ := Complex.re_le_norm _
  rw [norm_sub_rev] at h2
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

theorem half_lt_re_dXi (hw : ‖w‖ ≤ 1 / 6) : 1 / 2 < (E.dXi w).re :=
  lt_of_lt_of_le (by norm_num) (E.re_dXi_ge hw)

/-- The perturbation `w ↦ Ξ_ν(w) - w` is `11/25`-Lipschitz on the absolute disk. -/
theorem norm_perturbation_sub_le (hw₁ : ‖w₁‖ ≤ 1 / 6) (hw₂ : ‖w₂‖ ≤ 1 / 6) :
    ‖(E.Xi w₁ - w₁) - (E.Xi w₂ - w₂)‖ ≤ 11 / 25 * ‖w₁ - w₂‖ := by
  have hmem : ∀ v : ℂ, ‖v‖ ≤ 1 / 6 ↔ v ∈ closedBall (0 : ℂ) (1 / 6) := by
    intro v; simp
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => E.Xi v - v) (f' := fun v => E.dXi v - 1) ?_ ?_ (convex_closedBall _ _)
    ((hmem w₂).1 hw₂) ((hmem w₁).1 hw₁)
  · intro v hv
    exact ((E.hasDerivAt_Xi ((hmem v).2 hv)).sub (hasDerivAt_id v)).hasDerivWithinAt
  · intro v hv
    exact E.norm_dXi_sub_one_le ((hmem v).2 hv)

/-- `‖Ξ_ν(w) - w‖ ≤ 11/150` on the absolute disk.  The paper states the weaker `1/12`; both are
recorded, since `1/12` is what the self-map step of the contraction is written against. -/
theorem norm_Xi_sub_self_le (hw : ‖w‖ ≤ 1 / 6) : ‖E.Xi w - w‖ ≤ 11 / 150 := by
  have h := E.norm_perturbation_sub_le hw (w₂ := 0) (by norm_num)
  simp only [Xi_zero, sub_zero, sub_zero] at h
  calc ‖E.Xi w - w‖ ≤ 11 / 25 * ‖w‖ := h
    _ ≤ 11 / 25 * (1 / 6) := by gcongr
    _ = 11 / 150 := by norm_num

theorem norm_Xi_sub_self_le' (hw : ‖w‖ ≤ 1 / 6) : ‖E.Xi w - w‖ ≤ 1 / 12 :=
  le_trans (E.norm_Xi_sub_self_le hw) (by norm_num)

/-- Univalence of `Ξ_ν` on the convex disk `‖w‖ ≤ 1/6`, quantitatively.  The paper deduces
`‖Ξ_ν(w₁) - Ξ_ν(w₂)‖ ≥ ½‖w₁ - w₂‖` from `Re Ξ_ν' > 1/2`; the same constant, sharpened to
`14/25`, drops straight out of the Lipschitz bound on the perturbation. -/
theorem le_norm_Xi_sub_Xi (hw₁ : ‖w₁‖ ≤ 1 / 6) (hw₂ : ‖w₂‖ ≤ 1 / 6) :
    14 / 25 * ‖w₁ - w₂‖ ≤ ‖E.Xi w₁ - E.Xi w₂‖ := by
  have h := E.norm_perturbation_sub_le hw₁ hw₂
  have hrw : E.Xi w₁ - E.Xi w₂ = (w₁ - w₂) + ((E.Xi w₁ - w₁) - (E.Xi w₂ - w₂)) := by ring
  have := norm_sub_norm_le (w₁ - w₂) (-((E.Xi w₁ - w₁) - (E.Xi w₂ - w₂)))
  rw [sub_neg_eq_add, norm_neg] at this
  rw [hrw]
  linarith

theorem injOn_Xi : InjOn E.Xi (closedBall (0 : ℂ) (1 / 6)) := by
  intro a ha b hb hab
  have ha' : ‖a‖ ≤ 1 / 6 := by simpa using ha
  have hb' : ‖b‖ ≤ 1 / 6 := by simpa using hb
  have h := E.le_norm_Xi_sub_Xi ha' hb'
  rw [hab, sub_self, norm_zero] at h
  have h0 : ‖a - b‖ ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ## The inverse branch

The paper reads the single-valued inverse off Rouché's theorem.  What that argument consumes is
the Banach fixed-point theorem: for `‖u‖ ≤ 1/12` the map `w ↦ u - (Ξ_ν(w) - w)` carries the
absolute disk into itself and contracts it by `11/25 < 1`, and its fixed points are exactly the
solutions of `Ξ_ν(w) = u`.  Uniqueness needs no fixed-point theory at all: it is `injOn_Xi`.
-/

/-- The Banach iteration whose fixed points solve `Ξ_ν(w) = u`. -/
noncomputable def newton (u w : ℂ) : ℂ := u - (E.Xi w - w)

theorem isFixedPt_newton_iff (u w : ℂ) :
    Function.IsFixedPt (E.newton u) w ↔ E.Xi w = u := by
  unfold Function.IsFixedPt newton
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- The iteration maps the absolute disk into itself once `‖u‖ ≤ 1/12`:
`1/12 + 11/150 = 21/100 · (5/6) ≤ 1/6`. -/
theorem mapsTo_newton {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    MapsTo (E.newton u) (closedBall (0 : ℂ) (1 / 6)) (closedBall (0 : ℂ) (1 / 6)) := by
  intro w hw
  have hw' : ‖w‖ ≤ 1 / 6 := by simpa using hw
  have h := E.norm_Xi_sub_self_le hw'
  simp only [mem_closedBall, dist_zero_right]
  calc ‖E.newton u w‖ ≤ ‖u‖ + ‖E.Xi w - w‖ := norm_sub_le _ _
    _ ≤ 1 / 12 + 11 / 150 := add_le_add hu h
    _ ≤ 1 / 6 := by norm_num

theorem contractingWith_newton {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ContractingWith (11 / 25 : NNReal)
      (MapsTo.restrict (E.newton u) (closedBall (0 : ℂ) (1 / 6)) (closedBall (0 : ℂ) (1 / 6))
        (E.mapsTo_newton hu)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  have ha : ‖(a : ℂ)‖ ≤ 1 / 6 := by simpa using a.2
  have hb : ‖(b : ℂ)‖ ≤ 1 / 6 := by simpa using b.2
  have h := E.norm_perturbation_sub_le ha hb
  have heq : E.newton u a - E.newton u b = -((E.Xi a - a) - (E.Xi b - b)) := by
    unfold newton; ring
  have hK : ((11 / 25 : NNReal) : ℝ) = 11 / 25 := by norm_num
  simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, heq, norm_neg, hK]
  exact h

/-- Existence of the inverse branch on `‖u‖ ≤ 1/12`. -/
theorem exists_preimage {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ∃ w : ℂ, ‖w‖ ≤ 1 / 6 ∧ E.Xi w = u := by
  obtain ⟨y, hy, hfix, -, -⟩ :=
    (E.contractingWith_newton hu).exists_fixedPoint' isClosed_closedBall.isComplete
      (E.mapsTo_newton hu) (x := (0 : ℂ)) (by simp) (edist_ne_top _ _)
  exact ⟨y, by simpa using hy, (E.isFixedPt_newton_iff u y).1 hfix⟩

/-- Existence *and* uniqueness: the branch is single valued. -/
theorem existsUnique_preimage {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ∃! w : ℂ, ‖w‖ ≤ 1 / 6 ∧ E.Xi w = u := by
  obtain ⟨w, hw, hXw⟩ := E.exists_preimage hu
  refine ⟨w, ⟨hw, hXw⟩, fun v hv => ?_⟩
  exact E.injOn_Xi (by simpa using hv.1) (by simpa using hw) (hv.2.trans hXw.symm)

open Classical in
/-- The inverse branch `η_ν` of `cor:topological-embedding`, defined on `‖u‖ ≤ 1/12`. -/
noncomputable def eta (u : ℂ) : ℂ :=
  if h : ‖u‖ ≤ 1 / 12 then (E.exists_preimage h).choose else 0

theorem eta_mem {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) : ‖E.eta u‖ ≤ 1 / 6 := by
  rw [eta, dite_eq_left hu]
  exact (E.exists_preimage hu).choose_spec.1

@[simp] theorem Xi_eta {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) : E.Xi (E.eta u) = u := by
  rw [eta, dite_eq_left hu]
  exact (E.exists_preimage hu).choose_spec.2

/-- `η_ν` is the only solution: any preimage in the absolute disk equals it. -/
theorem eq_eta {u w : ℂ} (hu : ‖u‖ ≤ 1 / 12) (hw : ‖w‖ ≤ 1 / 6) (h : E.Xi w = u) :
    w = E.eta u :=
  E.injOn_Xi (by simpa using hw) (by simpa using E.eta_mem hu) (by rw [h, E.Xi_eta hu])

@[simp] theorem eta_zero : E.eta 0 = 0 :=
  (E.eq_eta (by norm_num) (by norm_num) (by simp)).symm

/-- Univalence in the form the paper states it, `‖Ξ_ν(w₁) - Ξ_ν(w₂)‖ ≥ ½‖w₁ - w₂‖`; the
constant `14/25` of `le_norm_Xi_sub_Xi` is sharper. -/
theorem half_norm_sub_le_norm_Xi_sub_Xi (hw₁ : ‖w₁‖ ≤ 1 / 6) (hw₂ : ‖w₂‖ ≤ 1 / 6) :
    1 / 2 * ‖w₁ - w₂‖ ≤ ‖E.Xi w₁ - E.Xi w₂‖ := by
  have h := E.le_norm_Xi_sub_Xi hw₁ hw₂
  have : (0 : ℝ) ≤ ‖w₁ - w₂‖ := norm_nonneg _
  nlinarith

/-- `η_ν` is `25/14`-Lipschitz on `‖u‖ ≤ 1/12`. -/
theorem norm_eta_sub_eta_le {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ ≤ 1 / 12) (hu₂ : ‖u₂‖ ≤ 1 / 12) :
    ‖E.eta u₁ - E.eta u₂‖ ≤ 25 / 14 * ‖u₁ - u₂‖ := by
  have h := E.le_norm_Xi_sub_Xi (E.eta_mem hu₁) (E.eta_mem hu₂)
  rw [E.Xi_eta hu₁, E.Xi_eta hu₂] at h
  linarith

/-! ## Comparison of two branches

`eq:inverse-comparison`.  Feeding `Ξ_ν(η_ν(u)) = u = Ξ_{ν'}(η_{ν'}(u))` into the lower Lipschitz
bound turns a uniform bound on `Ξ_ν - Ξ_{ν'}` over the absolute disk into a bound on
`η_ν - η_{ν'}`, with constant `25/14`.  The paper states the rounder `2`.
-/

/-- `eq:inverse-comparison`, at the constant `25/14` the estimates give. -/
theorem norm_eta_sub_eta_le_of_sup {S : ℝ}
    (hS : ∀ w : ℂ, ‖w‖ ≤ 1 / 6 → ‖E.Xi w - E'.Xi w‖ ≤ S) {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ‖E.eta u - E'.eta u‖ ≤ 25 / 14 * S := by
  have hE' := E'.eta_mem hu
  have h := E.le_norm_Xi_sub_Xi (E.eta_mem hu) hE'
  have hXi : E.Xi (E.eta u) = u := E.Xi_eta hu
  have hXi' : E'.Xi (E'.eta u) = u := E'.Xi_eta hu
  have hbound : ‖E.Xi (E.eta u) - E.Xi (E'.eta u)‖ ≤ S := by
    have heq : E.Xi (E.eta u) - E.Xi (E'.eta u) = -(E.Xi (E'.eta u) - E'.Xi (E'.eta u)) := by
      rw [hXi, hXi']; ring
    rw [heq, norm_neg]
    exact hS _ hE'
  linarith

/-- `eq:inverse-comparison` exactly as the paper prints it,
`‖η_ν(u) - η_{ν'}(u)‖ ≤ 2 sup_{‖w‖ ≤ 1/6} ‖Ξ_ν(w) - Ξ_{ν'}(w)‖`. -/
theorem norm_eta_sub_eta_le_two_mul {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ w : ℂ, ‖w‖ ≤ 1 / 6 → ‖E.Xi w - E'.Xi w‖ ≤ S) {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ‖E.eta u - E'.eta u‖ ≤ 2 * S := by
  have h := E.norm_eta_sub_eta_le_of_sup E' hS hu
  linarith

/-! ## Stability in the exponent

The arithmetic chain of `cor:W1-stability`, carried at the level of the exponent: a uniform
`δ`-bound on `L_μ - L_ν` over the absolute disk gives `‖Ξ_μ - Ξ_ν‖ ≤ δ/5` there, hence
`‖f_μ - f_ν‖ ≤ 2δ/5` on `‖u‖ ≤ 1/12`.  With `δ = W₁(μ,ν)/5` this is the corollary's `2/25`.
-/

/-- The reconstructed germ `f_μ = 1 - η_μ` of `eq:reconstruct-symbol`. -/
noncomputable def germ (u : ℂ) : ℂ := 1 - E.eta u

@[simp] theorem germ_zero : E.germ 0 = 1 := by simp [germ]

theorem norm_germ_sub_germ (u : ℂ) : ‖E.germ u - E'.germ u‖ = ‖E.eta u - E'.eta u‖ := by
  have : E.germ u - E'.germ u = -(E.eta u - E'.eta u) := by unfold germ; ring
  rw [this, norm_neg]

/-- The germ stays away from `0`: `‖f_ν(u)‖ ≥ 5/6` on `‖u‖ ≤ 1/12`. -/
theorem norm_germ_ge {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) : 5 / 6 ≤ ‖E.germ u‖ := by
  have h := E.eta_mem hu
  have h1 : ‖(1 : ℂ)‖ - ‖E.eta u‖ ≤ ‖1 - E.eta u‖ := norm_sub_norm_le _ _
  rw [norm_one] at h1
  simpa [germ] using by linarith

/-- Two exponents `δ`-close on the absolute disk have `δ/5`-close Kerov transforms there:
`‖w‖ · (6/5) · δ ≤ (1/6)(6/5)δ = δ/5`. -/
theorem norm_Xi_sub_Xi_le {δ : ℝ} (hδ : ∀ v : ℂ, ‖v‖ ≤ 1 / 6 → ‖E.L v - E'.L v‖ ≤ δ)
    (hw : ‖w‖ ≤ 1 / 6) : ‖E.Xi w - E'.Xi w‖ ≤ 1 / 5 * δ := by
  have hexp := norm_cexp_sub_cexp_le (E.norm_L_le w hw) (E'.norm_L_le w hw)
  have hd := hδ w hw
  have hrw : E.Xi w - E'.Xi w = w * (Complex.exp (E.L w) - Complex.exp (E'.L w)) := by
    unfold Xi; ring
  rw [hrw, norm_mul]
  have h0 : (0 : ℝ) ≤ ‖Complex.exp (E.L w) - Complex.exp (E'.L w)‖ := norm_nonneg _
  have := mul_le_mul_of_nonneg_right hw h0
  linarith

/-- `cor:W1-stability` at the level of the exponent: with `δ = W₁(μ,ν)/5` this reads
`sup_{‖u‖ ≤ 1/12} ‖f_μ(u) - f_ν(u)‖ ≤ (2/25) W₁(μ,ν)`. -/
theorem norm_germ_sub_germ_le {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ v : ℂ, ‖v‖ ≤ 1 / 6 → ‖E.L v - E'.L v‖ ≤ δ) {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ‖E.germ u - E'.germ u‖ ≤ 2 / 5 * δ := by
  rw [E.norm_germ_sub_germ E' u]
  have h := E.norm_eta_sub_eta_le_two_mul E' (S := 1 / 5 * δ) (by linarith)
    (fun v hv => E.norm_Xi_sub_Xi_le E' hδ hv) hu
  linarith

/-- The same chain at the sharp constant `25/14`: `(25/14)(1/5) = 5/14`, so
`sup ‖f_μ - f_ν‖ ≤ (1/14) W₁(μ,ν)`, against the paper's `2/25`. -/
theorem norm_germ_sub_germ_le_sharp {δ : ℝ}
    (hδ : ∀ v : ℂ, ‖v‖ ≤ 1 / 6 → ‖E.L v - E'.L v‖ ≤ δ) {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ‖E.germ u - E'.germ u‖ ≤ 5 / 14 * δ := by
  rw [E.norm_germ_sub_germ E' u]
  have h := E.norm_eta_sub_eta_le_of_sup E' (S := 1 / 5 * δ)
    (fun v hv => E.norm_Xi_sub_Xi_le E' hδ hv) hu
  linarith

end Exponent

/-! ## The exponent of a probability measure on `[0,1]`

`L_ν(w) = -∫ log(1 - wp) dν(p)`.  The two `Exponent` bounds come from `0 ≤ p ≤ 1` alone, which is
the integral form of `0 ≤ m_ℓ(ν) ≤ 1`.
-/

open MeasureTheory

/-- The integrand of `eq:Xi-mu`. -/
noncomputable def logKernel (w : ℂ) (p : ℝ) : ℂ := -Complex.log (1 - w * (p : ℂ))

/-- Its derivative in `w`. -/
noncomputable def dlogKernel (w : ℂ) (p : ℝ) : ℂ := (p : ℂ) / (1 - w * (p : ℂ))

theorem norm_mul_ofReal_le {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ‖w * (p : ℂ)‖ ≤ ‖w‖ := by
  have hnp : ‖((p : ℝ) : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg hp.1, hp.2]
  calc ‖w * (p : ℂ)‖ = ‖w‖ * ‖((p : ℝ) : ℂ)‖ := norm_mul _ _
    _ ≤ ‖w‖ * 1 := by gcongr
    _ = ‖w‖ := mul_one _

theorem le_norm_one_sub {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    1 - ‖w‖ ≤ ‖1 - w * (p : ℂ)‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖w * (p : ℂ)‖ ≤ ‖1 - w * (p : ℂ)‖ := norm_sub_norm_le _ _
  have h2 := norm_mul_ofReal_le (w := w) hp
  rw [norm_one] at h1
  linarith

theorem mem_slitPlane_one_sub {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    (1 - w * (p : ℂ)) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have h1 : (w * (p : ℂ)).re ≤ ‖w * (p : ℂ)‖ := Complex.re_le_norm _
  have h2 := norm_mul_ofReal_le (w := w) hp
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem norm_logKernel_le {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 1 / 6) :
    ‖logKernel w p‖ ≤ Real.log (6 / 5) := by
  have h2 : ‖w * (p : ℂ)‖ ≤ 1 / 6 := le_trans (norm_mul_ofReal_le hp) hw
  have h := norm_clog_one_sub_le (ζ := w * (p : ℂ)) (by linarith)
  have hmono : Real.log (5 / 6) ≤ Real.log (1 - ‖w * (p : ℂ)‖) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h65 : Real.log (6 / 5) = -Real.log (5 / 6) := by
    rw [← Real.log_inv]; norm_num
  rw [logKernel, norm_neg, h65]
  linarith

theorem norm_dlogKernel_le {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {c : ℝ} (hw : ‖w‖ ≤ c)
    (hc : c < 1) : ‖dlogKernel w p‖ ≤ (1 - c)⁻¹ := by
  have hd : 1 - c ≤ ‖1 - w * (p : ℂ)‖ := le_trans (by linarith) (le_norm_one_sub hp)
  have hnp : ‖((p : ℝ) : ℂ)‖ ≤ 1 := by simp [abs_of_nonneg hp.1, hp.2]
  rw [dlogKernel, norm_div]
  rw [div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

theorem hasDerivAt_logKernel {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    HasDerivAt (fun v : ℂ => logKernel v p) (dlogKernel w p) w := by
  have hinner : HasDerivAt (fun v : ℂ => 1 - v * (p : ℂ)) (-(p : ℂ)) w := by
    have h1 : HasDerivAt (fun v : ℂ => 1 - v * (p : ℂ)) (-(1 * (p : ℂ))) w :=
      ((hasDerivAt_id w).mul_const ((p : ℝ) : ℂ)).const_sub 1
    rw [show -((1 : ℂ) * (p : ℂ)) = -(p : ℂ) from by ring] at h1
    exact h1
  have h : HasDerivAt (fun v : ℂ => Complex.log (1 - v * (p : ℂ)))
      (-(p : ℂ) / (1 - w * (p : ℂ))) w := hinner.clog (mem_slitPlane_one_sub hp hw)
  have h2 := h.neg
  rw [show -(-(p : ℂ) / (1 - w * (p : ℂ))) = dlogKernel w p from by rw [dlogKernel]; ring] at h2
  exact h2

/-- The `p`-derivative of the integrand: `w / (1 - wp)`, of modulus at most `1/5` on the absolute
disk.  This is the Lipschitz constant `cor:W1-stability` feeds to Kantorovich–Rubinstein. -/
theorem hasDerivAt_logKernel_p {w : ℂ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    HasDerivAt (fun q : ℝ => logKernel w q) (w / (1 - w * (p : ℂ))) p := by
  have hinner : HasDerivAt (fun v : ℂ => 1 - w * v) (-w) (p : ℂ) := by
    have h1 : HasDerivAt (fun v : ℂ => 1 - w * v) (-(w * 1)) (p : ℂ) :=
      ((hasDerivAt_id ((p : ℝ) : ℂ)).const_mul w).const_sub 1
    rw [show -(w * 1) = -w from by ring] at h1
    exact h1
  have h : HasDerivAt (fun v : ℂ => Complex.log (1 - w * v)) (-w / (1 - w * (p : ℂ))) (p : ℂ) :=
    hinner.clog (mem_slitPlane_one_sub hp hw)
  have h2 := h.neg
  rw [show -(-w / (1 - w * (p : ℂ))) = w / (1 - w * (p : ℂ)) from by ring] at h2
  exact h2.comp_ofReal

theorem norm_logKernel_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : ‖logKernel w p - logKernel w q‖ ≤ 1 / 5 * |p - q| := by
  have hw1 : ‖w‖ < 1 := by linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => logKernel w r) (f' := fun r : ℝ => w / (1 - w * (r : ℂ)))
    (C := 1 / 5) (s := Icc (0 : ℝ) 1)
    (fun r hr => (hasDerivAt_logKernel_p hr hw1).hasDerivWithinAt)
    (fun r hr => by
      have hd : (5 : ℝ) / 6 ≤ ‖1 - w * (r : ℂ)‖ := le_trans (by linarith) (le_norm_one_sub hr)
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith)
    (convex_Icc 0 1) hq hp
  simpa [Real.norm_eq_abs] using key

/-- The exponent `L_ν` of `eq:Xi-mu`. -/
noncomputable def logExp (ν : Measure ℝ) (w : ℂ) : ℂ := ∫ p, logKernel w p ∂ν

/-- Its derivative on the absolute disk. -/
noncomputable def dlogExp (ν : Measure ℝ) (w : ℂ) : ℂ := ∫ p, dlogKernel w p ∂ν

theorem aestronglyMeasurable_logKernel (ν : Measure ℝ) (w : ℂ) :
    AEStronglyMeasurable (logKernel w) ν := by
  have hc : Continuous fun p : ℝ => 1 - w * (p : ℂ) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  exact ((Complex.measurable_log.comp hc.measurable).neg).aestronglyMeasurable

theorem aestronglyMeasurable_dlogKernel (ν : Measure ℝ) (w : ℂ) :
    AEStronglyMeasurable (dlogKernel w) ν := by
  have hc : Continuous fun p : ℝ => 1 - w * (p : ℂ) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  exact (Complex.measurable_ofReal.div hc.measurable).aestronglyMeasurable

theorem integrable_logKernel {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) :
    Integrable (logKernel w) ν :=
  ⟨aestronglyMeasurable_logKernel ν w,
    HasFiniteIntegral.of_bounded (C := Real.log (6 / 5))
      (hν.mono fun _ hp => norm_logKernel_le hp hw)⟩

theorem norm_logExp_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) :
    ‖logExp ν w‖ ≤ Real.log (6 / 5) := by
  simpa [logExp] using
    norm_integral_le_of_norm_le_const (μ := ν) (hν.mono fun _ hp => norm_logKernel_le hp hw)

theorem norm_dlogExp_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) :
    ‖dlogExp ν w‖ ≤ 6 / 5 := by
  have h : ∀ᵐ p ∂ν, ‖dlogKernel w p‖ ≤ 6 / 5 := by
    filter_upwards [hν] with p hp
    calc ‖dlogKernel w p‖ ≤ ((1 : ℝ) - 1 / 6)⁻¹ :=
          norm_dlogKernel_le hp hw (by norm_num)
      _ = 6 / 5 := by norm_num
  simpa [dlogExp] using norm_integral_le_of_norm_le_const (μ := ν) h

theorem hasDerivAt_logExp {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1 / 6) :
    HasDerivAt (logExp ν) (dlogExp ν w₀) w₀ := by
  have hs : Metric.ball (0 : ℂ) (1 / 5) ∈ nhds w₀ :=
    isOpen_ball.mem_nhds (by simp only [mem_ball, dist_zero_right]; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v : ℂ => logKernel v) (F' := fun v : ℂ => dlogKernel v)
    (bound := fun _ : ℝ => (5 : ℝ) / 4) hs
    (Filter.Eventually.of_forall fun v => aestronglyMeasurable_logKernel ν v)
    (integrable_logKernel hν hw₀) (aestronglyMeasurable_dlogKernel ν w₀) ?_
    (integrable_const _) ?_).2
  · filter_upwards [hν] with p hp
    intro v hv
    have hv5 : ‖v‖ ≤ 1 / 5 := le_of_lt (by simpa [dist_zero_right] using hv)
    calc ‖dlogKernel v p‖ ≤ ((1 : ℝ) - 1 / 5)⁻¹ :=
          norm_dlogKernel_le hp hv5 (by norm_num)
      _ = 5 / 4 := by norm_num
  · filter_upwards [hν] with p hp
    intro v hv
    have : ‖v‖ < 1 := lt_trans (by simpa [dist_zero_right] using hv) (by norm_num)
    exact hasDerivAt_logKernel hp this

/-- The exponent of a probability measure on `[0,1]`, packaged as an `Exponent`. -/
noncomputable def momentExponent (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) : Exponent where
  L := logExp ν
  dL := dlogExp ν
  hasDerivAt_L _ hw := hasDerivAt_logExp hν hw
  norm_L_le _ hw := norm_logExp_le hν hw
  norm_dL_le _ hw := norm_dlogExp_le hν hw

/-! ## The Kantorovich--Rubinstein distance

Mathlib carries no Wasserstein distance and no Kantorovich--Rubinstein duality theorem, only
`levyProkhorovDist`.  `W1` is therefore *defined* here by the dual formula: the supremum of
`∫ f dμ - ∫ f dν` over globally `1`-Lipschitz `f` normalized by `f 0 = 0`.  The paper uses `W₁`
only through that side of the duality, so the definition is faithful to its use; its equality
with the transport-cost definition is classical and is not proved here.
-/

/-- The test class of the dual formula: globally `1`-Lipschitz functions vanishing at `0`.  The
normalization does not change any difference of integrals, and it makes the supremum finite. -/
def testFunctions : Set (ℝ → ℝ) := {f | LipschitzWith 1 f ∧ f 0 = 0}

/-- `W₁(μ, ν)` in dual (Kantorovich--Rubinstein) form. -/
noncomputable def W1 (μ ν : Measure ℝ) : ℝ :=
  sSup ((fun f : ℝ → ℝ => (∫ p, f p ∂μ) - ∫ p, f p ∂ν) '' testFunctions)

/-- A test function is bounded by `1` on `[0,1]`, so its integral against a probability measure
carried by `[0,1]` is bounded by `1`. -/
theorem abs_integral_le_one_of_mem_testFunctions {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ p ∂ρ, p ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : f ∈ testFunctions) :
    |∫ p, f p ∂ρ| ≤ 1 := by
  have hb : ∀ᵐ p ∂ρ, ‖f p‖ ≤ 1 := by
    filter_upwards [hρ] with p hp
    have hd := hf.1.dist_le_mul p 0
    rw [Real.dist_eq, Real.dist_eq, hf.2, sub_zero, sub_zero] at hd
    have h2 : |f p| ≤ |p| := by simpa using hd
    have hp1 : |p| ≤ 1 := by rw [abs_of_nonneg hp.1]; exact hp.2
    rw [Real.norm_eq_abs]
    linarith
  have h := norm_integral_le_of_norm_le_const (μ := ρ) hb
  rw [Real.norm_eq_abs] at h
  simpa using h

theorem bddAbove_dualSet {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    BddAbove ((fun f : ℝ → ℝ => (∫ p, f p ∂μ) - ∫ p, f p ∂ν) '' testFunctions) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have h1 := abs_le.1 (abs_integral_le_one_of_mem_testFunctions hμ hf)
  have h2 := abs_le.1 (abs_integral_le_one_of_mem_testFunctions hν hf)
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- The defining inequality of the dual formula: every test function bounds `W₁` from below. -/
theorem le_W1 {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : f ∈ testFunctions) :
    (∫ p, f p ∂μ) - (∫ p, f p ∂ν) ≤ W1 μ ν :=
  le_csSup (bddAbove_dualSet hμ hν) ⟨f, hf, rfl⟩

theorem W1_nonneg {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) : 0 ≤ W1 μ ν := by
  have h0 : (fun _ : ℝ => (0 : ℝ)) ∈ testFunctions :=
    ⟨LipschitzWith.of_dist_le_mul fun x y => by simp, rfl⟩
  simpa using le_W1 hμ hν h0

/-- Truncation to `[0,1]`.  The dual formula quantifies over *globally* Lipschitz functions,
while the paper's integrand is Lipschitz only on `[0,1]`; precomposing with `clamp` extends it
without changing either integral, since both measures give `[0,1]` full mass. -/
noncomputable def clamp (p : ℝ) : ℝ := max 0 (min 1 p)

theorem lipschitzWith_clamp : LipschitzWith 1 clamp :=
  (LipschitzWith.id.const_min 1).const_max 0

theorem clamp_mem (p : ℝ) : clamp p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_eq_self {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : clamp p = p := by
  rw [clamp, min_eq_right hp.2, max_eq_right hp.1]

@[simp] theorem clamp_zero : clamp 0 = 0 := by simp [clamp]

/-- The rotated real part of the logarithmic kernel integrates to the rotated real part of the
exponent: `clamp` is invisible to a measure carried by `[0,1]`, and `Complex.reCLM` commutes
with the Bochner integral. -/
theorem integral_logKernel_clamp_re {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ p ∂ρ, p ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) (α : ℂ) :
    (∫ p, (5 : ℝ) * (α * logKernel w (clamp p)).re ∂ρ) = 5 * (α * logExp ρ w).re := by
  have hae : ∀ᵐ p ∂ρ, (5 : ℝ) * (α * logKernel w (clamp p)).re
      = 5 * (α * logKernel w p).re := by
    filter_upwards [hρ] with p hp
    rw [clamp_eq_self hp]
  have hint : Integrable (fun p : ℝ => α * logKernel w p) ρ :=
    (integrable_logKernel hρ hw).const_mul α
  have h2 : (∫ p, α * logKernel w p ∂ρ) = α * logExp ρ w := by
    rw [logExp, integral_const_mul]
  rw [integral_congr_ae hae, integral_const_mul]
  congr 1
  calc (∫ p, (α * logKernel w p).re ∂ρ)
      = ∫ p, Complex.reCLM (α * logKernel w p) ∂ρ := by simp only [Complex.reCLM_apply]
    _ = Complex.reCLM (∫ p, α * logKernel w p ∂ρ) := Complex.reCLM.integral_comp_comm hint
    _ = (α * logExp ρ w).re := by rw [Complex.reCLM_apply, h2]

/-- Kantorovich--Rubinstein applied to the exponent: `‖L_μ(w) - L_ν(w)‖ ≤ (1/5) W₁(μ,ν)` on
`‖w‖ ≤ 1/6`.  The rotation `α = ‖D‖ / D` turns the complex difference into a real one, and the
test function is `5` times the rotated real part of the kernel, which `norm_logKernel_sub_le`
makes `1`-Lipschitz. -/
theorem norm_logExp_sub_logExp_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) :
    ‖logExp μ w - logExp ν w‖ ≤ 1 / 5 * W1 μ ν := by
  rcases eq_or_ne (logExp μ w - logExp ν w) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact mul_nonneg (by norm_num) (W1_nonneg hμ hν)
  set D : ℂ := logExp μ w - logExp ν w with hD
  set α : ℂ := (‖D‖ : ℂ) / D with hα
  have hDne : ‖D‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hαD : α * D = (‖D‖ : ℂ) := by
    rw [hα, div_mul_eq_mul_div, mul_div_assoc, div_self h0, mul_one]
  have hαnorm : ‖α‖ = 1 := by
    rw [hα, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg D)]
    exact div_self hDne
  have hglip : LipschitzWith 1 (fun p : ℝ => (5 : ℝ) * (α * logKernel w (clamp p)).re) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e1 : (5 : ℝ) * (α * logKernel w (clamp x)).re - 5 * (α * logKernel w (clamp y)).re
        = 5 * (α * (logKernel w (clamp x) - logKernel w (clamp y))).re := by
      rw [mul_sub, Complex.sub_re]; ring
    have e2 : |(α * (logKernel w (clamp x) - logKernel w (clamp y))).re|
        ≤ ‖logKernel w (clamp x) - logKernel w (clamp y)‖ := by
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [norm_mul, hαnorm, one_mul]
    have e3 : ‖logKernel w (clamp x) - logKernel w (clamp y)‖ ≤ 1 / 5 * |clamp x - clamp y| :=
      norm_logKernel_sub_le hw (clamp_mem x) (clamp_mem y)
    have e4 : |clamp x - clamp y| ≤ |x - y| := by
      have h := lipschitzWith_clamp.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at h
      simpa using h
    have key : |(5 : ℝ) * (α * logKernel w (clamp x)).re
        - 5 * (α * logKernel w (clamp y)).re| ≤ |x - y| := by
      rw [e1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      linarith
    simpa [Real.dist_eq] using key
  have hg0 : (fun p : ℝ => (5 : ℝ) * (α * logKernel w (clamp p)).re) 0 = 0 := by
    simp [logKernel]
  have hle := le_W1 hμ hν ⟨hglip, hg0⟩
  rw [integral_logKernel_clamp_re hμ hw α, integral_logKernel_clamp_re hν hw α] at hle
  have hkey : (α * logExp μ w).re - (α * logExp ν w).re = ‖D‖ := by
    have h1 : α * logExp μ w - α * logExp ν w = (‖D‖ : ℂ) := by
      rw [← mul_sub, ← hD, hαD]
    have h2 := congrArg Complex.re h1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    exact h2
  linarith

/-- `cor:W1-stability`, in the paper's constant.  The germ of a probability measure on `[0,1]`
moves at most `(2/25) W₁` on the absolute disk `‖u‖ ≤ 1/12`. -/
theorem norm_germ_sub_germ_le_W1 {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ‖(momentExponent μ hμ).germ u - (momentExponent ν hν).germ u‖ ≤ 2 / 25 * W1 μ ν := by
  have hδ0 : (0 : ℝ) ≤ 1 / 5 * W1 μ ν := mul_nonneg (by norm_num) (W1_nonneg hμ hν)
  have hδ : ∀ v : ℂ, ‖v‖ ≤ 1 / 6 →
      ‖(momentExponent μ hμ).L v - (momentExponent ν hν).L v‖ ≤ 1 / 5 * W1 μ ν :=
    fun v hv => norm_logExp_sub_logExp_le hμ hν hv
  have h := Exponent.norm_germ_sub_germ_le (momentExponent μ hμ) (momentExponent ν hν) hδ0 hδ hu
  linarith

/-- The same bound with the sharp constant `1/14` in place of the paper's `2/25`, from the sharp
form of `eq:inverse-comparison`. -/
theorem norm_germ_sub_germ_le_W1_sharp {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 1 / 12) :
    ‖(momentExponent μ hμ).germ u - (momentExponent ν hν).germ u‖ ≤ 1 / 14 * W1 μ ν := by
  have hδ : ∀ v : ℂ, ‖v‖ ≤ 1 / 6 →
      ‖(momentExponent μ hμ).L v - (momentExponent ν hν).L v‖ ≤ 1 / 5 * W1 μ ν :=
    fun v hv => norm_logExp_sub_logExp_le hμ hν hv
  have h :=
    Exponent.norm_germ_sub_germ_le_sharp (momentExponent μ hμ) (momentExponent ν hν) hδ hu
  linarith

/-! ## The quantitative implication (1) ⟹ (3)

`cor:topological-embedding` states three equivalent conditions.  What closes here is the
quantitative form of (1) ⟹ (3): convergence in `W₁` forces uniform convergence of the germs on
the absolute disk.  The bridge from the corollary's hypothesis — weak convergence of probability
measures on `[0,1]` — to `W₁ → 0` is the missing statement, as is every implication out of (3)
and the parameter-measure leg (2).
-/

/-- `W₁(μ_i, ν) → 0` forces `f_{μ_i} → f_ν` uniformly on `‖u‖ ≤ 1/12`. -/
theorem tendstoUniformlyOn_germ_of_tendsto_W1 {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ}
    {ν : Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]
    (hμ : ∀ i, ∀ᵐ p ∂(μ i), p ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1)
    (hW : Filter.Tendsto (fun i => W1 (μ i) ν) l (nhds 0)) :
    TendstoUniformlyOn (fun i u => (momentExponent (μ i) (hμ i)).germ u)
      (fun u => (momentExponent ν hν).germ u) l (closedBall (0 : ℂ) (1 / 12)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpos : (0 : ℝ) < 25 * ε / 2 := by positivity
  filter_upwards [hW.eventually (gt_mem_nhds hpos)] with i hi u hu
  rw [mem_closedBall_zero_iff] at hu
  have hb := norm_germ_sub_germ_le_W1 (hμ i) hν hu
  have hW0 : 0 ≤ W1 (μ i) ν := W1_nonneg (hμ i) hν
  rw [dist_eq_norm, norm_sub_rev]
  linarith

end EdreiRecon
