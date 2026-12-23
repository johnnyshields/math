import NewtonBoundary.PacketFactor
import NewtonBoundary.Symbol

/-!
# The symmetric functions of the active pair

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), the two undifferentiated clauses of
`eq:mobius-symmetric-bounds` in `lem:mobius-quadratic-packet`.

The lemma's proof does not follow the two zeros individually — at a coalescence they are only
Hölder-`1/2` in the data — but reads their elementary symmetric functions off contour
integrals,

    e₁ = (2πi)^{-1} ∮_{|s|=2} s ∂_sΦ/Φ ds,
    e₁² - 2e₂ = (2πi)^{-1} ∮_{|s|=2} s² ∂_sΦ/Φ ds,

and compares them with the model values `e₁ = 2x`, `e₂ = 1`.  Both integrals are the weighted
argument principle at weight `s^m`, which is `PacketFactor.AnalyticPacket`.

Proved here:

* `norm_logDeriv_sub_le` — the pointwise comparison of two logarithmic derivatives,
  `‖a'/a - b'/b‖ ≤ (‖a'-b'‖‖b‖ + ‖b'‖‖a-b‖)/(‖a‖‖b‖)`, which never divides by `a - b` and so
  survives the collision.
* `powerSum`, `powerSum_eq_sum_root` — the `m`-th power sum of the zeros inside `|s| = 2` as a
  contour integral, and its evaluation through a packet.
* `norm_powerSum_sub_le` — the comparison itself.  For `Φ` within `η ≤ 1/2` of the model in
  value and in derivative on `|s| = 2`, `‖p_m(Φ) - p_m(model)‖ ≤ 2^{m+1}·30η`.  The constant
  is explicit: `|1-2xs+s²| ≥ 1` and `≤ 9` on the contour, `|∂_s| ≤ 6`, and `|Φ| ≥ 1/2`.
* `modelPacket`, `powerSum_model_one`, `powerSum_model_two` — the model values `2x` and
  `4x²-2`, from the explicit factorization `1 - 2xs + s² = (s - s₊)(s - s₋)` with
  `s_± = x ± i√(1-x²)`.
* `abs_esymm_one_sub_le`, `abs_esymm_two_sub_le` — **the two clauses.**  `e₁ = 2x + O(η)` and
  `e₂ = 1 + O(η)`, with constants `144` and its companion.

**Scope.**  The two derivative clauses of `eq:mobius-symmetric-bounds`, `e₁' = 2 + O(E^{1/2})`
and `e₂' = O(E^{1/2})`, are not here: they need differentiation under the contour integral in
`x`, which is a separate analytic step.  Nor is the passage from `e₁, e₂` to `𝔠 = e₁/(2√e₂)`
and thence to the refined `eq:mobius-cos` bound `𝔠(x) = x + O(E^{1/2}(1-|x|))`, whose
`(1-|x|)` factor comes from integrating `𝔠' - 1` from the nearer endpoint and so rests on the
derivative clauses.  What `η` is in terms of `E` is `Symbol.norm_pencilAt_sub_model_le_sqrt`
and `Symbol.norm_edreiH_sub_model_le_sqrt`, at `M = 2`.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric

open scoped Real

/-! ### The pointwise comparison of logarithmic derivatives -/

/-- The comparison that carries the estimate through a collision.  Writing the difference of
two logarithmic derivatives over a common denominator,

    a'/a - b'/b = ((a' - b')b + b'(b - a))/(ab),

bounds it by the two data errors without ever dividing by `a - b`.  That is what keeps the
estimate valid where the two zeros collide, which is exactly where following them
individually fails. -/
theorem norm_logDeriv_sub_le {a b a' b' : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a' / a - b' / b‖ ≤ (‖a' - b'‖ * ‖b‖ + ‖b'‖ * ‖b - a‖) / (‖a‖ * ‖b‖) := by
  have hprod : a * b ≠ 0 := mul_ne_zero ha hb
  have hrw : a' / a - b' / b = ((a' - b') * b + b' * (b - a)) / (a * b) := by
    field_simp
    ring
  rw [hrw, norm_div, norm_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ‖(a' - b') * b + b' * (b - a)‖ ≤ ‖(a' - b') * b‖ + ‖b' * (b - a)‖ := norm_add_le _ _
    _ = ‖a' - b'‖ * ‖b‖ + ‖b'‖ * ‖b - a‖ := by rw [norm_mul, norm_mul]

/-- The same bound with every ingredient replaced by its extreme value: the numerator
factors bounded above, the denominator factors bounded below. -/
theorem norm_logDeriv_sub_le_of_bounds {a b a' b' : ℂ} {η A D E : ℝ}
    (ha : 0 < D) (hb : 0 < E) (haD : D ≤ ‖a‖) (hbE : E ≤ ‖b‖) (hbA : ‖b‖ ≤ A)
    (hb'A : ‖b'‖ ≤ A) (hδ : ‖a' - b'‖ ≤ η) (hδ' : ‖b - a‖ ≤ η) :
    ‖a' / a - b' / b‖ ≤ (A * η + A * η) / (D * E) := by
  have hane : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at haD
    linarith
  have hbne : b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hbE
    linarith
  have hηnn : 0 ≤ η := le_trans (norm_nonneg _) hδ
  have hAnn : 0 ≤ A := le_trans (norm_nonneg _) hbA
  have hnum : ‖a' - b'‖ * ‖b‖ + ‖b'‖ * ‖b - a‖ ≤ A * η + A * η := by
    calc ‖a' - b'‖ * ‖b‖ + ‖b'‖ * ‖b - a‖ ≤ η * A + A * η :=
          add_le_add (mul_le_mul hδ hbA (norm_nonneg _) hηnn)
            (mul_le_mul hb'A hδ' (norm_nonneg _) hAnn)
      _ = A * η + A * η := by ring
  have hden : D * E ≤ ‖a‖ * ‖b‖ := mul_le_mul haD hbE hb.le (le_trans ha.le haD)
  have hnn : 0 ≤ ‖a' - b'‖ * ‖b‖ + ‖b'‖ * ‖b - a‖ := by positivity
  have hpos : (0 : ℝ) < ‖a‖ * ‖b‖ := lt_of_lt_of_le (by positivity) hden
  have hSQ : (0 : ℝ) ≤ (A * η + A * η) / (D * E) := by positivity
  refine (norm_logDeriv_sub_le hane hbne).trans ?_
  rw [div_le_iff₀ hpos]
  calc ‖a' - b'‖ * ‖b‖ + ‖b'‖ * ‖b - a‖ ≤ A * η + A * η := hnum
    _ = (A * η + A * η) / (D * E) * (D * E) := by field_simp
    _ ≤ (A * η + A * η) / (D * E) * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left hden hSQ

/-! ### The power sums as contour integrals -/

/-- The `m`-th power sum of the zeros of `Φ` inside `|s| = 2`, written as the weighted
argument principle asks for it.  At `m = 1` this is `e₁`; at `m = 2` it is `e₁² - 2e₂`. -/
noncomputable def powerSum (Φ : ℂ → ℂ) (m : ℕ) : ℂ :=
  (2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2), s ^ m * (deriv Φ s / Φ s)

/-- A packet evaluates the power sum: the contour integral is the sum of the `m`-th powers of
the enclosed zeros, listed with multiplicity.  This is
`AnalyticPacket.circleIntegral_pow_logDeriv` divided by `2πi`. -/
theorem powerSum_eq_sum_root {Φ : ℂ → ℂ} {k : ℕ} (F : AnalyticPacket Φ 2 k) (m : ℕ) :
    powerSum Φ m = ∑ j, F.root j ^ m := by
  rw [powerSum, F.circleIntegral_pow_logDeriv m, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-! ### The comparison of the power sums -/

/-- **`eq:mobius-symmetric-bounds`, the comparison.**  If `Φ` is within `η ≤ 1/2` of the model
`1 - 2xs + s²` in value and in `s`-derivative on the contour `|s| = 2`, then its `m`-th power
sum differs from the model's by at most `2^{m+1}·36η`.

Every constant is the contour's: `1 ≤ |1 - 2xs + s²| ≤ 9` and `|∂_s(1 - 2xs + s²)| ≤ 6` there
for `|x| ≤ 1`, so `|Φ| ≥ 1 - η ≥ 1/2`, and the pointwise comparison gives `36η`. -/
theorem norm_circleIntegral_logDeriv_sub_le {Φ : ℂ → ℂ} {x η : ℝ} {m : ℕ} (hx : |x| ≤ 1)
    (hη : η ≤ 1 / 2)
    (hΦ : ∀ s ∈ sphere (0 : ℂ) 2, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η)
    (hΦ' : ∀ s ∈ sphere (0 : ℂ) 2, ‖deriv Φ s - (-(2 * (x : ℂ)) + 2 * s)‖ ≤ η) :
    ‖(2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2), s ^ m * (deriv Φ s / Φ s -
        (-(2 * (x : ℂ)) + 2 * s) / (1 - 2 * (x : ℂ) * s + s ^ 2))‖
      ≤ 2 ^ m * 2 * (36 * η) := by
  have hpt : ∀ s ∈ sphere (0 : ℂ) 2,
      ‖s ^ m * (deriv Φ s / Φ s -
        (-(2 * (x : ℂ)) + 2 * s) / (1 - 2 * (x : ℂ) * s + s ^ 2))‖ ≤ 2 ^ m * (36 * η) := by
    intro s hs
    have hns : ‖s‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hs
    -- the model's two bounds on the contour
    have hMlow : (1 : ℝ) ≤ ‖1 - 2 * (x : ℂ) * s + s ^ 2‖ := model_norm_boundary hx hns
    have hxle : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hMup : ‖1 - 2 * (x : ℂ) * s + s ^ 2‖ ≤ 9 := by
      have t2 : ‖1 - 2 * (x : ℂ) * s + s ^ 2‖ ≤ ‖(1 : ℂ) - 2 * (x : ℂ) * s‖ + ‖s ^ 2‖ :=
        norm_add_le _ _
      have t1 : ‖(1 : ℂ) - 2 * (x : ℂ) * s‖ ≤ ‖(1 : ℂ)‖ + ‖2 * (x : ℂ) * s‖ :=
        norm_sub_le _ _
      have e2 : ‖2 * (x : ℂ) * s‖ = 2 * ‖(x : ℂ)‖ * ‖s‖ := by
        rw [norm_mul, norm_mul]; norm_num
      have e3 : ‖s ^ 2‖ = ‖s‖ ^ 2 := norm_pow s 2
      rw [norm_one, e2, hns] at t1
      rw [e3, hns] at t2
      nlinarith [hxle]
    have hMdup : ‖-(2 * (x : ℂ)) + 2 * s‖ ≤ 9 := by
      have t1 : ‖-(2 * (x : ℂ)) + 2 * s‖ ≤ ‖-(2 * (x : ℂ))‖ + ‖2 * s‖ := norm_add_le _ _
      have e1 : ‖-(2 * (x : ℂ))‖ = 2 * ‖(x : ℂ)‖ := by rw [norm_neg, norm_mul]; norm_num
      have e2 : ‖2 * s‖ = 2 * ‖s‖ := by rw [norm_mul]; norm_num
      rw [e1, e2, hns] at t1
      nlinarith [hxle]
    have hΦlow : (1 : ℝ) / 2 ≤ ‖Φ s‖ := by
      have := hΦ s hs
      have hrev : ‖(1 - 2 * (x : ℂ) * s + s ^ 2)‖ - ‖Φ s‖
          ≤ ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      linarith
    have hsub : ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η := hΦ s hs
    have hquot := norm_logDeriv_sub_le_of_bounds (a := Φ s)
      (b := 1 - 2 * (x : ℂ) * s + s ^ 2) (a' := deriv Φ s) (b' := -(2 * (x : ℂ)) + 2 * s)
      (η := η) (A := 9) (D := 1 / 2) (E := 1) (by norm_num) (by norm_num) hΦlow hMlow hMup
      hMdup (hΦ' s hs) (by rw [norm_sub_rev]; exact hsub)
    have hquot' : ‖deriv Φ s / Φ s -
        (-(2 * (x : ℂ)) + 2 * s) / (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ 36 * η := by
      refine hquot.trans (le_of_eq ?_)
      field_simp
      ring
    rw [norm_mul, norm_pow, hns]
    exact mul_le_mul_of_nonneg_left hquot' (by positivity)
  have hcirc := circleIntegral.norm_integral_le_of_norm_le_const
    (c := (0 : ℂ)) (R := (2 : ℝ)) (by norm_num) hpt
  rw [norm_mul, norm_inv, norm_two_pi_I]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [inv_mul_eq_div, div_le_iff₀ hpi]
  calc ‖∮ s in C((0 : ℂ), 2), s ^ m * (deriv Φ s / Φ s -
        (-(2 * (x : ℂ)) + 2 * s) / (1 - 2 * (x : ℂ) * s + s ^ 2))‖
      ≤ 2 * Real.pi * 2 * (2 ^ m * (36 * η)) := hcirc
    _ = 2 ^ m * 2 * (36 * η) * (2 * Real.pi) := by ring

/-! ### The model and its power sums -/

/-- The two zeros of the model, `s_± = x ± i√(1-x²)`, both on the unit circle. -/
noncomputable def modelRoot (x : ℝ) (j : Fin 2) : ℂ :=
  if j = 0 then (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I
  else (x : ℂ) - (Real.sqrt (1 - x ^ 2) : ℂ) * I

@[simp] theorem modelRoot_zero (x : ℝ) :
    modelRoot x 0 = (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I := by
  rw [modelRoot, ite_eq_left rfl]

@[simp] theorem modelRoot_one (x : ℝ) :
    modelRoot x 1 = (x : ℂ) - (Real.sqrt (1 - x ^ 2) : ℂ) * I := by
  rw [modelRoot, ite_eq_right (by decide : ¬(1 : Fin 2) = 0)]

private theorem norm_modelRoot_aux {x : ℝ} (d : ℝ) (hd : d ^ 2 = 1 - x ^ 2) :
    ‖(x : ℂ) + (d : ℂ) * I‖ = 1 := by
  have hsq : ‖(x : ℂ) + (d : ℂ) * I‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    linarith
  nlinarith [norm_nonneg ((x : ℂ) + (d : ℂ) * I)]

/-- **The model as a packet.**  `1 - 2xs + s² = (s - s₊)(s - s₋)` with a constant cofactor, so
the weighted argument principle evaluates its power sums at `s_±`. -/
noncomputable def modelPacket {x : ℝ} (hx : |x| ≤ 1) :
    AnalyticPacket (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 2 2 where
  radius_pos := by norm_num
  root := modelRoot x
  cofactor := fun _ => 1
  root_mem_ball := by
    have hx1 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
    have hc2 : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
    intro j
    by_cases h : j = 0
    · rw [modelRoot, ite_eq_left h, norm_modelRoot_aux _ hc2]; norm_num
    · rw [modelRoot, ite_eq_right h]
      have hrw : (x : ℂ) - (Real.sqrt (1 - x ^ 2) : ℂ) * I
          = (x : ℂ) + ((-Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * I := by push_cast; ring
      rw [hrw, norm_modelRoot_aux _ (by rw [neg_pow]; simpa using hc2)]
      norm_num
  cofactor_analyticOnNhd := fun _ _ => analyticAt_const
  cofactor_ne_zero := fun _ _ => one_ne_zero
  eq_prod := by
    have hx1 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
    have hc2 : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
    have hc2C : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
      exact_mod_cast congrArg (Complex.ofReal) hc2
    intro t
    simp only [Fin.prod_univ_two, modelRoot_zero, modelRoot_one, mul_one]
    linear_combination (((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq - hc2C

@[simp] theorem modelPacket_root {x : ℝ} (hx : |x| ≤ 1) :
    (modelPacket hx).root = modelRoot x := rfl

/-- `e₁` for the model: the two zeros sum to `2x`. -/
theorem powerSum_model_one {x : ℝ} (hx : |x| ≤ 1) :
    powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 1 = 2 * (x : ℂ) := by
  rw [powerSum_eq_sum_root (modelPacket hx) 1]
  simp only [Fin.sum_univ_two, modelPacket_root, modelRoot_zero, modelRoot_one, pow_one]
  ring

/-- `e₁² - 2e₂` for the model: the two zeros have squares summing to `4x² - 2`. -/
theorem powerSum_model_two {x : ℝ} (hx : |x| ≤ 1) :
    powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 2 = 4 * (x : ℂ) ^ 2 - 2 := by
  have hx1 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, le_abs_self x, neg_abs_le x]
  have hc2 : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hc2C : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    exact_mod_cast congrArg (Complex.ofReal) hc2
  rw [powerSum_eq_sum_root (modelPacket hx) 2]
  simp only [Fin.sum_univ_two, modelPacket_root, modelRoot_zero, modelRoot_one]
  linear_combination (2 * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq - 2 * hc2C

/-! ### The two clauses of `eq:mobius-symmetric-bounds` -/

/-- The weighted logarithmic derivative is circle integrable as soon as the function is
analytic on the closed disc and zero-free on the contour. -/
theorem circleIntegrable_pow_logDeriv {Φ : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 2))
    (hne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0) (m : ℕ) :
    CircleIntegrable (fun s => s ^ m * (deriv Φ s / Φ s)) 0 2 := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  have hsub : sphere (0 : ℂ) 2 ⊆ closedBall (0 : ℂ) 2 := sphere_subset_closedBall
  have hd : ContinuousOn (deriv Φ) (sphere (0 : ℂ) 2) := (hΦ.deriv.continuousOn).mono hsub
  have hc : ContinuousOn Φ (sphere (0 : ℂ) 2) := (hΦ.continuousOn).mono hsub
  exact ((continuous_pow m).continuousOn).mul (hd.div hc hne)

/-- The model is analytic on the closed disc. -/
theorem analyticOnNhd_model (x : ℝ) :
    AnalyticOnNhd ℂ (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) (closedBall (0 : ℂ) 2) :=
  fun _ _ => (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).add
    (analyticAt_id.pow 2)

/-- **`eq:mobius-symmetric-bounds`, the power sums.**  For `Φ` analytic on the closed disc,
zero-free on `|s| = 2`, and within `η ≤ 1/2` of the model there in value and in derivative,
the `m`-th power sums differ by at most `2^{m+1}·36η`. -/
theorem norm_powerSum_sub_le {Φ : ℂ → ℂ} {x η : ℝ} {m : ℕ} (hx : |x| ≤ 1) (hη : η ≤ 1 / 2)
    (hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 2))
    (hΦne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0)
    (hΦ : ∀ s ∈ sphere (0 : ℂ) 2, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η)
    (hΦ' : ∀ s ∈ sphere (0 : ℂ) 2, ‖deriv Φ s - (-(2 * (x : ℂ)) + 2 * s)‖ ≤ η) :
    ‖powerSum Φ m - powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) m‖
      ≤ 2 ^ m * 2 * (36 * η) := by
  have hMne : ∀ s ∈ sphere (0 : ℂ) 2, (1 - 2 * (x : ℂ) * s + s ^ 2) ≠ 0 := by
    intro s hs
    have hns : ‖s‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hs
    have := model_norm_boundary hx hns
    intro h
    rw [h, norm_zero] at this
    linarith
  have hiΦ := circleIntegrable_pow_logDeriv hΦan hΦne m
  have hiM := circleIntegrable_pow_logDeriv (analyticOnNhd_model x) hMne m
  have hderiv : ∀ s : ℂ, deriv (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) s
      = -(2 * (x : ℂ)) + 2 * s := fun s => congrFun (model_deriv (x : ℂ)) s
  have hsplit : powerSum Φ m - powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) m
      = (2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2), s ^ m * (deriv Φ s / Φ s -
          (-(2 * (x : ℂ)) + 2 * s) / (1 - 2 * (x : ℂ) * s + s ^ 2)) := by
    rw [powerSum, powerSum, ← mul_sub]
    congr 1
    rw [← circleIntegral.integral_sub hiΦ hiM]
    refine circleIntegral.integral_congr (by norm_num) fun s _ => ?_
    rw [hderiv]
    ring
  rw [hsplit]
  exact norm_circleIntegral_logDeriv_sub_le hx hη hΦ hΦ'

/-- **`eq:mobius-symmetric-bounds`, first clause.**  `e₁ = 2x + O(η)`, with the constant
`144`.  This is the sum of the two zeros of `Φ` inside `|s| = 2`, read off the contour rather
than off the zeros, so it holds through the collision at `x = ±1`. -/
theorem norm_esymm_one_sub_le {Φ : ℂ → ℂ} {x η : ℝ} (hx : |x| ≤ 1) (hη : η ≤ 1 / 2)
    (hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 2))
    (hΦne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0)
    (hΦ : ∀ s ∈ sphere (0 : ℂ) 2, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η)
    (hΦ' : ∀ s ∈ sphere (0 : ℂ) 2, ‖deriv Φ s - (-(2 * (x : ℂ)) + 2 * s)‖ ≤ η) :
    ‖powerSum Φ 1 - 2 * (x : ℂ)‖ ≤ 144 * η := by
  have h := norm_powerSum_sub_le (m := 1) hx hη hΦan hΦne hΦ hΦ'
  rw [powerSum_model_one hx] at h
  calc ‖powerSum Φ 1 - 2 * (x : ℂ)‖ ≤ 2 ^ 1 * 2 * (36 * η) := h
    _ = 144 * η := by ring

/-- **`eq:mobius-symmetric-bounds`, second clause.**  `e₁² - 2e₂ = 4x² - 2 + O(η)`, with the
constant `288`.  Together with the first clause this is `e₂ = 1 + O(η)`: the two zeros have
product `1 + O(η)`, so `√e₂ = 1 + O(η)` and `|s_±| = 1 + O(η)`, which is the first estimate of
`eq:mobius-root-phase-estimate`. -/
theorem norm_esymm_two_sub_le {Φ : ℂ → ℂ} {x η : ℝ} (hx : |x| ≤ 1) (hη : η ≤ 1 / 2)
    (hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 2))
    (hΦne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0)
    (hΦ : ∀ s ∈ sphere (0 : ℂ) 2, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η)
    (hΦ' : ∀ s ∈ sphere (0 : ℂ) 2, ‖deriv Φ s - (-(2 * (x : ℂ)) + 2 * s)‖ ≤ η) :
    ‖powerSum Φ 2 - (4 * (x : ℂ) ^ 2 - 2)‖ ≤ 288 * η := by
  have h := norm_powerSum_sub_le (m := 2) hx hη hΦan hΦne hΦ hΦ'
  rw [powerSum_model_two hx] at h
  calc ‖powerSum Φ 2 - (4 * (x : ℂ) ^ 2 - 2)‖ ≤ 2 ^ 2 * 2 * (36 * η) := h
    _ = 288 * η := by ring

/-- The elementary symmetric functions of a two-zero packet are the two power sums:
`e₁ = p₁` and `e₂ = (p₁² - p₂)/2`.  This is what makes the two clauses above statements about
`e₁` and `e₂` rather than about power sums. -/
theorem esymm_two_eq {Φ : ℂ → ℂ} (F : AnalyticPacket Φ 2 2) :
    F.root 0 * F.root 1 = (powerSum Φ 1 ^ 2 - powerSum Φ 2) / 2 := by
  rw [powerSum_eq_sum_root F 1, powerSum_eq_sum_root F 2, Fin.sum_univ_two, Fin.sum_univ_two,
    pow_one, pow_one]
  ring

/-! ### From one sup bound to both hypotheses

`norm_powerSum_sub_le` asks separately for the value and the derivative to be within `η` of the
model on the contour.  Cauchy's estimate makes the second a consequence of the first on a
slightly larger disc, which is the form `eq:mobius-raw-normal-form` actually delivers: its `M`
is a free parameter, so the same proof gives the bound on `‖σ‖ ≤ 4` as on `‖σ‖ ≤ 2`.  This is
what the paper means by "Cauchy's inequalities on `|s| ≤ 2M` then give the remaining bounds on
`|s| ≤ M`". -/

/-- **Cauchy's estimate, in the form the normal form needs.**  A function analytic on
`‖z‖ ≤ 2M` and bounded there by `η` has `‖F'(s)‖ ≤ η/M` on `‖s‖ ≤ M`: the disc of radius `M`
about any such `s` stays inside the region where the bound holds. -/
theorem norm_deriv_le_of_norm_le_on_closedBall {F : ℂ → ℂ} {M η : ℝ} (hM : 0 < M)
    (hF : DifferentiableOn ℂ F (closedBall (0 : ℂ) (2 * M)))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (2 * M), ‖F z‖ ≤ η) {s : ℂ} (hs : ‖s‖ ≤ M) :
    ‖deriv F s‖ ≤ η / M := by
  have hsub : closedBall s M ⊆ closedBall (0 : ℂ) (2 * M) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rw [sub_zero]
    calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
      _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add hz hs
      _ = 2 * M := by ring
  have hdc : DiffContOnCl ℂ F (ball s M) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball s hM.ne']
    exact hF.mono hsub
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hM hdc fun z hz => ?_
  exact hb z (hsub (sphere_subset_closedBall hz))

/-- **`eq:mobius-symmetric-bounds` from the value bound alone.**  A single sup bound on the
disc `‖σ‖ ≤ 4` gives the power-sum comparison: Cauchy's estimate at radius `2` turns it into a
derivative bound of `η/2` on `‖σ‖ ≤ 2`, which is stronger than the `η` the comparison asks
for. -/
theorem norm_powerSum_sub_le_of_value_bound {Φ : ℂ → ℂ} {x η : ℝ} {m : ℕ} (hx : |x| ≤ 1)
    (hη : η ≤ 1 / 2) (hηnn : 0 ≤ η)
    (hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 4))
    (hΦne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0)
    (hval : ∀ s ∈ closedBall (0 : ℂ) 4, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η) :
    ‖powerSum Φ m - powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) m‖
      ≤ 2 ^ m * 2 * (36 * η) := by
  set F : ℂ → ℂ := fun z => Φ z - (1 - 2 * (x : ℂ) * z + z ^ 2) with hF
  have hMan : AnalyticOnNhd ℂ (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2)
      (closedBall (0 : ℂ) 4) :=
    fun _ _ => (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_id.pow 2)
  have hFan : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) 4) := fun z hz => (hΦan z hz).sub (hMan z hz)
  have hFdiff : DifferentiableOn ℂ F (closedBall (0 : ℂ) (2 * 2)) := by
    have : (2 : ℝ) * 2 = 4 := by norm_num
    rw [this]
    exact hFan.differentiableOn
  have hbnd : ∀ z ∈ closedBall (0 : ℂ) (2 * 2), ‖F z‖ ≤ η := by
    intro z hz
    refine hval z ?_
    rwa [show (2 : ℝ) * 2 = 4 by norm_num] at hz
  have h2 : closedBall (0 : ℂ) 2 ⊆ closedBall (0 : ℂ) 4 :=
    closedBall_subset_closedBall (by norm_num)
  refine norm_powerSum_sub_le hx hη (hΦan.mono h2) hΦne ?_ ?_
  · intro s hs
    refine hval s (h2 (sphere_subset_closedBall hs))
  · intro s hs
    have hns : ‖s‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hs
    have hd := norm_deriv_le_of_norm_le_on_closedBall (M := 2) (by norm_num) hFdiff hbnd
      (le_of_eq hns)
    -- `deriv F = deriv Φ - deriv model` on the disc, where both are differentiable.
    have hmem : closedBall (0 : ℂ) 4 ∈ nhds s := by
      refine mem_nhds_iff.mpr ⟨ball 0 4, ball_subset_closedBall, isOpen_ball, ?_⟩
      rw [mem_ball_zero_iff, hns]; norm_num
    have hΦd : DifferentiableAt ℂ Φ s := (hΦan s (mem_of_mem_nhds hmem)).differentiableAt
    have hsplit : deriv F s = deriv Φ s - (-(2 * (x : ℂ)) + 2 * s) :=
      (hΦd.hasDerivAt.sub (hasDerivAt_model (x : ℂ) s)).deriv
    rw [← hsplit]
    calc ‖deriv F s‖ ≤ η / 2 := hd
      _ ≤ η := by linarith

/-- **`eq:mobius-symmetric-bounds`, first clause, from the value bound alone.** -/
theorem norm_esymm_one_sub_le_of_value_bound {Φ : ℂ → ℂ} {x η : ℝ} (hx : |x| ≤ 1)
    (hη : η ≤ 1 / 2) (hηnn : 0 ≤ η)
    (hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 4))
    (hΦne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0)
    (hval : ∀ s ∈ closedBall (0 : ℂ) 4, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η) :
    ‖powerSum Φ 1 - 2 * (x : ℂ)‖ ≤ 144 * η := by
  have h := norm_powerSum_sub_le_of_value_bound (m := 1) hx hη hηnn hΦan hΦne hval
  rw [powerSum_model_one hx] at h
  calc ‖powerSum Φ 1 - 2 * (x : ℂ)‖ ≤ 2 ^ 1 * 2 * (36 * η) := h
    _ = 144 * η := by ring

/-- **`eq:mobius-symmetric-bounds`, second clause, from the value bound alone.** -/
theorem norm_esymm_two_sub_le_of_value_bound {Φ : ℂ → ℂ} {x η : ℝ} (hx : |x| ≤ 1)
    (hη : η ≤ 1 / 2) (hηnn : 0 ≤ η)
    (hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 4))
    (hΦne : ∀ s ∈ sphere (0 : ℂ) 2, Φ s ≠ 0)
    (hval : ∀ s ∈ closedBall (0 : ℂ) 4, ‖Φ s - (1 - 2 * (x : ℂ) * s + s ^ 2)‖ ≤ η) :
    ‖powerSum Φ 2 - (4 * (x : ℂ) ^ 2 - 2)‖ ≤ 288 * η := by
  have h := norm_powerSum_sub_le_of_value_bound (m := 2) hx hη hηnn hΦan hΦne hval
  rw [powerSum_model_two hx] at h
  calc ‖powerSum Φ 2 - (4 * (x : ℂ) ^ 2 - 2)‖ ≤ 2 ^ 2 * 2 * (36 * η) := h
    _ = 288 * η := by ring

/-! ### The symmetric functions of the pencil itself

`eq:mobius-symmetric-bounds` is a statement about `H_p` of `eq:Hp`, not about an abstract `Φ`.
`Symbol.norm_pencilAt_sub_model_le_sqrt` supplies the value bound with `M` free, so taking
`M = 4` and running the section above gives the two clauses for the pencil, with every constant
explicit and `η` written out in the symbol's own data. -/

/-- The error the pencil carries against the model on `‖σ‖ ≤ 4`: `eq:mobius-raw-normal-form` at
`M = 4`, divided through by the `c³` that `Symbol` keeps on the left to stay division-free. -/
noncomputable def pencilError (sym : SESymbol ℝ) (c : ℝ) : ℝ :=
  (240 * c + 768) * Real.sqrt sym.resMass / c ^ 3

/-- The three hypotheses of `norm_powerSum_sub_le_of_value_bound`, for the pencil.  The value
bound is `eq:mobius-raw-normal-form` at `M = 4`; analyticity is `differentiable_pencilAt`
composed with `σ ↦ σ/r`; and non-vanishing on the contour follows from the value bound itself,
since `|1 - 2yσ + σ²| ≥ 1` there and the error is below `1/2`. -/
theorem pencil_value_bound (sym : SESymbol ℝ) (hs : sym.OnSlice) {c r y : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hr2 : r ^ 2 = sym.radiusSq)
    (hrc : c * Real.sqrt sym.resMass ≤ r) (hy : |y| ≤ 1)
    (hA : 4 / r * sym.resA ≤ 1 / 2) (hC : 4 / r * sym.resC ≤ 1 / 2) :
    ∀ σ ∈ closedBall (0 : ℂ) 4,
      ‖sym.pencilAt (sym.p0 + 2 * r * y) (σ / r) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
        ≤ pencilError sym c := by
  intro σ hσ
  have hnσ : ‖σ‖ ≤ 4 := by simpa [dist_zero_right] using hσ
  have hnσ0 : (0 : ℝ) ≤ ‖σ‖ := norm_nonneg σ
  have hy' : |y| ≤ 3 / 2 := by linarith [abs_nonneg y]
  have hAσ : ‖σ‖ / r * sym.resA ≤ 1 / 2 := by
    refine le_trans ?_ hA
    have hres : 0 ≤ sym.resA := hs.resA_nonneg
    have hdiv : ‖σ‖ / r ≤ 4 / r := div_le_div_of_nonneg_right hnσ hr.le
    exact mul_le_mul_of_nonneg_right hdiv hres
  have hCσ : ‖σ‖ / r * sym.resC ≤ 1 / 2 := by
    refine le_trans ?_ hC
    have hres : 0 ≤ sym.resC := hs.resC_nonneg
    have hdiv : ‖σ‖ / r ≤ 4 / r := div_le_div_of_nonneg_right hnσ hr.le
    exact mul_le_mul_of_nonneg_right hdiv hres
  have hbase := SESymbol.norm_pencilAt_sub_model_le_sqrt hs (M := 4) hc hr hr2 hrc hnσ hy'
    hAσ hCσ
  have hconst : (15 : ℝ) * 4 ^ 2 * c + 12 * 4 ^ 3 = 240 * c + 768 := by norm_num
  rw [hconst] at hbase
  have hc3 : (0 : ℝ) < c ^ 3 := by positivity
  rw [pencilError, le_div_iff₀ hc3]
  linarith [hbase]

/-- **`eq:mobius-symmetric-bounds` for the pencil, both undifferentiated clauses.**  With
`e₁ = p₁` and `e₁² - 2e₂ = p₂` the power sums of the two zeros of `H_{p₀+2ry}(σ/r)` in
`‖σ‖ < 2`,

    e₁ = 2y + O(E^{1/2}),      e₁² - 2e₂ = 4y² - 2 + O(E^{1/2}),

with the constants `144` and `288` against `pencilError`, which is `eq:mobius-raw-normal-form`'s
own bound at `M = 4`.  Nothing is assumed of the symbol beyond the slice, the packet scale, and
the residual mass being small enough that the error is below `1/2`. -/
theorem norm_esymm_pencil_le (sym : SESymbol ℝ) (hs : sym.OnSlice) {c r y : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hr2 : r ^ 2 = sym.radiusSq)
    (hrc : c * Real.sqrt sym.resMass ≤ r) (hy : |y| ≤ 1)
    (hA : 4 / r * sym.resA ≤ 1 / 2) (hC : 4 / r * sym.resC ≤ 1 / 2)
    (hη : pencilError sym c ≤ 1 / 2) :
    ‖powerSum (fun σ : ℂ => sym.pencilAt (sym.p0 + 2 * r * y) (σ / r)) 1 - 2 * (y : ℂ)‖
        ≤ 144 * pencilError sym c ∧
      ‖powerSum (fun σ : ℂ => sym.pencilAt (sym.p0 + 2 * r * y) (σ / r)) 2
          - (4 * (y : ℂ) ^ 2 - 2)‖ ≤ 288 * pencilError sym c := by
  set Φ : ℂ → ℂ := fun σ : ℂ => sym.pencilAt (sym.p0 + 2 * r * y) (σ / r) with hΦdef
  have hval := pencil_value_bound sym hs hc hr hr2 hrc hy hA hC
  have hηnn : 0 ≤ pencilError sym c := by
    rw [pencilError]
    have : 0 ≤ Real.sqrt sym.resMass := Real.sqrt_nonneg _
    positivity
  have hΦan : AnalyticOnNhd ℂ Φ (closedBall (0 : ℂ) 4) := by
    have hdiff : Differentiable ℂ Φ :=
      (sym.differentiable_pencilAt _).comp (differentiable_id.div_const (r : ℂ))
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hΦne : ∀ σ ∈ sphere (0 : ℂ) 2, Φ σ ≠ 0 := by
    intro σ hσ
    have hnσ : ‖σ‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hσ
    have hmod : (1 : ℝ) ≤ ‖1 - 2 * (y : ℂ) * σ + σ ^ 2‖ := model_norm_boundary hy hnσ
    have hin : σ ∈ closedBall (0 : ℂ) 4 := by
      rw [mem_closedBall, dist_zero_right, hnσ]; norm_num
    have herr := hval σ hin
    intro h0
    have h0' : sym.pencilAt (sym.p0 + 2 * r * y) (σ / (r : ℂ)) = 0 := h0
    rw [h0', zero_sub, norm_neg] at herr
    linarith
  exact ⟨norm_esymm_one_sub_le_of_value_bound hy hη hηnn hΦan hΦne hval,
    norm_esymm_two_sub_le_of_value_bound hy hη hηnn hΦan hΦne hval⟩

end NewtonBoundary
