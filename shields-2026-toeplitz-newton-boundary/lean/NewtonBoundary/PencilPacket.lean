/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.EdgeRate
import NewtonBoundary.SymmetricDerivative
import NewtonBoundary.Symbol

/-!
# `lem:mobius-quadratic-packet` for a named symbol

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 (`sec:mobius-opening`),
`lem:mobius-quadratic-packet`, discharging for the actual pencil `eq:Hp` the perturbation
hypotheses that `EdgeExistence`, `EdgeRate` and `SymmetricDerivative` take as inputs.

`Symbol` gives `eq:mobius-raw-normal-form` at `j = ℓ = 0`:
`‖H_{p₀+2ry}(σ/r) - (1 - 2yσ + σ²)‖ = O(E^{1/2})` on `‖σ‖ ≤ M`, with every constant explicit.
Everything else the two edge lemmas and the symmetric-function comparison ask for follows from
that one bound, and by two mechanisms only.

* **Affineness in `y`.**  The pencil is affine in `p` and `p = p₀ + 2ry` is affine in `y`, so
  `H_{p₀+2ry}(σ/r) = F(σ) + yG(σ)` with `F`, `G` independent of `y` — `packet_affine`.  The
  `j = 1` clause is then `norm_affine_deriv_le`: the difference of the values at `y = 0` and
  `y = 1`.
* **Cauchy's estimate.**  The `ℓ = 1` clauses come from the value bound on `‖σ‖ ≤ 4` by
  `SymmetricBounds.norm_deriv_le_of_norm_le_on_closedBall` at radius `2`.

So the four data bounds are `η, 2η, η/2, η` with `η = packetEta`, and `EdgeRate`'s bilinear
bound turns them into `‖𝔊 - 2(s²-1)‖ ≤ 19η`, which is what the Rouché count consumes.

## Main results

* `packetF`, `packetG`, `packet_affine` — the affine decomposition.
* `packetEta` — the explicit `O(E^{1/2})`.
* `norm_packetF_sub_le`, `norm_packetG_sub_le`, `norm_deriv_packetF_sub_le`,
  `norm_deriv_packetG_sub_le` — `eq:mobius-raw-normal-form` at all four `(j,ℓ)` the lemma needs.
* `norm_criticalPoly_pencil_le` — the `𝔊`-level bound.
* `exists_critical_pencil_pos`, `exists_critical_pencil_neg` — **`eq:mobius-edge-expansion` for
  the named symbol**, existence and rate together.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric

namespace SESymbol

variable {s : SESymbol ℝ}

/-! ## The affine decomposition of the scaled pencil -/

/-- The `y`-independent part of `H_{p₀+2ry}(σ/r)`. -/
noncomputable def packetF (s : SESymbol ℝ) (r : ℝ) (σ : ℂ) : ℂ :=
  pencilFun s.numerAt s.denomCAt ((s.p0 : ℝ) : ℂ) (σ / (r : ℂ))

/-- The coefficient of `y` in `H_{p₀+2ry}(σ/r)`. -/
noncomputable def packetG (s : SESymbol ℝ) (r : ℝ) (σ : ℂ) : ℂ :=
  (2 * (r : ℂ)) * (s.numerAt (σ / (r : ℂ)) - s.denomCAt (σ / (r : ℂ)))

/-- **The pencil is affine in the edge parameter.**  `H_p` is affine in `p` and `p = p₀ + 2ry`
is affine in `y`, so the scaled pencil splits with `y`-independent coefficients. -/
theorem packet_affine (s : SESymbol ℝ) (r y : ℝ) (σ : ℂ) :
    s.pencilAt (s.p0 + 2 * r * y) (σ / (r : ℂ))
      = packetF s r σ + (y : ℂ) * packetG s r σ := by
  rw [pencilAt_eq_pencilFun, packetF, packetG, pencilFun, pencilFun]
  push_cast
  ring

theorem differentiable_packetF (s : SESymbol ℝ) (r : ℝ) : Differentiable ℂ (packetF s r) := by
  have h : packetF s r = fun σ : ℂ =>
      (1 - ((s.p0 : ℝ) : ℂ)) * s.denomCAt (σ / (r : ℂ))
        + ((s.p0 : ℝ) : ℂ) * s.numerAt (σ / (r : ℂ)) := rfl
  rw [h]
  exact ((differentiable_const _).mul
      (s.differentiable_denomCAt.comp (by fun_prop))).add
    ((differentiable_const _).mul (s.differentiable_numerAt.comp (by fun_prop)))

theorem differentiable_packetG (s : SESymbol ℝ) (r : ℝ) : Differentiable ℂ (packetG s r) := by
  have h : packetG s r = fun σ : ℂ =>
      (2 * (r : ℂ)) * (s.numerAt (σ / (r : ℂ)) - s.denomCAt (σ / (r : ℂ))) := rfl
  rw [h]
  exact (differentiable_const _).mul
    ((s.differentiable_numerAt.comp (by fun_prop)).sub
      (s.differentiable_denomCAt.comp (by fun_prop)))

/-! ## The explicit `O(E^{1/2})` -/

/-- The `O(E^{1/2})` of `eq:mobius-raw-normal-form` at `M = 4`, with every constant explicit.
This is `Symbol.norm_pencilAt_sub_model_le_sqrt` divided by `c^3`. -/
noncomputable def packetEta (s : SESymbol ℝ) (c : ℝ) : ℝ :=
  (15 * 4 ^ 2 * c + 12 * 4 ^ 3) * Real.sqrt s.resMass / c ^ 3

/-- The hypotheses of `lem:mobius-quadratic-packet` for a named symbol, bundled: the slice, the
radius `r` of `eq:mobius-p0-r` with its lower bound `c√E`, and the smallness of the residual
parameters against the contour `‖σ‖ ≤ 4`. -/
structure PacketHyp (s : SESymbol ℝ) (c r : ℝ) : Prop where
  /-- The symbol lies on the normalized slice. -/
  slice : s.OnSlice
  /-- The comparison constant is positive. -/
  c_pos : 0 < c
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The radius is the one of `eq:mobius-p0-r`. -/
  r_sq : r ^ 2 = s.radiusSq
  /-- `r` is at least `c√E`, which is what makes the normal form's error `O(E^{1/2})`. -/
  r_ge : c * Real.sqrt s.resMass ≤ r
  /-- The residual numerator mass is small against the contour. -/
  resA_small : 4 / r * s.resA ≤ 1 / 2
  /-- The residual denominator mass is small against the contour. -/
  resC_small : 4 / r * s.resC ≤ 1 / 2

theorem PacketHyp.small_of_norm_le {c r : ℝ} (h : PacketHyp s c r) {σ : ℂ} (hσ : ‖σ‖ ≤ 4) :
    ‖σ‖ / r * s.resA ≤ 1 / 2 ∧ ‖σ‖ / r * s.resC ≤ 1 / 2 := by
  have hrpos := h.r_pos
  have hA0 : 0 ≤ s.resA := h.slice.resA_nonneg
  have hC0 : 0 ≤ s.resC := h.slice.resC_nonneg
  have hdiv : ‖σ‖ / r ≤ 4 / r := by gcongr
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right hdiv hA0) h.resA_small
  · exact le_trans (mul_le_mul_of_nonneg_right hdiv hC0) h.resC_small

/-- **`eq:mobius-raw-normal-form` at `j = ℓ = 0`**, in the affine variable. -/
theorem norm_packet_sub_model_le {c r : ℝ} (h : PacketHyp s c r) {y : ℝ} (hy : |y| ≤ 3 / 2)
    {σ : ℂ} (hσ : ‖σ‖ ≤ 4) :
    ‖(packetF s r σ + (y : ℂ) * packetG s r σ) - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖
      ≤ packetEta s c := by
  obtain ⟨hA, hC⟩ := h.small_of_norm_le hσ
  have hbase := norm_pencilAt_sub_model_le_sqrt h.slice h.c_pos h.r_pos h.r_sq h.r_ge hσ hy hA hC
  rw [packet_affine] at hbase
  have hcpos := h.c_pos
  have hc3 : (0 : ℝ) < c ^ 3 := by positivity
  rw [packetEta, le_div_iff₀ hc3]
  calc ‖packetF s r σ + (y : ℂ) * packetG s r σ - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖ * c ^ 3
      = c ^ 3 * ‖packetF s r σ + (y : ℂ) * packetG s r σ
          - (1 - 2 * (y : ℂ) * σ + σ ^ 2)‖ := by ring
    _ ≤ (15 * 4 ^ 2 * c + 12 * 4 ^ 3) * Real.sqrt s.resMass := hbase

/-- The `j = ℓ = 0` clause at `y = 0`: `F` against `1 + σ²`. -/
theorem norm_packetF_sub_le {c r : ℝ} (h : PacketHyp s c r) {σ : ℂ} (hσ : ‖σ‖ ≤ 4) :
    ‖packetF s r σ - (1 + σ ^ 2)‖ ≤ packetEta s c := by
  have hbase := norm_packet_sub_model_le h (y := 0) (by norm_num) hσ
  simpa using hbase

/-- **The `j = 1` clause**, from affineness alone: `G` against `-2σ`. -/
theorem norm_packetG_sub_le {c r : ℝ} (h : PacketHyp s c r) {σ : ℂ} (hσ : ‖σ‖ ≤ 4) :
    ‖packetG s r σ - (-2 * σ)‖ ≤ 2 * packetEta s c := by
  have h0 := norm_packet_sub_model_le h (y := 0) (by norm_num) hσ
  have h1 := norm_packet_sub_model_le h (y := 1) (by norm_num) hσ
  have hstep := norm_affine_deriv_le (f₀ := packetF s r σ + ((0 : ℝ) : ℂ) * packetG s r σ)
    (f₁ := packetF s r σ + ((1 : ℝ) : ℂ) * packetG s r σ)
    (g₀ := 1 - 2 * ((0 : ℝ) : ℂ) * σ + σ ^ 2) (g₁ := 1 - 2 * ((1 : ℝ) : ℂ) * σ + σ ^ 2)
    h0 h1
  have hrw : ((packetF s r σ + ((1 : ℝ) : ℂ) * packetG s r σ)
        - (packetF s r σ + ((0 : ℝ) : ℂ) * packetG s r σ))
      - ((1 - 2 * ((1 : ℝ) : ℂ) * σ + σ ^ 2) - (1 - 2 * ((0 : ℝ) : ℂ) * σ + σ ^ 2))
      = packetG s r σ - (-2 * σ) := by push_cast; ring
  rwa [hrw] at hstep

/-! ## The `ℓ = 1` clauses, by Cauchy's estimate -/

/-- **The `ℓ = 1` clause for `F`.**  Cauchy's estimate at radius `2` on the disc `‖σ‖ ≤ 4`. -/
theorem norm_deriv_packetF_sub_le {c r : ℝ} (h : PacketHyp s c r) {σ : ℂ} (hσ : ‖σ‖ ≤ 2) :
    ‖deriv (packetF s r) σ - 2 * σ‖ ≤ packetEta s c / 2 := by
  set D : ℂ → ℂ := fun z => packetF s r z - (1 + z ^ 2) with hD
  have hdiff : Differentiable ℂ D := by
    rw [hD]
    exact (differentiable_packetF s r).sub (by fun_prop)
  have hbd : ∀ z ∈ closedBall (0 : ℂ) (2 * 2), ‖D z‖ ≤ packetEta s c := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact norm_packetF_sub_le h (by linarith)
  have hcauchy := norm_deriv_le_of_norm_le_on_closedBall (M := 2) (by norm_num)
    hdiff.differentiableOn hbd hσ
  have hderiv : deriv D σ = deriv (packetF s r) σ - 2 * σ := by
    rw [hD]
    have h1 : HasDerivAt (packetF s r) (deriv (packetF s r) σ) σ :=
      ((differentiable_packetF s r) σ).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * σ) σ := by
      simpa using (hasDerivAt_pow 2 σ).const_add 1
    exact (h1.sub h2).deriv
  rwa [hderiv] at hcauchy

/-- **The `ℓ = 1` clause for `G`.** -/
theorem norm_deriv_packetG_sub_le {c r : ℝ} (h : PacketHyp s c r) {σ : ℂ} (hσ : ‖σ‖ ≤ 2) :
    ‖deriv (packetG s r) σ - (-2)‖ ≤ packetEta s c := by
  set D : ℂ → ℂ := fun z => packetG s r z - (-2 * z) with hD
  have hdiff : Differentiable ℂ D := by
    rw [hD]
    exact (differentiable_packetG s r).sub (by fun_prop)
  have hbd : ∀ z ∈ closedBall (0 : ℂ) (2 * 2), ‖D z‖ ≤ 2 * packetEta s c := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact norm_packetG_sub_le h (by linarith)
  have hcauchy := norm_deriv_le_of_norm_le_on_closedBall (M := 2) (by norm_num)
    hdiff.differentiableOn hbd hσ
  have hderiv : deriv D σ = deriv (packetG s r) σ - (-2) := by
    rw [hD]
    have h1 : HasDerivAt (packetG s r) (deriv (packetG s r) σ) σ :=
      ((differentiable_packetG s r) σ).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => -2 * z) (-2 : ℂ) σ := by
      simpa using (hasDerivAt_id σ).const_mul (-2 : ℂ)
    exact (h1.sub h2).deriv
  rw [hderiv] at hcauchy
  linarith [hcauchy]

/-! ## `eq:mobius-edge-expansion` for the named symbol -/

theorem packetEta_nonneg (s : SESymbol ℝ) {c : ℝ} (hc : 0 < c) : 0 ≤ packetEta s c := by
  rw [packetEta]
  positivity

theorem analyticOnNhd_packetF (s : SESymbol ℝ) (r : ℝ) :
    AnalyticOnNhd ℂ (packetF s r) Set.univ :=
  (differentiable_packetF s r).differentiableOn.analyticOnNhd isOpen_univ

theorem analyticOnNhd_packetG (s : SESymbol ℝ) (r : ℝ) :
    AnalyticOnNhd ℂ (packetG s r) Set.univ :=
  (differentiable_packetG s r).differentiableOn.analyticOnNhd isOpen_univ

/-- **The `𝔊`-level bound for the named symbol.**  `EdgeRate.norm_criticalPoly_sub_model_le` at
the four data bounds `η, 2η, η/2, η` gives `17η + 2η² ≤ 19η`. -/
theorem norm_criticalPoly_pencil_le {c r : ℝ} (h : PacketHyp s c r)
    (hη1 : packetEta s c ≤ 1) {σ : ℂ} (hσ : ‖σ‖ ≤ 2) :
    ‖criticalPoly (packetF s r) (packetG s r) (deriv (packetF s r)) (deriv (packetG s r)) σ
        - 2 * (σ ^ 2 - 1)‖ ≤ 19 * packetEta s c := by
  have hη0 : 0 ≤ packetEta s c := packetEta_nonneg s h.c_pos
  have hσ4 : ‖σ‖ ≤ 4 := by linarith
  have hbase := norm_criticalPoly_sub_model_le (F₀ := packetF s r) (F₁ := packetG s r)
    (D₀ := deriv (packetF s r)) (D₁ := deriv (packetG s r))
    (a := packetEta s c) (b := 2 * packetEta s c) (c := packetEta s c / 2)
    (d := packetEta s c) hσ (norm_packetF_sub_le h hσ4) (norm_packetG_sub_le h hσ4)
    (norm_deriv_packetF_sub_le h hσ) (norm_deriv_packetG_sub_le h hσ)
    (by linarith) hη0
  refine hbase.trans ?_
  nlinarith [hη0, hη1]

/-- The `y`-coefficient of `∂_sH` is bounded away from zero: it is `-2 + O(E^{1/2})`. -/
theorem deriv_packetG_ne_zero {c r : ℝ} (h : PacketHyp s c r) (hη1 : packetEta s c < 2)
    {σ : ℂ} (hσ : ‖σ‖ ≤ 2) : deriv (packetG s r) σ ≠ 0 := by
  have hb := norm_deriv_packetG_sub_le h hσ
  intro hzero
  rw [hzero] at hb
  have : ‖(0 : ℂ) - (-2)‖ = 2 := by norm_num
  rw [this] at hb
  linarith

private theorem norm_le_two_of_mem_closedBall_one {ρ : ℝ} (hρ : ρ ≤ 1) {σ : ℂ}
    (hσ : σ ∈ closedBall (1 : ℂ) ρ) : ‖σ‖ ≤ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hσ
  have h1 : ‖σ‖ ≤ ‖σ - 1‖ + ‖(1 : ℂ)‖ := by
    calc ‖σ‖ = ‖(σ - 1) + 1‖ := by ring_nf
      _ ≤ ‖σ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
  rw [norm_one] at h1
  linarith

private theorem norm_le_two_of_mem_closedBall_neg_one {ρ : ℝ} (hρ : ρ ≤ 1) {σ : ℂ}
    (hσ : σ ∈ closedBall (-1 : ℂ) ρ) : ‖σ‖ ≤ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hσ
  have h1 : ‖σ‖ ≤ ‖σ - -1‖ + ‖(-1 : ℂ)‖ := by
    calc ‖σ‖ = ‖(σ - -1) + -1‖ := by ring_nf
      _ ≤ ‖σ - -1‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
  have hn : ‖(-1 : ℂ)‖ = 1 := by norm_num
  rw [hn] at h1
  linarith

theorem analyticOnNhd_criticalPoly_pencil (s : SESymbol ℝ) (r : ℝ) (K : Set ℂ) :
    AnalyticOnNhd ℂ
      (criticalPoly (packetF s r) (packetG s r) (deriv (packetF s r)) (deriv (packetG s r)))
      K := by
  have hF := (analyticOnNhd_packetF s r).mono (Set.subset_univ K)
  have hG := (analyticOnNhd_packetG s r).mono (Set.subset_univ K)
  have hF' : AnalyticOnNhd ℂ (deriv (packetF s r)) K :=
    ((analyticOnNhd_packetF s r).deriv).mono (Set.subset_univ K)
  have hG' : AnalyticOnNhd ℂ (deriv (packetG s r)) K :=
    ((analyticOnNhd_packetG s r).deriv).mono (Set.subset_univ K)
  intro z hz
  exact ((hF z hz).mul (hG' z hz)).sub ((hF' z hz).mul (hG z hz))

/-- **`eq:mobius-edge-expansion` for the named symbol, upper endpoint.**  Existence *and* rate:
the critical point of the pencil lies within `19η` of `s = 1`, and `η = O(E^{1/2})`. -/
theorem exists_critical_pencil_pos {c r : ℝ} (h : PacketHyp s c r)
    (hηpos : 0 < packetEta s c) (hη1 : 19 * packetEta s c ≤ 1) :
    ∃ σ ∈ ball (1 : ℂ) (19 * packetEta s c), ∃ y : ℂ,
      packetF s r σ + y * packetG s r σ = 0
        ∧ deriv (packetF s r) σ + y * deriv (packetG s r) σ = 0 := by
  have hηle : packetEta s c ≤ 1 := by linarith
  refine exists_critical_pos_rate (by linarith) hη1
    (analyticOnNhd_criticalPoly_pencil s r _) (fun σ hσ => ?_) (fun σ hσ => ?_)
  · exact deriv_packetG_ne_zero h (by linarith)
      (norm_le_two_of_mem_closedBall_one hη1 (ball_subset_closedBall hσ))
  · exact norm_criticalPoly_pencil_le h hηle
      (norm_le_two_of_mem_closedBall_one hη1 (sphere_subset_closedBall hσ))

/-- **`eq:mobius-edge-expansion` for the named symbol, lower endpoint.** -/
theorem exists_critical_pencil_neg {c r : ℝ} (h : PacketHyp s c r)
    (hηpos : 0 < packetEta s c) (hη1 : 19 * packetEta s c ≤ 1) :
    ∃ σ ∈ ball (-1 : ℂ) (19 * packetEta s c), ∃ y : ℂ,
      packetF s r σ + y * packetG s r σ = 0
        ∧ deriv (packetF s r) σ + y * deriv (packetG s r) σ = 0 := by
  have hηle : packetEta s c ≤ 1 := by linarith
  refine exists_critical_neg_rate (by linarith) hη1
    (analyticOnNhd_criticalPoly_pencil s r _) (fun σ hσ => ?_) (fun σ hσ => ?_)
  · exact deriv_packetG_ne_zero h (by linarith)
      (norm_le_two_of_mem_closedBall_neg_one hη1 (ball_subset_closedBall hσ))
  · exact norm_criticalPoly_pencil_le h hηle
      (norm_le_two_of_mem_closedBall_neg_one hη1 (sphere_subset_closedBall hσ))

/-! ## `eq:mobius-symmetric-bounds` for the named symbol -/

/-- The scaled pencil is zero-free on the contour `‖σ‖ = 2`: the model has modulus at least one
there and the perturbation is smaller. -/
theorem packet_ne_zero_on_sphere {c r : ℝ} (h : PacketHyp s c r) (hη1 : packetEta s c < 1)
    {y₀ : ℝ} (hy : |y₀| ≤ 1) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 2) :
    packetF s r σ + ((y₀ : ℝ) : ℂ) * packetG s r σ ≠ 0 := by
  have hns : ‖σ‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hσ
  have hlow := model_norm_boundary hy hns
  have hd := norm_packet_sub_model_le h (y := y₀) (σ := σ) (by linarith [abs_nonneg y₀])
    (by linarith)
  intro hz
  rw [hz, zero_sub, norm_neg] at hd
  linarith

/-- The model is zero-free on the contour. -/
theorem model_ne_zero_on_sphere {y₀ : ℝ} (hy : |y₀| ≤ 1) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 2) : (1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ) ≠ 0 := by
  have hns : ‖σ‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hσ
  have hlow := model_norm_boundary hy hns
  have heq : (1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ)
      = 1 - 2 * ((y₀ : ℝ) : ℂ) * σ + σ ^ 2 := by ring
  rw [heq]
  intro hz
  rw [hz, norm_zero] at hlow
  linarith

private theorem circleIntegrable_of_ne {F G F' G' : ℂ → ℂ} (m : ℕ) {x : ℂ}
    (hF : ContinuousOn F (sphere (0 : ℂ) 2)) (hG : ContinuousOn G (sphere (0 : ℂ) 2))
    (hF' : ContinuousOn F' (sphere (0 : ℂ) 2)) (hG' : ContinuousOn G' (sphere (0 : ℂ) 2))
    (hne : ∀ σ ∈ sphere (0 : ℂ) 2, F σ + x * G σ ≠ 0) :
    CircleIntegrable
      (fun σ : ℂ => (σ ^ m * (F' σ * G σ - G' σ * F σ)) * (((F σ + x * G σ) ^ 2)⁻¹)) 0 2 := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  refine ContinuousOn.mul (((continuous_pow m).continuousOn).mul
    ((hF'.mul hG).sub (hG'.mul hF))) ?_
  refine ContinuousOn.inv₀ ((hF.add (continuousOn_const.mul hG)).pow 2) fun σ hσ => ?_
  exact pow_ne_zero 2 (hne σ hσ)

/-- **The pointwise comparison for the named symbol.**  The `𝔊`-level bound is the `θ` of
`SymmetricDerivative.norm_deriv_integrand_sub_le`, up to the sign that distinguishes
`criticalPoly` from the numerator of the differentiated integrand. -/
theorem norm_deriv_integrand_pencil_le {c r : ℝ} (h : PacketHyp s c r)
    (hη4 : packetEta s c ≤ 1 / 4) (m : ℕ) {y₀ : ℝ} (hy : |y₀| ≤ 1) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 2) :
    ‖(σ ^ m * (deriv (packetF s r) σ * packetG s r σ
          - deriv (packetG s r) σ * packetF s r σ))
        * (((packetF s r σ + ((y₀ : ℝ) : ℂ) * packetG s r σ) ^ 2)⁻¹)
      - (σ ^ m * ((2 * σ) * (-2 * σ) - (-2) * (1 + σ ^ 2)))
          * ((((1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ)) ^ 2)⁻¹)‖
      ≤ 2 ^ m * (144 * (19 * packetEta s c) + 338 * packetEta s c) := by
  have hη0 : 0 ≤ packetEta s c := packetEta_nonneg s h.c_pos
  have hns : ‖σ‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hσ
  have hσ2 : ‖σ‖ ≤ 2 := le_of_eq hns
  have hmodel : (1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ)
      = 1 - 2 * ((y₀ : ℝ) : ℂ) * σ + σ ^ 2 := by ring
  -- the model's modulus on the contour
  have hblow : (1 : ℝ) ≤ ‖(1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ)‖ := by
    rw [hmodel]
    exact model_norm_boundary hy hns
  have hbhigh : ‖(1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ)‖ ≤ 9 := by
    rw [hmodel]
    have h1 : ‖(1 : ℂ) - 2 * ((y₀ : ℝ) : ℂ) * σ + σ ^ 2‖
        ≤ ‖(1 : ℂ)‖ + ‖2 * ((y₀ : ℝ) : ℂ) * σ‖ + ‖σ ^ 2‖ := by
      have s1 := norm_add_le ((1 : ℂ) - 2 * ((y₀ : ℝ) : ℂ) * σ) (σ ^ 2)
      have s2 := norm_sub_le (1 : ℂ) (2 * ((y₀ : ℝ) : ℂ) * σ)
      linarith
    have hy2 : ‖2 * ((y₀ : ℝ) : ℂ) * σ‖ = 2 * |y₀| * 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hns]
      norm_num
    have hs2 : ‖σ ^ 2‖ = 4 := by rw [norm_pow, hns]; norm_num
    rw [hy2, hs2, norm_one] at h1
    nlinarith [abs_nonneg y₀]
  -- the data bounds
  have hab : ‖(packetF s r σ + ((y₀ : ℝ) : ℂ) * packetG s r σ)
      - ((1 + σ ^ 2) + ((y₀ : ℝ) : ℂ) * (-2 * σ))‖ ≤ packetEta s c := by
    rw [hmodel]
    exact norm_packet_sub_model_le h (y := y₀) (σ := σ) (by linarith [abs_nonneg y₀])
      (by linarith)
  have hAB : ‖(deriv (packetF s r) σ * packetG s r σ
        - deriv (packetG s r) σ * packetF s r σ)
      - ((2 * σ) * (-2 * σ) - (-2) * (1 + σ ^ 2))‖ ≤ 19 * packetEta s c := by
    have hcp := norm_criticalPoly_pencil_le h (by linarith) hσ2
    have hrw : (deriv (packetF s r) σ * packetG s r σ
          - deriv (packetG s r) σ * packetF s r σ)
        - ((2 * σ) * (-2 * σ) - (-2) * (1 + σ ^ 2))
        = -(criticalPoly (packetF s r) (packetG s r) (deriv (packetF s r))
            (deriv (packetG s r)) σ - 2 * (σ ^ 2 - 1)) := by
      rw [criticalPoly]
      ring
    rw [hrw, norm_neg]
    exact hcp
  have hB : ‖(2 * σ) * (-2 * σ) - (-2) * (1 + σ ^ 2)‖ ≤ 10 := by
    have hrw : (2 * σ) * (-2 * σ) - (-2) * (1 + σ ^ 2) = 2 - 2 * σ ^ 2 := by ring
    rw [hrw]
    have h1 : ‖(2 : ℂ) - 2 * σ ^ 2‖ ≤ ‖(2 : ℂ)‖ + ‖2 * σ ^ 2‖ := norm_sub_le _ _
    have h2 : ‖(2 : ℂ) * σ ^ 2‖ = 8 := by
      rw [norm_mul, norm_pow, hns]
      norm_num
    have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, h3] at h1
    linarith
  exact norm_deriv_integrand_sub_le m hns hη0 hη4 (by linarith) hblow hbhigh hab hAB hB

/-- **`eq:mobius-symmetric-bounds`, `e₁' = 2 + O(E^{1/2})` for the named symbol.** -/
theorem norm_powerSumDeriv_pencil_one_le {c r : ℝ} (h : PacketHyp s c r)
    (hη4 : packetEta s c ≤ 1 / 4) {y₀ : ℝ} (hy : |y₀| ≤ 1) :
    ‖powerSumDeriv (packetF s r) (packetG s r) (deriv (packetF s r)) (deriv (packetG s r)) 1
        ((y₀ : ℝ) : ℂ) - 2‖
      ≤ 2 * (2 ^ 1 * (144 * (19 * packetEta s c) + 338 * packetEta s c)) := by
  have hηlt : packetEta s c < 1 := by linarith
  refine norm_powerSumDeriv_one_sub_le hy ?_ ?_ ?_
  · exact circleIntegrable_of_ne 1
      ((differentiable_packetF s r).continuous.continuousOn)
      ((differentiable_packetG s r).continuous.continuousOn)
      ((analyticOnNhd_packetF s r).deriv.continuousOn.mono (Set.subset_univ _))
      ((analyticOnNhd_packetG s r).deriv.continuousOn.mono (Set.subset_univ _))
      fun σ hσ => packet_ne_zero_on_sphere h hηlt hy hσ
  · exact circleIntegrable_of_ne 1 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      fun σ hσ => model_ne_zero_on_sphere hy hσ
  · exact fun σ hσ => norm_deriv_integrand_pencil_le h hη4 1 hy hσ

/-- **`eq:mobius-symmetric-bounds`, the second power sum's derivative for the named symbol.**
Together with `SymmetricDerivative.norm_esymm_two_deriv_le` and the undifferentiated `e₁`
bound, this is the `e₂' = O(E^{1/2})` clause. -/
theorem norm_powerSumDeriv_pencil_two_le {c r : ℝ} (h : PacketHyp s c r)
    (hη4 : packetEta s c ≤ 1 / 4) {y₀ : ℝ} (hy : |y₀| ≤ 1) :
    ‖powerSumDeriv (packetF s r) (packetG s r) (deriv (packetF s r)) (deriv (packetG s r)) 2
        ((y₀ : ℝ) : ℂ) - 8 * ((y₀ : ℝ) : ℂ)‖
      ≤ 2 * (2 ^ 2 * (144 * (19 * packetEta s c) + 338 * packetEta s c)) := by
  have hηlt : packetEta s c < 1 := by linarith
  have hmodel := powerSumDeriv_model_two hy
  rw [← hmodel]
  refine norm_powerSumDeriv_sub_le 2 ?_ ?_ ?_
  · exact circleIntegrable_of_ne 2
      ((differentiable_packetF s r).continuous.continuousOn)
      ((differentiable_packetG s r).continuous.continuousOn)
      ((analyticOnNhd_packetF s r).deriv.continuousOn.mono (Set.subset_univ _))
      ((analyticOnNhd_packetG s r).deriv.continuousOn.mono (Set.subset_univ _))
      fun σ hσ => packet_ne_zero_on_sphere h hηlt hy hσ
  · exact circleIntegrable_of_ne 2 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      fun σ hσ => model_ne_zero_on_sphere hy hσ
  · exact fun σ hσ => norm_deriv_integrand_pencil_le h hη4 2 hy hσ

end SESymbol

end NewtonBoundary
