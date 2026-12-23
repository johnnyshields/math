/-
# The microscopic edge limit survives an `O(1/n)` relative perturbation

`../shields-2026-exterior-sinc-hierarchies.tex`, §5 `lem:weighted-divdiff`,
`eq:weighted-sinc`, and through them §7 `thm:hierarchy`, `eq:staircase-sinc`.

`Sinhc.tendsto_edgeRatio_exact` proves the sinc limit outright for the exact
exponential model, with no error term.  The paper's true profile is
`Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))`, which is that model times `1 + ε_n(w)`
with `sup_{|w| ≤ C/n}|ε_n| = O(n^{-1})`; the derivative bound
`sup|ε_n'| = O(1)` follows by Cauchy's estimate on the disk of radius `2C/n`.
That step is quantitative complex analysis, not stationary phase, and Mathlib
carries the estimate: `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`.

This module closes it.  With `Φ_n = A_n e^{-c_n w}(1+ε_n)`,

* `deriv_perturbed` computes `Φ_n'(0) = A_n(-c_n(1+ε_n(0)) + ε_n'(0))`;
* `norm_deriv_le_of_closedBall` turns the `O(n^{-1})` sup bound on the disk of
  radius `R/n` into `|ε_n'(0)| ≤ K/R`, uniformly in `n` — this is where Cauchy
  enters, and it is the only place;
* `oddQuot_ratio_eq` writes the ratio `Q_n(w_n)/Q_n(0)` as
  \[
    \frac{p_c}{p_n}\cdot
      \frac{\operatorname{sinhc}(c_nw_n)-\delta_n/(2c_nw_n)}
           {1+\varepsilon_n(0)-\varepsilon_n'(0)/c_n},
    \qquad
    \delta_n=e^{-c_nw_n}\varepsilon_n(w_n)-e^{c_nw_n}\varepsilon_n(-w_n);
  \]
* `tendsto_perturbedEdgeRatio` takes the limit.  On the imaginary axis
  `|e^{\pm c_nw_n}| = 1`, so `|δ_n| ≤ 2K/n`, while `c_nw_n → i\pi\sqrt{λ/𝒞}`
  is a nonzero constant, so `δ_n/(2c_nw_n) → 0`; and `c_n → ∞` kills
  `ε_n'(0)/c_n`.  What is left is `Sinhc.tendsto_sinhc_edgeHeight`.

**What this closes.**  The perturbation step of `eq:weighted-sinc`, as a theorem
about any profile presented in that form.  The two inputs it names — analyticity
of `ε_n` on `|w| ≤ R/n` and the sup bound `K/n` there — are supplied for the
paper's own `ψ` and `H` in `TrueProfile`, whose
`tendsto_trueProfileEdgeRatio` is this limit for the true `Φ_n`.

The genuinely absent item is elsewhere: §6 `thm:exterior-cluster` (iii) needs the
`k`-fold residue decomposition, a combinatorial step `RankOneExterior` avoids only
by staying at `k = 1`.  That is recorded in `MathlibGaps`; it is not this.  Neither
is a steepest-descent estimate — no saddle point, Laplace method or stationary
phase occurs anywhere in the paper's proofs.

Sorry-free and axiom-clean.
-/
import ExtSinc.Sinhc

open Filter Topology Metric

namespace ExtSinc

/-! ### The symmetrized divided difference of a general profile -/

/-- **Paper §5 `lem:weighted-divdiff` for an arbitrary profile.**  The weighted
symmetrized divided difference `Q(w) = −(Φ(w) − Φ(−w))/(2κ p w)`, with the
removable value at `w = 0` filled in — the same treatment `sinhc` gets, and what
makes the critical value `Q(0)` of `eq:weighted-critical` a value rather than a
limit. -/
noncomputable def oddQuot (kappa : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 0 then -(1 / ((kappa : ℂ) * p)) * deriv Φ 0
  else -(1 / (2 * (kappa : ℂ) * p)) * ((Φ w - Φ (-w)) / w)

@[simp] theorem oddQuot_zero (kappa : ℝ) (p : ℂ) (Φ : ℂ → ℂ) :
    oddQuot kappa p Φ 0 = -(1 / ((kappa : ℂ) * p)) * deriv Φ 0 := by
  rw [oddQuot, ite_eq_left rfl]

/-- On the exponential model the general divided difference is the one of
`Sinhc.weightedQuot`. -/
theorem oddQuot_exp (kappa : ℝ) (A c p : ℂ) {w : ℂ} (hw : w ≠ 0) :
    oddQuot kappa p (fun z => A * Complex.exp (-(c * z))) w = weightedQuot kappa A c p w := by
  have hneg : -(c * -w) = c * w := by ring
  rw [oddQuot, ite_eq_right hw, weightedQuot, hneg]

/-! ### The perturbed profile and its derivative at the critical point -/

/-- **Paper §5.**  The true profile written as its exponential model times
`1 + ε`: `Φ(w) = A e^{-cw}(1 + ε(w))`. -/
noncomputable def perturbed (A c : ℂ) (ε : ℂ → ℂ) (w : ℂ) : ℂ :=
  A * Complex.exp (-(c * w)) * (1 + ε w)

@[simp] theorem perturbed_apply (A c : ℂ) (ε : ℂ → ℂ) (w : ℂ) :
    perturbed A c ε w = A * Complex.exp (-(c * w)) * (1 + ε w) := rfl

/-- The critical value carries the perturbation and its derivative:
`Φ'(0) = A(-c(1+ε(0)) + ε'(0))`. -/
theorem hasDerivAt_perturbed {A c : ℂ} {ε : ℂ → ℂ} {e' : ℂ} (hε : HasDerivAt ε e' 0) :
    HasDerivAt (perturbed A c ε) (A * (-c * (1 + ε 0) + e')) 0 := by
  have hmul0 : HasDerivAt (fun w : ℂ => c * w) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have hlin : HasDerivAt (fun w : ℂ => -(c * w)) (-c) 0 := hmul0.neg
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-(c * w))) (-c) 0 := by
    have h := hlin.cexp
    simp only [mul_zero, neg_zero, Complex.exp_zero, one_mul] at h
    exact h
  have hmodel : HasDerivAt (fun w : ℂ => A * Complex.exp (-(c * w))) (A * -c) 0 :=
    hexp.const_mul A
  have hone : HasDerivAt (fun w : ℂ => 1 + ε w) e' 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hε
    rw [zero_add] at h
    exact h
  have hmul := hmodel.mul hone
  simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hmul
  rw [show A * -c * (1 + ε 0) + A * e' = A * (-c * (1 + ε 0) + e') from by ring] at hmul
  exact hmul

theorem deriv_perturbed {A c : ℂ} {ε : ℂ → ℂ} (hε : DifferentiableAt ℂ ε 0) :
    deriv (perturbed A c ε) 0 = A * (-c * (1 + ε 0) + deriv ε 0) :=
  (hasDerivAt_perturbed hε.hasDerivAt).deriv

/-! ### Cauchy's estimate on the shrinking disk

**The `O(1)` here is tight, and no statement may replace it by `o(1)`.**  For the
paper's own profile `ε_n'(0)` equals `ψ''(0) + ∂_tH(τ,p_c)/H(τ,p_c)`, which carries
no `n` at all, so `sup|ε_n'|` is bounded away from zero as well as above.  A
strengthening that made the derivative small would be false, not merely unproved.

The one analytic input.  A perturbation analytic on `|w| ≤ r` and bounded there by
`M` has `|ε'(0)| ≤ M/r`; along `r = R/n`, `M = K/n` the two `n`'s cancel and the
derivative bound is `K/R`, uniform in `n`.  That uniformity is the whole point:
it is what makes `ε_n'(0)/c_n → 0` once `c_n → ∞`. -/

/-- **Cauchy's estimate**, in the closed-ball form this development supplies. -/
theorem norm_deriv_le_of_closedBall {ε : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ ε (closedBall 0 r))
    (hb : ∀ z ∈ closedBall (0 : ℂ) r, ‖ε z‖ ≤ M) :
    ‖deriv ε 0‖ ≤ M / r := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ⟨?_, ?_⟩
    (fun z hz => hb z (sphere_subset_closedBall hz))
  · exact hd.mono ball_subset_closedBall
  · rw [closure_ball (0 : ℂ) hr.ne']
    exact hd.continuousOn

/-- Analyticity on a closed ball gives differentiability at its center. -/
theorem differentiableAt_of_closedBall {ε : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ ε (closedBall 0 r)) : DifferentiableAt ℂ ε 0 :=
  (hd.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))

/-! ### The ratio -/

/-- The perturbation the odd part picks up:
`δ = e^{-cw}ε(w) − e^{cw}ε(−w)`. -/
noncomputable def oddDefect (c : ℂ) (ε : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp (-(c * w)) * ε w - Complex.exp (c * w) * ε (-w)

/-- **The ratio, in closed form.**  `Q(w)/Q(0)` for the perturbed profile is the
model's `sinhc` corrected by the defect and by the perturbation of the critical
value.  The critical-value factor `1 + ε(0) - ε'(0)/c` needs no nonvanishing
hypothesis: where it vanishes both sides are zero. -/
theorem oddQuot_ratio_eq {kappa : ℝ} (hkappa : kappa ≠ 0) {A c p pc w : ℂ}
    {ε : ℂ → ℂ} (hε : DifferentiableAt ℂ ε 0)
    (hA : A ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) (hpc : pc ≠ 0) (hw : w ≠ 0) :
    oddQuot kappa p (perturbed A c ε) w / oddQuot kappa pc (perturbed A c ε) 0
      = pc / p * ((sinhc (c * w) - oddDefect c ε w / (2 * (c * w)))
          / (1 + ε 0 - deriv ε 0 / c)) := by
  have hk : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hcw : c * w ≠ 0 := mul_ne_zero hc hw
  -- the odd part of the perturbed profile
  have hodd : perturbed A c ε w - perturbed A c ε (-w)
      = A * (-2 * Complex.sinh (c * w) + oddDefect c ε w) := by
    have hs : Complex.sinh (c * w)
        = (Complex.exp (c * w) - Complex.exp (-(c * w))) / 2 := rfl
    rw [perturbed_apply, perturbed_apply, oddDefect,
      show -(c * -w) = c * w from by ring, hs]
    ring
  -- the critical value
  have hd0 : deriv (perturbed A c ε) 0 = A * (-c) * (1 + ε 0 - deriv ε 0 / c) := by
    rw [deriv_perturbed hε]
    field_simp
    ring
  have hnum : oddQuot kappa p (perturbed A c ε) w
      = -(1 / (2 * (kappa : ℂ) * p))
        * ((A * (-2 * Complex.sinh (c * w) + oddDefect c ε w)) / w) := by
    rw [oddQuot, ite_eq_right hw, hodd]
  have hcrit : oddQuot kappa pc (perturbed A c ε) 0
      = -(1 / ((kappa : ℂ) * pc)) * (A * (-c) * (1 + ε 0 - deriv ε 0 / c)) := by
    rw [oddQuot_zero, hd0]
  rw [hnum, hcrit, sinhc_of_ne hcw]
  field_simp
  ring

/-! ### The limit

The scaled height `n y_n` converges, which is what places `w_n` inside the disk
`|w| ≤ R/n` on which `ε_n` is controlled. -/

/-- The chart height is `√(λ/(κ p_c²))/n` to leading order. -/
theorem tendsto_nat_mul_edgeHeight {pc kappa lam : ℝ} (hpc : 0 < pc) (hkappa : 0 < kappa) :
    Tendsto (fun n : ℕ => (n : ℝ) * edgeHeight pc kappa lam n) atTop
      (nhds (Real.sqrt (lam / (kappa * pc * pc)))) := by
  have hEq : (fun n : ℕ => (n : ℝ) * edgeHeight pc kappa lam n)
      =ᶠ[atTop] fun n : ℕ => Real.sqrt (lam / (kappa * pc * (pc - lam / (n : ℝ) ^ 2))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [edgeHeight]
    field_simp
  refine Tendsto.congr' hEq.symm ?_
  have hlim : Tendsto (fun n : ℕ => kappa * pc * (pc - lam / (n : ℝ) ^ 2)) atTop
      (nhds (kappa * pc * pc)) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_lam_div_sq lam))
  exact (Real.continuous_sqrt.tendsto _).comp
    (tendsto_const_nhds.div hlim (by positivity : (0 : ℝ) < kappa * pc * pc).ne')

/-- The edge argument is positive to the right of the edge. -/
theorem edgeArg_pos {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) : 0 < edgeArg C lam := by
  rw [edgeArg]
  exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

/-- The exponential of a purely imaginary number has unit modulus, which is what
makes the defect bound `|δ_n| ≤ 2K/n` hold with no growth from `e^{\pm c_nw_n}`. -/
private theorem norm_exp_eq_one_of_re_zero {z : ℂ} (hz : z.re = 0) :
    ‖Complex.exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

/-- **Paper §5 `eq:weighted-sinc`, §7 `thm:hierarchy` — the perturbation step.**
Let `Φ_n(w) = A_n e^{-N_nw/τ}(1 + ε_n(w))` with `ε_n` analytic on `|w| ≤ R/n` and
bounded by `K/n` there.  Then the divided-difference ratio of
`lem:weighted-divdiff` along the edge scaling `p = p_c − λ/n²` converges to the
microscopic profile, exactly as it does for the exact exponential model.

The `O(n^{-1})` sup bound is the paper's Cauchy estimate; nothing else about
`ψ` or `H` enters, and no stationary-phase or Laplace-method input is used. -/
theorem tendsto_perturbedEdgeRatio
    {pc tau kappa : ℝ} (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa)
    (alpha : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {A : ℕ → ℂ} (hA : ∀ n, A n ≠ 0)
    {ε : ℕ → ℂ → ℂ} {R K : ℝ} (hR : 0 < R)
    (hRlam : Real.sqrt (lam / (kappa * pc * pc)) < R)
    (hdiff : ∀ n : ℕ, 0 < n → DifferentiableOn ℂ (ε n) (closedBall 0 (R / (n : ℝ))))
    (hbnd : ∀ n : ℕ, 0 < n → ∀ z ∈ closedBall (0 : ℂ) (R / (n : ℝ)),
      ‖ε n z‖ ≤ K / (n : ℝ)) :
    Tendsto (fun n : ℕ =>
        oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
            (perturbed (A n) (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) (ε n))
            (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
          / oddQuot kappa ((pc : ℝ) : ℂ)
            (perturbed (A n) (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) (ε n)) 0)
      atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hpcC : ((pc : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpc.ne'
  set Larg := edgeArg (scaleConst pc tau (2 * kappa)) lam with hLargdef
  have hCpos : 0 < scaleConst pc tau (2 * kappa) := by
    rw [scaleConst_kappa]; positivity
  have hLargpos : 0 < Larg := edgeArg_pos hCpos hlam
  have hyn : ∀ n : ℕ, 0 ≤ edgeHeight pc kappa lam n := fun n => by
    rw [edgeHeight]; positivity
  -- the scaled heights
  have hscaled : Tendsto (fun n : ℕ =>
      ((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau) atTop (nhds Larg) :=
    tendsto_edgeHeight_scaled hpc htau hkappa hlam.le alpha
  have hnmul := tendsto_nat_mul_edgeHeight (lam := lam) hpc hkappa
  have hinside : ∀ᶠ n : ℕ in atTop, (n : ℝ) * edgeHeight pc kappa lam n < R :=
    hnmul.eventually_lt_const hRlam
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * edgeHeight pc kappa lam n :=
    hnmul.eventually_const_lt (Real.sqrt_pos.mpr (by positivity))
  -- the cast identity that turns `c_n w_n` into the real scaled height times `I`
  have hcw : ∀ n : ℕ, (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
        * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
      = ((((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau : ℝ) : ℂ) * Complex.I := by
    intro n; push_cast; ring
  -- (d) the perturbation at the critical point vanishes
  have hε0 : Tendsto (fun n : ℕ => ε n 0) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact hbnd n hn 0 (by simpa using le_of_lt (div_pos hR hnR))
  -- (e) Cauchy's estimate, and the derivative term
  have hderiv : ∀ n : ℕ, 0 < n → ‖deriv (ε n) 0‖ ≤ K / R := by
    intro n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpos : (0 : ℝ) < R / n := by positivity
    calc ‖deriv (ε n) 0‖ ≤ (K / n) / (R / n) :=
          norm_deriv_le_of_closedBall hrpos (hdiff n hn) (hbnd n hn)
      _ = K / R := by field_simp
  have hcto : Tendsto (fun n : ℕ => ((n : ℝ) + alpha) / tau) atTop atTop :=
    Filter.Tendsto.atTop_div_const htau
      (tendsto_atTop_add_const_right _ alpha tendsto_natCast_atTop_atTop)
  have hdc : Tendsto (fun n : ℕ =>
      deriv (ε n) 0 / (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (hcto.const_div_atTop (K / R))
    filter_upwards [eventually_gt_atTop 0, hcto.eventually_gt_atTop 0] with n hn hcpos
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
    gcongr
    exact hderiv n hn
  -- (c) the defect
  have hdefect : Tendsto (fun n : ℕ =>
      oddDefect (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) (ε n)
          (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
        / (2 * ((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
            * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)))) atTop (nhds 0) := by
    have hg : Tendsto (fun n : ℕ =>
        2 * (K / (n : ℝ))
          / (2 * |((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau|)) atTop (nhds 0) := by
      have hnum : Tendsto (fun n : ℕ => 2 * (K / (n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat K).const_mul (2 : ℝ)
      have hden : Tendsto (fun n : ℕ =>
          2 * |((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau|) atTop
          (nhds (2 * |Larg|)) :=
        (hscaled.abs).const_mul 2
      have h := hnum.div hden (by positivity : (0 : ℝ) < 2 * |Larg|).ne'
      rw [zero_div] at h
      exact h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_ hg
    filter_upwards [eventually_gt_atTop 0, hinside, hpos] with n hn hin hp
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hyle : edgeHeight pc kappa lam n ≤ R / n := by
      rw [le_div_iff₀ hnR]; nlinarith [hin]
    have hmemw : (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
        ∈ closedBall (0 : ℂ) (R / (n : ℝ)) := by
      simp only [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hyn n)]
      exact hyle
    have hmemw' : (-(((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))
        ∈ closedBall (0 : ℂ) (R / (n : ℝ)) := by
      simpa using hmemw
    -- the two exponentials have unit modulus: the rate is purely imaginary
    have hre : (((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
        * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))).re = 0 := by
      rw [hcw n]; simp
    have hnorm1 : ‖Complex.exp (-((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
        * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)))‖ = 1 :=
      norm_exp_eq_one_of_re_zero (by rw [Complex.neg_re, hre, neg_zero])
    have hnorm2 : ‖Complex.exp (((((n : ℝ) + alpha) / tau : ℝ) : ℂ)
        * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))‖ = 1 :=
      norm_exp_eq_one_of_re_zero hre
    have hnumle : ‖oddDefect (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) (ε n)
        (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * (K / n) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hnorm1, hnorm2, one_mul, one_mul]
      have h1 := hbnd n hn _ hmemw
      have h2 := hbnd n hn _ hmemw'
      linarith
    rw [norm_div, norm_mul, hcw n, Complex.norm_two, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    gcongr
  -- (b) the model's sinc factor
  have hsinhc : Tendsto (fun n : ℕ =>
      sinhc (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
        * 0 + sinhc ((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
          * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))) atTop
      (nhds ((Real.sinc Larg : ℝ) : ℂ)) := by
    simp only [mul_zero, zero_add]
    have h := tendsto_sinhc_edgeHeight (pc := pc) (tau := tau) (kappa := kappa)
      (lam := lam) hpc htau hkappa hlam.le alpha
    refine h.congr fun n => ?_
    rw [hcw n]
  -- (a) the prefactor
  have hpref : Tendsto (fun n : ℕ => ((pc : ℝ) : ℂ) / ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ))
      atTop (nhds 1) := by
    have hden : Tendsto (fun n : ℕ => ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)) atTop
        (nhds ((pc : ℝ) : ℂ)) := by
      have : Tendsto (fun n : ℕ => (pc - lam / (n : ℝ) ^ 2 : ℝ)) atTop (nhds pc) := by
        simpa using tendsto_const_nhds.sub (tendsto_lam_div_sq lam)
      exact (Complex.continuous_ofReal.tendsto _).comp this
    have := (tendsto_const_nhds (x := ((pc : ℝ) : ℂ)) (f := atTop (α := ℕ))).div hden hpcC
    rwa [div_self hpcC] at this
  -- assemble
  have hlimit : Tendsto (fun n : ℕ =>
      ((pc : ℝ) : ℂ) / ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
        * ((sinhc ((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
              * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))
            - oddDefect (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) (ε n)
                (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
              / (2 * ((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
                  * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))))
          / (1 + ε n 0 - deriv (ε n) 0 / (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ))))
      atTop (nhds ((Real.sinc Larg : ℝ) : ℂ)) := by
    have hnum := (by simpa using hsinhc :
      Tendsto (fun n : ℕ => sinhc ((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)
        * (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I))) atTop
        (nhds ((Real.sinc Larg : ℝ) : ℂ))).sub hdefect
    have hden : Tendsto (fun n : ℕ =>
        1 + ε n 0 - deriv (ε n) 0 / (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hε0).sub hdc
    have := hpref.mul (hnum.div hden (by norm_num))
    simpa using this
  have hppos : ∀ᶠ n : ℕ in atTop, 0 < pc - lam / (n : ℝ) ^ 2 := by
    have hlim : Tendsto (fun n : ℕ => pc - lam / (n : ℝ) ^ 2) atTop (nhds pc) := by
      simpa using tendsto_const_nhds.sub (tendsto_lam_div_sq lam)
    exact hlim.eventually_const_lt hpc
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hpos, hcto.eventually_gt_atTop 0, hppos]
    with n hn hp hcpos hppos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hypos : 0 < edgeHeight pc kappa lam n := by nlinarith [hp]
  have hwne : (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hypos.ne') Complex.I_ne_zero
  have hcne : ((((((n : ℝ) + alpha) / tau : ℝ)) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hcpos.ne'
  have hpne : (((pc - lam / (n : ℝ) ^ 2 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hppos.ne'
  have hrpos : (0 : ℝ) < R / n := by positivity
  exact (oddQuot_ratio_eq hkappa.ne'
    (differentiableAt_of_closedBall hrpos (hdiff n hn))
    (hA n) hcne hpne hpcC hwne).symm

/-- **The perturbation theorem is not vacuous.**  `ε_n = id` meets its hypotheses
with `K = R` on every disk, and is a genuine perturbation rather than a
reparametrization of the model: `ε_n'(0) = 1 ≠ 0`, so the critical value
`Φ_n'(0) = A_n(1 - c_n)` is not the model's `-A_nc_n`.  The radius `R` is free, so
this holds at every `λ > 0`. -/
theorem tendsto_perturbedEdgeRatio_id
    {pc tau kappa : ℝ} (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa)
    (alpha : ℝ) {lam : ℝ} (hlam : 0 < lam) {A : ℕ → ℂ} (hA : ∀ n, A n ≠ 0)
    {R : ℝ} (hR : 0 < R) (hRlam : Real.sqrt (lam / (kappa * pc * pc)) < R) :
    Tendsto (fun n : ℕ =>
        oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
            (perturbed (A n) (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) id)
            (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
          / oddQuot kappa ((pc : ℝ) : ℂ)
            (perturbed (A n) (((((n : ℝ) + alpha) / tau : ℝ)) : ℂ) id) 0)
      atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) :=
  tendsto_perturbedEdgeRatio (ε := fun _ => id) (K := R) hpc htau hkappa alpha hlam hA
    hR hRlam (fun _ _ => differentiable_id.differentiableOn)
    (fun _ _ z hz => by simpa using mem_closedBall_zero_iff.mp hz)

end ExtSinc
