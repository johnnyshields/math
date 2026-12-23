/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.SincComplex
import ExtSinc.Sinc

/-!
# The limiting profile in the parameter `λ`

`SincComplex` proves the Hurwitz count for `csinc` in its own variable `s`, where the lattice
zeros sit at `jπ`.  §7 `thm:hierarchy` of `../shields-2026-exterior-sinc-hierarchies.tex` counts
in the *parameter* `λ` instead — "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`" — and the limit
there is
\[
  \lambda\longmapsto\operatorname{sinc}\bigl(\pi\sqrt{\lambda/\mathcal C_r}\bigr),
\]
whose zeros are the `j^2\mathcal C_r`.  The paper justifies simplicity in one clause: "`sinc` has
simple zeros at the `jπ` and `λ ↦ π√(λ/𝒞_r)` has nonvanishing derivative there".  This module
carries that change of variable.

The square root is the one genuine wrinkle, and it is not a branch problem: `csinc(πs)` depends on
`s` only through `s²` (`SincComplex.csinc_pi_mul_congr_sq`), so the profile is single-valued
whatever root is taken.  What a *branch* buys is analyticity, which Hurwitz needs, so the
principal one is used — `√z = exp((log z)/2)`, analytic on the slit plane, which is where the
profile is analytic and where `λ = 0` is excluded.  Excluding the origin is not a restriction: the
profile's zeros are the `j²𝒞` with `j ≥ 1`, and `λ = 0` is not among them.

## Main results

* `csqrtP` — the principal square root, with `csqrtP_sq`, `csqrtP_ofReal_of_pos`,
  `analyticAt_csqrtP`, `deriv_csqrtP`.
* `edgeProfile` — the limit as a function of `λ`, and `edgeProfile_ofReal_of_pos`, which is
  `Real.sinc (edgeArg 𝒞 λ)`, the value `TrueProfile.tendsto_morseProfileEdgeRatio` converges to.
* `edgeProfile_eq_zero_iff` — **its zeros are exactly the `j²𝒞`, `j ≥ 1`**.
* `deriv_edgeProfile_ne_zero` — **and each is simple**.
* `edgeProfile_ne_zero_of_mem_closedBall` — a window of radius below `(2j-1)𝒞` isolates its zero.
* `eventually_zero_count_edgeProfile` — **the paper's "exactly `N₀` scaled zeros with
  `0 ≤ λ ≤ M`"**, in the parameter, over a uniform hypothesis.

Sorry-free.
-/

open Filter Topology Complex

namespace ExtSinc

/-! ### The principal square root -/

/-- The principal square root, `exp((log z)/2)`.  Analytic on the slit plane, which is what
Hurwitz needs; `SincComplex.csinc_pi_mul_congr_sq` is what makes the *choice* immaterial to the
profile's value. -/
noncomputable def csqrtP (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

theorem csqrtP_sq {z : ℂ} (hz : z ≠ 0) : csqrtP z ^ 2 = z := by
  rw [csqrtP, ← Complex.exp_nat_mul]
  norm_num
  rw [mul_div_cancel₀ _ (two_ne_zero), Complex.exp_log hz]

theorem csqrtP_ne_zero (z : ℂ) : csqrtP z ≠ 0 := Complex.exp_ne_zero _

/-- On the positive reals the principal root is the real one. -/
theorem csqrtP_ofReal_of_pos {x : ℝ} (hx : 0 < x) : csqrtP (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hlog : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := (Complex.ofReal_log hx.le).symm
  rw [csqrtP, hlog,
    show (((Real.log x : ℝ) : ℂ) / 2) = (((Real.log x / 2 : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

theorem analyticAt_csqrtP {z : ℂ} (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ csqrtP z :=
  ((analyticAt_clog hz).div_const).cexp

theorem hasDerivAt_csqrtP {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt csqrtP (csqrtP z / (2 * z)) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlog : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log hz
  have h := (hlog.div_const 2).cexp
  refine h.congr_deriv ?_
  rw [csqrtP]
  field_simp

theorem deriv_csqrtP_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    csqrtP z / (2 * z) ≠ 0 :=
  div_ne_zero (csqrtP_ne_zero z) (mul_ne_zero two_ne_zero (Complex.slitPlane_ne_zero hz))

/-! ### The profile in the parameter -/

variable {C : ℝ}

/-- **The limiting profile of `eq:staircase-sinc`, as a function of `λ`.**  On the positive reals
this is `sinc(π√(λ/𝒞))`, the value `TrueProfile.tendsto_morseProfileEdgeRatio` converges to. -/
noncomputable def edgeProfile (C : ℝ) (lam : ℂ) : ℂ :=
  csinc ((Real.pi : ℂ) * csqrtP (lam / (C : ℂ)))

theorem edgeProfile_ofReal_of_pos (hC : 0 < C) {x : ℝ} (hx : 0 < x) :
    edgeProfile C (x : ℂ) = ((Real.sinc (edgeArg C x) : ℝ) : ℂ) := by
  have hdiv : ((x : ℂ) / (C : ℂ)) = ((x / C : ℝ) : ℂ) := by push_cast; ring
  rw [edgeProfile, hdiv, csqrtP_ofReal_of_pos (div_pos hx hC), ← Complex.ofReal_mul,
    csinc_ofReal, edgeArg]

/-- The disk of radius `‖a‖` about a positive real `a` sits in the slit plane. -/
theorem mem_slitPlane_of_dist_lt {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z - (a : ℂ)‖ < a) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  have hsq : (z.re - a) ^ 2 + z.im ^ 2 < a ^ 2 := by
    have h1 : ‖z - (a : ℂ)‖ ^ 2 < a ^ 2 := by
      have := sq_lt_sq' (by linarith [norm_nonneg (z - (a : ℂ))]) hz
      linarith [this]
    have h2 : ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    linarith [h2 ▸ h1]
  rw [him] at hsq
  nlinarith

/-! ### The zeros -/

/-- **The profile's zeros are exactly the `j²𝒞`.**  `csinc(πs) = 0` forces `s` to be a nonzero
integer, and `s² = λ/𝒞`. -/
theorem edgeProfile_eq_zero_iff (hC : 0 < C) {lam : ℂ} (hlam : lam ∈ Complex.slitPlane) :
    edgeProfile C lam = 0 ↔ ∃ j : ℤ, j ≠ 0 ∧ lam = ((j : ℂ) ^ 2) * (C : ℂ) := by
  have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hl0 : lam ≠ 0 := Complex.slitPlane_ne_zero hlam
  have hq0 : lam / (C : ℂ) ≠ 0 := div_ne_zero hl0 hC0
  constructor
  · intro h
    obtain ⟨j, hj, hzj⟩ := csinc_eq_zero_iff.1 h
    refine ⟨j, hj, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs : csqrtP (lam / (C : ℂ)) = (j : ℂ) := by
      refine mul_left_cancel₀ hpi ?_
      rw [hzj]; ring
    have hsq := csqrtP_sq hq0
    rw [hs] at hsq
    field_simp at hsq
    exact hsq.symm
  · rintro ⟨j, hj, rfl⟩
    have hq : ((j : ℂ) ^ 2 * (C : ℂ)) / (C : ℂ) = ((j : ℂ)) ^ 2 := by
      field_simp
    have hj0 : ((j : ℂ)) ≠ 0 := Int.cast_ne_zero.mpr hj
    -- the root of `j²` is `±j`, and the profile does not see the sign
    have hroot : csqrtP (((j : ℂ) ^ 2 * (C : ℂ)) / (C : ℂ)) ^ 2 = ((j : ℂ)) ^ 2 := by
      rw [csqrtP_sq (by rw [hq]; exact pow_ne_zero 2 hj0), hq]
    rw [edgeProfile, csinc_pi_mul_congr_sq hroot]
    exact csinc_eq_zero_iff.2 ⟨j, hj, by ring⟩

/-- **Each zero is simple.**  `csinc` has a simple zero at `jπ`, and the chart
`λ ↦ π√(λ/𝒞)` has nonvanishing derivative there — the paper's own two clauses. -/
theorem deriv_edgeProfile_ne_zero (hC : 0 < C) {j : ℤ} (hj : j ≠ 0) :
    deriv (edgeProfile C) (((j : ℂ) ^ 2) * (C : ℂ)) ≠ 0 := by
  set lam : ℂ := ((j : ℂ) ^ 2) * (C : ℂ) with hlamdef
  have hC0 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hj0 : ((j : ℂ)) ≠ 0 := Int.cast_ne_zero.mpr hj
  have hjr : (0 : ℝ) < (j : ℝ) ^ 2 := by
    have : ((j : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hj
    positivity
  have hlamR : lam = (((j : ℝ) ^ 2 * C : ℝ) : ℂ) := by rw [hlamdef]; push_cast; ring
  have hlamPos : (0 : ℝ) < (j : ℝ) ^ 2 * C := by positivity
  have hslit : lam ∈ Complex.slitPlane := by
    rw [hlamR]; exact Complex.ofReal_mem_slitPlane.mpr hlamPos
  have hq : lam / (C : ℂ) = (((j : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hlamdef]; push_cast; field_simp
  have hqslit : lam / (C : ℂ) ∈ Complex.slitPlane := by
    rw [hq]; exact Complex.ofReal_mem_slitPlane.mpr hjr
  have hs : csqrtP (lam / (C : ℂ)) = ((|(j : ℝ)| : ℝ) : ℂ) := by
    rw [hq, csqrtP_ofReal_of_pos hjr, Real.sqrt_sq_eq_abs]
  -- the chart and its derivative
  have hchart : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * csqrtP (z / (C : ℂ)))
      ((Real.pi : ℂ) * (csqrtP (lam / (C : ℂ)) / (2 * (lam / (C : ℂ))) * (C : ℂ)⁻¹)) lam := by
    have hdiv : HasDerivAt (fun z : ℂ => z / (C : ℂ)) ((C : ℂ)⁻¹) lam := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id lam).mul_const ((C : ℂ)⁻¹)
    exact ((hasDerivAt_csqrtP hqslit).comp lam hdiv).const_mul (Real.pi : ℂ)
  have hchart0 : (Real.pi : ℂ) * (csqrtP (lam / (C : ℂ)) / (2 * (lam / (C : ℂ))) * (C : ℂ)⁻¹)
      ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
    exact mul_ne_zero (deriv_csqrtP_ne_zero hqslit) (inv_ne_zero hC0)
  -- the outer map
  have habs : ((|(j : ℝ)| : ℝ) : ℂ) = ((|j| : ℤ) : ℂ) := by
    rw [← Int.cast_abs]
    push_cast
    norm_cast
  have hpt : (Real.pi : ℂ) * csqrtP (lam / (C : ℂ)) = ((|j| : ℤ) : ℂ) * (Real.pi : ℂ) := by
    rw [hs, habs]; ring
  have habs0 : (|j| : ℤ) ≠ 0 := by simpa using hj
  have houter : HasDerivAt csinc (deriv csinc (((|j| : ℤ) : ℂ) * (Real.pi : ℂ)))
      ((Real.pi : ℂ) * csqrtP (lam / (C : ℂ))) := by
    rw [hpt]
    exact (differentiable_csinc _).hasDerivAt
  have hcomp := houter.comp lam hchart
  have hcomp2 : HasDerivAt (edgeProfile C)
      (deriv csinc (((|j| : ℤ) : ℂ) * (Real.pi : ℂ))
        * ((Real.pi : ℂ) * (csqrtP (lam / (C : ℂ)) / (2 * (lam / (C : ℂ))) * (C : ℂ)⁻¹))) lam :=
    hcomp
  rw [hcomp2.deriv]
  exact mul_ne_zero (deriv_csinc_intCast_mul_pi_ne_zero habs0) hchart0

/-! ### Analyticity, isolation, and the count -/

theorem div_mem_slitPlane (hC : 0 < C) {lam : ℂ} (hlam : lam ∈ Complex.slitPlane) :
    lam / (C : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hlam ⊢
  have hre : (lam / (C : ℂ)).re = lam.re / C := by
    simp [Complex.div_re, Complex.normSq_ofReal]
    field_simp
  have him : (lam / (C : ℂ)).im = lam.im / C := by
    simp [Complex.div_im, Complex.normSq_ofReal]
    field_simp
  rcases hlam with h | h
  · exact Or.inl (by rw [hre]; positivity)
  · exact Or.inr (by rw [him]; exact div_ne_zero h hC.ne')

theorem analyticAt_edgeProfile (hC : 0 < C) {lam : ℂ} (hlam : lam ∈ Complex.slitPlane) :
    AnalyticAt ℂ (edgeProfile C) lam := by
  have hdiv : AnalyticAt ℂ (fun z : ℂ => z / (C : ℂ)) lam := analyticAt_id.div_const
  have hroot : AnalyticAt ℂ (fun z : ℂ => csqrtP (z / (C : ℂ))) lam :=
    (analyticAt_csqrtP (div_mem_slitPlane hC hlam)).comp (f := fun z : ℂ => z / (C : ℂ)) hdiv
  have hinner : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * csqrtP (z / (C : ℂ))) lam :=
    analyticAt_const.mul hroot
  exact (analyticOnNhd_csinc Set.univ _ (Set.mem_univ
    ((Real.pi : ℂ) * csqrtP (lam / (C : ℂ))))).comp
    (f := fun z : ℂ => (Real.pi : ℂ) * csqrtP (z / (C : ℂ))) hinner

/-- `2|j| - 1 ≤ j²`, which is `(|j|-1)² ≥ 0`: the nearest other zero to `j²𝒞` is at distance at
least `(2|j|-1)𝒞`, and the excluded origin is at distance `j²𝒞`, so one radius bound serves both. -/
theorem two_abs_sub_one_le_sq (j : ℤ) : 2 * |(j : ℝ)| - 1 ≤ (j : ℝ) ^ 2 := by
  nlinarith [sq_abs ((j : ℝ)), sq_nonneg (|(j : ℝ)| - 1)]

theorem mem_slitPlane_of_mem_closedBall (hC : 0 < C) {j : ℤ} (hj : j ≠ 0) {r : ℝ}
    (hrC : r < (2 * |(j : ℝ)| - 1) * C) {z : ℂ}
    (hz : z ∈ Metric.closedBall (((j : ℂ)) ^ 2 * (C : ℂ)) r) : z ∈ Complex.slitPlane := by
  have hjr : (0 : ℝ) < (j : ℝ) ^ 2 := by
    have : ((j : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hj
    positivity
  have hcen : (((j : ℂ)) ^ 2 * (C : ℂ)) = (((j : ℝ) ^ 2 * C : ℝ) : ℂ) := by push_cast; ring
  have hle : ‖z - (((j : ℝ) ^ 2 * C : ℝ) : ℂ)‖ ≤ r := by
    rw [← hcen, ← Complex.dist_eq]
    exact Metric.mem_closedBall.mp hz
  have hbd : r < (j : ℝ) ^ 2 * C := by
    have := two_abs_sub_one_le_sq j
    nlinarith
  exact mem_slitPlane_of_dist_lt (by positivity) (lt_of_le_of_lt hle hbd)

/-- **A window isolates its zero.**  The nearest other zero of the profile to `j²𝒞` is
`(|j|±1)²𝒞`, at distance at least `(2|j|-1)𝒞`. -/
theorem edgeProfile_ne_zero_of_mem_closedBall (hC : 0 < C) {j : ℤ} (hj : j ≠ 0) {r : ℝ}
    (hrC : r < (2 * |(j : ℝ)| - 1) * C) {z : ℂ}
    (hz : z ∈ Metric.closedBall (((j : ℂ)) ^ 2 * (C : ℂ)) r)
    (hzj : z ≠ ((j : ℂ)) ^ 2 * (C : ℂ)) : edgeProfile C z ≠ 0 := by
  intro h0
  have hslit := mem_slitPlane_of_mem_closedBall hC hj hrC hz
  obtain ⟨m, hm, rfl⟩ := (edgeProfile_eq_zero_iff hC hslit).1 h0
  have hne : |m| ≠ |j| := by
    intro habs
    refine hzj ?_
    have : ((m : ℂ)) ^ 2 = ((j : ℂ)) ^ 2 := by
      have h1 : ((m : ℝ)) ^ 2 = ((j : ℝ)) ^ 2 := by
        rw [← sq_abs ((m : ℝ)), ← sq_abs ((j : ℝ)), ← Int.cast_abs, ← Int.cast_abs, habs]
      exact_mod_cast congrArg (fun x : ℝ => ((x : ℝ) : ℂ)) h1
    rw [this]
  -- the two squares differ by at least `2|j| - 1`
  have hjZ : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
  have hgapZ : 2 * |j| - 1 ≤ |m ^ 2 - j ^ 2| := by
    have hm2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    have hj2 : j ^ 2 = |j| ^ 2 := (sq_abs j).symm
    have habs0 : (0 : ℤ) ≤ |m| := abs_nonneg m
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- |m| ≤ |j| - 1
      have hle : |m| ≤ |j| - 1 := by linarith [Int.lt_iff_add_one_le.mp hlt]
      have : |m| ^ 2 ≤ (|j| - 1) ^ 2 := by nlinarith
      have hres : 2 * |j| - 1 ≤ j ^ 2 - m ^ 2 := by rw [hm2, hj2]; nlinarith
      calc 2 * |j| - 1 ≤ j ^ 2 - m ^ 2 := hres
        _ ≤ |m ^ 2 - j ^ 2| := by
            rw [abs_sub_comm]
            exact le_abs_self _
    · -- |m| ≥ |j| + 1
      have hge : |j| + 1 ≤ |m| := Int.lt_iff_add_one_le.mp hgt
      have : (|j| + 1) ^ 2 ≤ |m| ^ 2 := by nlinarith
      have hres : 2 * |j| - 1 ≤ m ^ 2 - j ^ 2 := by rw [hm2, hj2]; nlinarith
      exact le_trans hres (le_abs_self _)
  have hgap : 2 * |(j : ℝ)| - 1 ≤ |((m : ℝ)) ^ 2 - ((j : ℝ)) ^ 2| := by
    have := (Int.cast_le (R := ℝ)).mpr hgapZ
    push_cast at this
    exact this
  have hdist : ‖((m : ℂ)) ^ 2 * (C : ℂ) - ((j : ℂ)) ^ 2 * (C : ℂ)‖
      = |((m : ℝ)) ^ 2 - ((j : ℝ)) ^ 2| * C := by
    have : ((m : ℂ)) ^ 2 * (C : ℂ) - ((j : ℂ)) ^ 2 * (C : ℂ)
        = (((((m : ℝ)) ^ 2 - ((j : ℝ)) ^ 2) * C : ℝ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hC]
  have hle : ‖((m : ℂ)) ^ 2 * (C : ℂ) - ((j : ℂ)) ^ 2 * (C : ℂ)‖ ≤ r := by
    rw [← Complex.dist_eq]
    exact Metric.mem_closedBall.mp hz
  rw [hdist] at hle
  nlinarith

/-- **The paper's "exactly `N₀` scaled zeros with `0 ≤ λ ≤ M`"**, in the parameter `λ`.  This is
`Hurwitz.eventually_zero_count` at the profile `λ ↦ sinc(π√(λ/𝒞))`, whose zeros, simplicity and
window isolation are the three preceding results.

What it consumes and `EdgePacketRatio.tendsto_edgePacketRatio` does not yet supply is *uniform*
convergence on the windows; that is the one thing still standing between `eq:staircase-sinc` and
`eq:staircase-shifted-edge`. -/
theorem eventually_zero_count_edgeProfile (hC : 0 < C)
    {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {N₀ : ℕ}
    (j : Fin N₀ → ℤ) (hj : ∀ m, j m ≠ 0) (r : Fin N₀ → ℝ)
    (hr : ∀ m, 0 < r m) (hrC : ∀ m, r m < (2 * |((j m : ℤ) : ℝ)| - 1) * C)
    (hF : ∀ i m, AnalyticOnNhd ℂ (F i)
      (Metric.closedBall (((j m : ℤ) : ℂ) ^ 2 * (C : ℂ)) (r m)))
    {K : Set ℂ} (hK : IsCompact K) (hKslit : ∀ z ∈ K, z ∈ Complex.slitPlane)
    (hKne : ∀ z ∈ K, ∀ l : ℤ, l ≠ 0 → z ≠ ((l : ℂ)) ^ 2 * (C : ℂ))
    (hunif : ∀ m, TendstoUniformlyOn F (edgeProfile C) L
      (Metric.sphere (((j m : ℤ) : ℂ) ^ 2 * (C : ℂ)) (r m)))
    (hunifK : TendstoUniformlyOn F (edgeProfile C) L K) :
    ∀ᶠ i in L, (∀ m : Fin N₀, ∃! w : ℂ,
        w ∈ Metric.closedBall (((j m : ℤ) : ℂ) ^ 2 * (C : ℂ)) (r m) ∧ F i w = 0) ∧
      (∀ z ∈ K, F i z ≠ 0) := by
  have hcen : ∀ m : Fin N₀, ((j m : ℤ) : ℂ) ^ 2 * (C : ℂ) ∈ Complex.slitPlane := fun m =>
    mem_slitPlane_of_mem_closedBall hC (hj m) (hrC m) (Metric.mem_closedBall_self (hr m).le)
  refine eventually_zero_count _ r hr hK hF
    (fun m z hz => analyticAt_edgeProfile hC (mem_slitPlane_of_mem_closedBall hC (hj m) (hrC m) hz))
    (fun m => (edgeProfile_eq_zero_iff hC (hcen m)).2 ⟨j m, hj m, rfl⟩)
    (fun m => deriv_edgeProfile_ne_zero hC (hj m))
    (fun m z hz hzj => edgeProfile_ne_zero_of_mem_closedBall hC (hj m) (hrC m) hz hzj)
    (fun z hz => ((analyticAt_edgeProfile hC (hKslit z hz)).continuousAt).continuousWithinAt)
    (fun z hz h0 => ?_) hunif hunifK
  obtain ⟨l, hl, hzl⟩ := (edgeProfile_eq_zero_iff hC (hKslit z hz)).1 h0
  exact hKne z hz l hl hzl

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.csqrtP_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms csqrtP_sq

/--
info: 'ExtSinc.edgeProfile_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms edgeProfile_eq_zero_iff

/--
info: 'ExtSinc.deriv_edgeProfile_ne_zero' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms deriv_edgeProfile_ne_zero

/--
info: 'ExtSinc.edgeProfile_ne_zero_of_mem_closedBall' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms edgeProfile_ne_zero_of_mem_closedBall

/--
info: 'ExtSinc.eventually_zero_count_edgeProfile' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms eventually_zero_count_edgeProfile

end ExtSinc
