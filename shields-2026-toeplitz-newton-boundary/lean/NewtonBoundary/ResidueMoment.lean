/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.EffectiveRank
import NewtonBoundary.Recentering
import Shields.Analysis.Complex.CircleDeformation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The moment functional `L_c` and `eq:appNF-VGV`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
residue computation in the converse of `lem:appNF-effective-rank`: the passage from the contour
functional `L_c(q) = (2πi)^{-1}∮_Γ q(w)e^{cw}G(w)\,dw` to the factorization
`[L_c(w^{s+t})] = VΘV^{\mathsf T}` of `eq:appNF-VGV`.

The paper's step is "expanding `Res_{ζ_i}(w^se^{cw}G)` by Leibniz, and then `w^{s+t}=w^sw^t` by
Leibniz again".  Both expansions are proved here, and so is the residue extraction they run on.

## What carries the residue extraction

Nothing beyond Cauchy's formula for derivatives at the *center* of a circle, which Mathlib has.
The contour of `eq:appNF-Jk` is centered at the origin and the pole sits off-center; the two are
reconciled without a residue theorem:

* `Shields.circleIntegral_prod_indep` moves the circle onto the pole — its node family is the
  constant family `a i = ζ`, so `∏_{i<l}(w-a_i)` is exactly `(w-ζ)^l`;
* `Recentering.circleIntegral_comp_sub_const` translates the pole to the origin;
* `add_pow` splits `(ζ+u)^s` into a *finite* sum, so the integral is a finite sum of integrals of
  `e^{cu}u^{j-l}`, each of which is either entire — and integrates to zero — or Mathlib's centered
  Cauchy formula, whose iterated derivative of `u ↦ e^{cu}` is `c^pe^{cu}` by a two-line
  induction.

## Main results

* `circleIntegral_exp_mono_div` — `∮_{|u|=ρ}e^{cu}u^ju^{-l}\,du = 2πi\,c^{l-1-j}/(l-1-j)!` when
  `j < l`, and `0` otherwise.
* `residue_pole` — `∮_{|w|=R}w^se^{cw}(w-ζ)^{-l}\,dw` expanded by Leibniz.
* `circleIntegral_principal_parts` — `L_c(w^s)` for a `G` presented as an entire part plus
  principal parts, which is `eq:appNF-VGV`'s left column:
  `∑_ie^{cζ_i}∑_{j<e_i}v_{i,j}(s)γ_{i,j}(c)`.
* `confEntry_add` — the second Leibniz step, `v_{i,j}(s+t)=∑_{j'+j''=j}v_{i,j'}(s)v_{i,j''}(t)`,
  which is Vandermonde's convolution on the binomial factor.
* `moment_eq_prod` and `momentMatrix_eq` — **`eq:appNF-VGV`**: the moment `L_c(w^{s+t})` is the
  `(s,t)` entry of `VΘV^{\mathsf T}` with `Θ` block diagonal, `(Θ_i)_{j'j''} = γ_{i,j'+j''}(c)`,
  and the exponentials `e^{cζ_i}` carried by the blocks.

Sorry-free.
-/

open Complex Metric Finset

open scoped Real

namespace NewtonBoundary

/-! ### The exponential over a circle about the origin -/

/-- `d^p/du^p e^{cu} = c^pe^{cu}`. -/
private theorem iteratedDeriv_exp_mul (c : ℂ) : ∀ p : ℕ,
    iteratedDeriv p (fun u : ℂ => Complex.exp (c * u))
      = fun u : ℂ => c ^ p * Complex.exp (c * u)
  | 0 => by funext u; rw [iteratedDeriv_zero]; ring
  | (p + 1) => by
      rw [iteratedDeriv_succ, iteratedDeriv_exp_mul c p]
      funext u
      have h1 : HasDerivAt (fun v : ℂ => c * v) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      have h2 : HasDerivAt (fun v : ℂ => Complex.exp (c * v)) (Complex.exp (c * u) * c) u := h1.cexp
      have h3 : HasDerivAt (fun v : ℂ => c ^ p * Complex.exp (c * v))
          (c ^ (p + 1) * Complex.exp (c * u)) u :=
        (h2.const_mul (c ^ p)).congr_deriv (by ring)
      exact h3.deriv

private theorem differentiable_exp_mul (c : ℂ) :
    Differentiable ℂ (fun u : ℂ => Complex.exp (c * u)) :=
  (differentiable_id.const_mul c).cexp

/-- **Cauchy's formula for derivatives at `e^{cu}`.** -/
theorem circleIntegral_exp_div_pow (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (p : ℕ) :
    (∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) / u ^ (p + 1))
      = (2 * (Real.pi : ℂ) * I) * (c ^ p / (Nat.factorial p : ℂ)) := by
  have hdiff : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (c * u)) (closedBall (0 : ℂ) ρ) :=
    (differentiable_exp_mul c).differentiableOn
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hρ p hdiff
  rw [iteratedDeriv_exp_mul] at h
  simp only [sub_zero, smul_eq_mul, one_div, mul_zero, Complex.exp_zero, mul_one] at h
  rw [show (∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) / u ^ (p + 1))
      = ∮ u in C((0 : ℂ), ρ), (u ^ (p + 1))⁻¹ * Complex.exp (c * u) from
    circleIntegral.integral_congr hρ.le fun z _ => by rw [inv_mul_eq_div], h]
  have hfac : ((Nat.factorial p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The entire case. -/
theorem circleIntegral_exp_mul_pow (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    (∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) * u ^ m) = 0 := by
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
    Set.countable_empty ?_ fun z _ => ?_
  · exact (((differentiable_exp_mul c).mul (differentiable_pow m)).continuous).continuousOn
  · exact ((differentiable_exp_mul c).mul (differentiable_pow m)) z

/-- The coefficient the circle extracts from `e^{cu}u^{j-l}`. -/
noncomputable def expMoment (c : ℂ) (j l : ℕ) : ℂ :=
  if j < l then c ^ (l - 1 - j) / (Nat.factorial (l - 1 - j) : ℂ) else 0

theorem expMoment_eq_zero {c : ℂ} {j l : ℕ} (h : l ≤ j) : expMoment c j l = 0 := by
  rw [expMoment, ite_eq_right (by omega)]

/-- **Both cases at once.**  Over a circle about the origin the monomial-weighted exponential
picks out one Taylor coefficient when the pole survives the monomial, and nothing when it does
not. -/
theorem circleIntegral_exp_mono_div (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (j l : ℕ) :
    (∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) * u ^ j / u ^ l)
      = (2 * (Real.pi : ℂ) * I) * expMoment c j l := by
  have hne : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ 0 := by
    intro z hz hz0
    rw [mem_sphere, dist_zero_right, hz0, norm_zero] at hz
    exact hρ.ne hz
  rcases lt_or_ge j l with hjl | hjl
  · obtain ⟨q, hq⟩ : ∃ q, l = j + (q + 1) := ⟨l - 1 - j, by omega⟩
    have hqe : l - 1 - j = q := by omega
    have hcongr : (∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) * u ^ j / u ^ l)
        = ∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) / u ^ (q + 1) := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      have hz0 : z ≠ 0 := hne z hz
      rw [hq, pow_add]
      field_simp
    rw [hcongr, circleIntegral_exp_div_pow c hρ, expMoment, ite_eq_left hjl, hqe]
  · obtain ⟨q, hq⟩ : ∃ q, j = l + q := ⟨j - l, by omega⟩
    have hcongr : (∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) * u ^ j / u ^ l)
        = ∮ u in C((0 : ℂ), ρ), Complex.exp (c * u) * u ^ q := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      have hz0 : z ≠ 0 := hne z hz
      rw [hq, pow_add]
      field_simp
    rw [hcongr, circleIntegral_exp_mul_pow c hρ, expMoment_eq_zero hjl, mul_zero]

/-! ### The residue at a pole of order `l` -/

/-- Finite sums pass through a circle integral. -/
theorem circleIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (cc : ℂ) (R : ℝ) (hf : ∀ i ∈ s, CircleIntegrable (f i) cc R) :
    (∮ z in C(cc, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(cc, R), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
      have hmem : ∀ i ∈ s, CircleIntegrable (f i) cc R := fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      have hsum : CircleIntegrable (fun z => ∑ i ∈ s, f i z) cc R := by
        have hfun : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by funext z; simp
        rw [hfun]
        exact CircleIntegrable.sum (c := cc) (R := R) s hmem
      simp only [Finset.sum_insert ha]
      rw [circleIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hsum, ih hmem]

/-- **`Res_ζ(w^se^{cw}(w-ζ)^{-l})`, expanded by Leibniz**, over any circle about the origin
enclosing `ζ`.  The statement holds at `l = 0` too, where both sides are zero. -/
theorem residue_pole (s l : ℕ) (ζ c : ℂ) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hζ : ζ ∈ ball (0 : ℂ) R) :
    (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) / (w - ζ) ^ l)
      = (2 * (Real.pi : ℂ) * I) * Complex.exp (c * ζ) *
          ∑ j ∈ Finset.range (s + 1), confEntry ζ s j * expMoment c j l := by
  classical
  have hnum : Differentiable ℂ (fun w : ℂ => w ^ s * Complex.exp (c * w)) :=
    (differentiable_pow s).mul (differentiable_exp_mul c)
  have hh : AnalyticOnNhd ℂ (fun w : ℂ => w ^ s * Complex.exp (c * w)) Set.univ :=
    hnum.differentiableOn.analyticOnNhd isOpen_univ
  -- (1) move the circle onto the pole
  have hdef : (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) / (w - ζ) ^ l)
      = ∮ w in C(ζ, ρ), w ^ s * Complex.exp (c * w) / (w - ζ) ^ l := by
    have hkey := Shields.circleIntegral_prod_indep (c₁ := (0 : ℂ)) (c₂ := ζ) (s₁ := R) (s₂ := ρ)
      (A := Set.univ) isOpen_univ hh l (fun _ => ζ) hR hρ (Set.subset_univ _) (Set.subset_univ _)
      (fun _ => hζ) (fun _ => mem_ball_self hρ)
    simpa [Finset.prod_const, Finset.card_range] using hkey
  -- (2) translate the pole to the origin
  have htr : (∮ w in C(ζ, ρ), w ^ s * Complex.exp (c * w) / (w - ζ) ^ l)
      = ∮ u in C((0 : ℂ), ρ), (ζ + u) ^ s * Complex.exp (c * (ζ + u)) / u ^ l := by
    have h := circleIntegral_comp_sub_const
      (fun u : ℂ => (ζ + u) ^ s * Complex.exp (c * (ζ + u)) / u ^ l) ζ ζ ρ
    simpa using h
  -- (3) expand the numerator
  have hexp2 : ∀ u : ℂ, (ζ + u) ^ s * Complex.exp (c * (ζ + u)) / u ^ l
      = ∑ j ∈ Finset.range (s + 1),
          (confEntry ζ s j * Complex.exp (c * ζ)) * (Complex.exp (c * u) * u ^ j / u ^ l) := by
    intro u
    have h1 : (ζ + u) ^ s
        = ∑ j ∈ Finset.range (s + 1), u ^ j * ζ ^ (s - j) * (Nat.choose s j : ℂ) := by
      rw [add_comm ζ u, add_pow]
    have h2 : Complex.exp (c * (ζ + u)) = Complex.exp (c * ζ) * Complex.exp (c * u) := by
      rw [mul_add, Complex.exp_add]
    rw [h1, h2, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [confEntry]
    ring
  -- (4) integrate term by term
  have hne : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ 0 := by
    intro z hz hz0
    rw [mem_sphere, dist_zero_right, hz0, norm_zero] at hz
    exact hρ.ne hz
  have hint : ∀ j ∈ Finset.range (s + 1),
      CircleIntegrable (fun u : ℂ => (confEntry ζ s j * Complex.exp (c * ζ)) *
        (Complex.exp (c * u) * u ^ j / u ^ l)) (0 : ℂ) ρ := by
    intro j _
    refine ContinuousOn.circleIntegrable hρ.le (ContinuousOn.mul continuousOn_const ?_)
    refine ContinuousOn.div ?_ ?_ fun z hz => pow_ne_zero _ (hne z hz)
    · exact (((differentiable_exp_mul c).continuous).mul (continuous_pow j)).continuousOn
    · exact (continuous_pow l).continuousOn
  rw [hdef, htr, circleIntegral.integral_congr hρ.le fun z _ => hexp2 z,
    circleIntegral_finset_sum _ _ _ _ hint]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circleIntegral.integral_const_mul, circleIntegral_exp_mono_div c hρ]
  ring

/-! ### The moment functional -/

/-- The paper's `γ_{i,j}(c) = ∑_{l>j}β_{i,l}c^{l-1-j}/(l-1-j)!`, with `γ_{i,j} = 0` for
`j ≥ e_i`.  The `l = 0` slot of `β` is inert: `expMoment c j 0 = 0`. -/
noncomputable def gammaCoeff (β : ℕ → ℂ) (e j : ℕ) (c : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (e + 1), β l * expMoment c j l

theorem gammaCoeff_eq_zero {β : ℕ → ℂ} {e j : ℕ} (h : e ≤ j) (c : ℂ) :
    gammaCoeff β e j c = 0 := by
  refine Finset.sum_eq_zero fun l hl => ?_
  have : l ≤ j := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h
  rw [expMoment_eq_zero this, mul_zero]

/-- The `s`-th moment `L_c(w^s)` written as the sum over the poles.  Only the finitely many
indices `j < e_i` survive, `γ_{i,j}` vanishing above the pole order. -/
noncomputable def momentValue {p : ℕ} (ζ : Fin p → ℂ) (e : Fin p → ℕ) (β : Fin p → ℕ → ℂ)
    (c : ℂ) (s : ℕ) : ℂ :=
  ∑ i : Fin p, Complex.exp (c * ζ i) *
    ∑ j ∈ Finset.range (e i), confEntry (ζ i) s j * gammaCoeff (β i) (e i) j c

/-- Extending the inner sum past `e i` changes nothing, `γ` vanishing there. -/
theorem sum_gammaCoeff_extend {p : ℕ} (ζ : Fin p → ℂ) (e : Fin p → ℕ) (β : Fin p → ℕ → ℂ)
    (c : ℂ) (s : ℕ) (i : Fin p) {N : ℕ} (hN : e i ≤ N) :
    ∑ j ∈ Finset.range N, confEntry (ζ i) s j * gammaCoeff (β i) (e i) j c
      = ∑ j ∈ Finset.range (e i), confEntry (ζ i) s j * gammaCoeff (β i) (e i) j c := by
  refine (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  have : e i ≤ j := by
    by_contra h
    exact hj (Finset.mem_range.mpr (by omega))
  rw [gammaCoeff_eq_zero this, mul_zero]


theorem confEntry_eq_zero_of_lt {ζ : ℂ} {s j : ℕ} (h : s < j) : confEntry ζ s j = 0 := by
  rw [confEntry, Nat.choose_eq_zero_of_lt h]
  simp

/-- The two truncations of the `j`-sum agree: above `s` the binomial vanishes, above `e` the
order coefficient does. -/
theorem sum_confEntry_gamma_eq (ζ : ℂ) (β : ℕ → ℂ) (e s : ℕ) (c : ℂ) :
    ∑ j ∈ Finset.range (s + 1), confEntry ζ s j * gammaCoeff β e j c
      = ∑ j ∈ Finset.range e, confEntry ζ s j * gammaCoeff β e j c := by
  have h1 : ∑ j ∈ Finset.range (s + 1), confEntry ζ s j * gammaCoeff β e j c
      = ∑ j ∈ Finset.range (max (s + 1) e), confEntry ζ s j * gammaCoeff β e j c := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj => ?_
    have hjs : s < j := by
      by_contra h
      exact hj (Finset.mem_range.mpr (by omega))
    rw [confEntry_eq_zero_of_lt hjs, zero_mul]
  have h2 : ∑ j ∈ Finset.range e, confEntry ζ s j * gammaCoeff β e j c
      = ∑ j ∈ Finset.range (max (s + 1) e), confEntry ζ s j * gammaCoeff β e j c := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
    have hje : e ≤ j := by
      by_contra h
      exact hj (Finset.mem_range.mpr (by omega))
    rw [gammaCoeff_eq_zero hje, mul_zero]
  rw [h1, h2]

/-- **`L_c(w^s)`, the left column of `eq:appNF-VGV`.**  For `G` presented as an entire part plus
principal parts at the `ζ_i`, the contour functional is the sum over the poles of the Leibniz
expansion `residue_pole` produces.  The entire part contributes nothing. -/
theorem circleIntegral_principal_parts {p : ℕ} (s : ℕ) (ζ : Fin p → ℂ) (e : Fin p → ℕ)
    (β : Fin p → ℕ → ℂ) (c : ℂ) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hζ : ∀ i, ζ i ∈ ball (0 : ℂ) R) {Pe : ℂ → ℂ} (hPe : Differentiable ℂ Pe) :
    (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) *
        (Pe w + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1), β i l / (w - ζ i) ^ l))
      = (2 * (Real.pi : ℂ) * I) * momentValue ζ e β c s := by
  classical
  have hne : ∀ (i : Fin p), ∀ z ∈ sphere (0 : ℂ) R, z - ζ i ≠ 0 := by
    intro i z hz hz0
    have hzz : z = ζ i := by linear_combination hz0
    rw [mem_sphere, dist_zero_right] at hz
    have hmem := hζ i
    rw [mem_ball, dist_zero_right, ← hzz, hz] at hmem
    exact lt_irrefl R hmem
  have hAd : Differentiable ℂ (fun w : ℂ => w ^ s * Complex.exp (c * w)) :=
    (differentiable_pow s).mul (differentiable_exp_mul c)
  have hintTerm : ∀ (i : Fin p) (l : ℕ),
      CircleIntegrable (fun w : ℂ =>
        w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l)) (0 : ℂ) R := by
    intro i l
    refine ContinuousOn.circleIntegrable hR.le (hAd.continuous.continuousOn.mul ?_)
    exact continuousOn_const.div (((continuous_id.sub continuous_const).pow l).continuousOn)
      fun z hz => pow_ne_zero _ (hne i z hz)
  have hintInner : ∀ i : Fin p, CircleIntegrable (fun w : ℂ =>
      ∑ l ∈ Finset.range (e i + 1),
        w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l)) (0 : ℂ) R := by
    intro i
    have hfun : (fun w : ℂ => ∑ l ∈ Finset.range (e i + 1),
        w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l))
        = ∑ l ∈ Finset.range (e i + 1),
            fun w : ℂ => w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l) := by
      funext w; simp
    rw [hfun]
    exact CircleIntegrable.sum (c := (0 : ℂ)) (R := R) _ fun l _ => hintTerm i l
  have hintOuter : CircleIntegrable (fun w : ℂ => ∑ i : Fin p,
      ∑ l ∈ Finset.range (e i + 1),
        w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l)) (0 : ℂ) R := by
    have hfun : (fun w : ℂ => ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1),
        w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l))
        = ∑ i : Fin p, fun w : ℂ => ∑ l ∈ Finset.range (e i + 1),
            w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l) := by
      funext w; simp
    rw [hfun]
    exact CircleIntegrable.sum (c := (0 : ℂ)) (R := R) _ fun i _ => hintInner i
  have hintPe : CircleIntegrable (fun w : ℂ => w ^ s * Complex.exp (c * w) * Pe w) (0 : ℂ) R :=
    ContinuousOn.circleIntegrable hR.le (hAd.mul hPe).continuous.continuousOn
  have hstep : (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) *
        (Pe w + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1), β i l / (w - ζ i) ^ l))
      = ∮ w in C((0 : ℂ), R), (w ^ s * Complex.exp (c * w) * Pe w
          + ∑ i : Fin p, ∑ l ∈ Finset.range (e i + 1),
              w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l)) := by
    refine circleIntegral.integral_congr hR.le fun z _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hzero : (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) * Pe w) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
      (hAd.mul hPe).continuous.continuousOn fun z _ => (hAd.mul hPe) z
  rw [hstep, circleIntegral.integral_add hintPe hintOuter, hzero, zero_add,
    circleIntegral_finset_sum _ _ _ _ fun i _ => hintInner i]
  have hinner : ∀ i : Fin p,
      (∮ w in C((0 : ℂ), R), ∑ l ∈ Finset.range (e i + 1),
          w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l))
        = (2 * (Real.pi : ℂ) * I) * (Complex.exp (c * ζ i) *
            ∑ j ∈ Finset.range (e i), confEntry (ζ i) s j * gammaCoeff (β i) (e i) j c) := by
    intro i
    rw [circleIntegral_finset_sum _ _ _ _ fun l _ => hintTerm i l]
    have hterm : ∀ l ∈ Finset.range (e i + 1),
        (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l))
          = β i l * ((2 * (Real.pi : ℂ) * I) * Complex.exp (c * ζ i) *
              ∑ j ∈ Finset.range (s + 1), confEntry (ζ i) s j * expMoment c j l) := by
      intro l _
      have hcongr : (∮ w in C((0 : ℂ), R), w ^ s * Complex.exp (c * w) * (β i l / (w - ζ i) ^ l))
          = ∮ w in C((0 : ℂ), R), β i l * (w ^ s * Complex.exp (c * w) / (w - ζ i) ^ l) := by
        refine circleIntegral.integral_congr hR.le fun z _ => by ring
      rw [hcongr, circleIntegral.integral_const_mul, residue_pole s l (ζ i) c hR hρ (hζ i)]
    rw [Finset.sum_congr rfl hterm]
    rw [← sum_confEntry_gamma_eq (ζ i) (β i) (e i) s c]
    simp only [gammaCoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hinner i, momentValue, Finset.mul_sum]

/-! ### The second Leibniz step -/

/-- **`v_{i,j}(s+t) = ∑_{j'+j''=j}v_{i,j'}(s)v_{i,j''}(t)`.**  This is Vandermonde's convolution
on the binomial factor; the powers of `ζ` add because `(s-j')+(t-j'') = s+t-j` whenever both
binomials survive. -/
theorem confEntry_add (ζ : ℂ) (s t j : ℕ) :
    confEntry ζ (s + t) j
      = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, confEntry ζ s x.1 * confEntry ζ t x.2 := by
  rw [confEntry, Nat.add_choose_eq]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [confEntry, confEntry]
  rcases le_or_gt x.1 s with h1 | h1
  · rcases le_or_gt x.2 t with h2 | h2
    · have hpow : ζ ^ (s + t - j) = ζ ^ (s - x.1) * ζ ^ (t - x.2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    · rw [Nat.choose_eq_zero_of_lt h2]
      push_cast
      ring
  · rw [Nat.choose_eq_zero_of_lt h1]
    push_cast
    ring

/-- **`eq:appNF-VGV`, entrywise.**  The moment `L_c(w^{s+t})` splits into the double sum the
factorization `VΘV^{\mathsf T}` produces: the blocks are indexed by the poles, and inside a block
the two Leibniz indices meet in `γ_{i,j'+j''}`. -/
theorem moment_eq_prod {p : ℕ} (ζ : Fin p → ℂ) (e : Fin p → ℕ) (β : Fin p → ℕ → ℂ) (c : ℂ)
    (s t : ℕ) :
    momentValue ζ e β c (s + t)
      = ∑ i : Fin p, Complex.exp (c * ζ i) *
          ∑ j' ∈ Finset.range (e i), ∑ j'' ∈ Finset.range (e i),
            confEntry (ζ i) s j' * gammaCoeff (β i) (e i) (j' + j'') c
              * confEntry (ζ i) t j'' := by
  classical
  rw [momentValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  set g : ℕ × ℕ → ℂ := fun x =>
    confEntry (ζ i) s x.1 * gammaCoeff (β i) (e i) (x.1 + x.2) c * confEntry (ζ i) t x.2 with hg
  have hL : ∑ j ∈ Finset.range (e i), confEntry (ζ i) (s + t) j * gammaCoeff (β i) (e i) j c
      = ∑ j ∈ Finset.range (e i), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, g x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [confEntry_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [hg]
    rw [hx]
    ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (e i)) : Set ℕ)
      (fun j => (Finset.HasAntidiagonal.antidiagonal j : Finset (ℕ × ℕ))) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'
    exact hab (hx ▸ hx')
  have hbi : (Finset.range (e i)).biUnion (fun j => Finset.HasAntidiagonal.antidiagonal j)
      = (Finset.range (e i) ×ˢ Finset.range (e i)).filter (fun x => x.1 + x.2 < e i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨j, hj, hx⟩
      omega
    · rintro ⟨-, h3⟩
      exact ⟨x.1 + x.2, h3, rfl⟩
  have hfil : ∑ x ∈ (Finset.range (e i) ×ˢ Finset.range (e i)).filter
        (fun x => x.1 + x.2 < e i), g x
      = ∑ x ∈ Finset.range (e i) ×ˢ Finset.range (e i), g x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    have hge : e i ≤ x.1 + x.2 := by
      simp only [Finset.mem_filter, hx, true_and, not_lt] at hnot
      exact hnot
    simp only [hg]
    rw [gammaCoeff_eq_zero hge]
    ring
  rw [hL, ← Finset.sum_biUnion hdisj, hbi, hfil, Finset.sum_product]

/-! ### The matrix form -/

/-- The block-diagonal sum, reindexed off an enumeration of the columns. -/
theorem sum_block_eq {p N : ℕ} (e : Fin p → ℕ) (enum : Fin N ≃ (i : Fin p) × Fin (e i))
    (F : Fin p → ℕ → ℕ → ℂ) :
    ∑ u : Fin N, ∑ v : Fin N,
        (if (enum u).1 = (enum v).1 then F (enum u).1 ((enum u).2 : ℕ) ((enum v).2 : ℕ) else 0)
      = ∑ i : Fin p, ∑ j' : Fin (e i), ∑ j'' : Fin (e i), F i (j' : ℕ) (j'' : ℕ) := by
  classical
  have hstep : ∀ x : (i : Fin p) × Fin (e i),
      ∑ v : Fin N, (if x.1 = (enum v).1 then F x.1 (x.2 : ℕ) ((enum v).2 : ℕ) else 0)
        = ∑ j'' : Fin (e x.1), F x.1 (x.2 : ℕ) (j'' : ℕ) := by
    intro x
    rw [Equiv.sum_comp enum
      (fun y : (i : Fin p) × Fin (e i) =>
        if x.1 = y.1 then F x.1 (x.2 : ℕ) ((y.2 : ℕ)) else 0)]
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single x.1]
    · simp
    · intro i' _ hne
      exact Finset.sum_eq_zero fun j'' _ => ite_eq_right fun h => hne h.symm
    · intro h
      exact absurd (Finset.mem_univ x.1) h
  rw [Equiv.sum_comp enum (fun x : (i : Fin p) × Fin (e i) =>
    ∑ v : Fin N, (if x.1 = (enum v).1 then F x.1 (x.2 : ℕ) ((enum v).2 : ℕ) else 0))]
  rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hstep x]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

/-- **`eq:appNF-VGV`.**  The moment matrix `[L_c(w^{s+t})]` is `VΘV^{\mathsf T}`: `V` the
confluent Vandermonde whose columns are `v_{i,j}(s)`, `Θ` block diagonal with
`(Θ_i)_{j'j''} = e^{cζ_i}γ_{i,j'+j''}(c)`. -/
theorem momentMatrix_eq {p k N : ℕ} (ζ : Fin p → ℂ) (e : Fin p → ℕ) (β : Fin p → ℕ → ℂ) (c : ℂ)
    (enum : Fin N ≃ (i : Fin p) × Fin (e i)) :
    (Matrix.of fun s t : Fin k => momentValue ζ e β c ((s : ℕ) + (t : ℕ)))
      = (Matrix.of fun (s : Fin k) (u : Fin N) =>
            confEntry (ζ (enum u).1) (s : ℕ) ((enum u).2 : ℕ))
        * (Matrix.of fun u v : Fin N =>
            if (enum u).1 = (enum v).1 then
              Complex.exp (c * ζ (enum u).1) *
                gammaCoeff (β (enum u).1) (e (enum u).1)
                  (((enum u).2 : ℕ) + ((enum v).2 : ℕ)) c
            else 0)
        * (Matrix.of fun (u : Fin N) (t : Fin k) =>
            confEntry (ζ (enum u).1) (t : ℕ) ((enum u).2 : ℕ)) := by
  classical
  ext s t
  simp only [Matrix.mul_apply, Matrix.of_apply]
  set F : Fin p → ℕ → ℕ → ℂ := fun i a b =>
    confEntry (ζ i) (s : ℕ) a * (Complex.exp (c * ζ i) * gammaCoeff (β i) (e i) (a + b) c)
      * confEntry (ζ i) (t : ℕ) b with hF
  have hR : ∀ v : Fin N,
      (∑ u : Fin N, confEntry (ζ (enum u).1) (s : ℕ) ((enum u).2 : ℕ) *
          (if (enum u).1 = (enum v).1 then
            Complex.exp (c * ζ (enum u).1) *
              gammaCoeff (β (enum u).1) (e (enum u).1)
                (((enum u).2 : ℕ) + ((enum v).2 : ℕ)) c
          else 0)) * confEntry (ζ (enum v).1) (t : ℕ) ((enum v).2 : ℕ)
        = ∑ u : Fin N, (if (enum u).1 = (enum v).1 then
            F (enum u).1 ((enum u).2 : ℕ) ((enum v).2 : ℕ) else 0) := by
    intro v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : (enum u).1 = (enum v).1
    · rw [ite_eq_left h, ite_eq_left h, hF]
      simp only [h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hR v, Finset.sum_comm,
    sum_block_eq e enum F, moment_eq_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ j'' : Fin (e i), F i a (j'' : ℕ)) (e i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun b => F i j' b) (e i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j'' _ => ?_
  rw [hF]
  ring

end NewtonBoundary
