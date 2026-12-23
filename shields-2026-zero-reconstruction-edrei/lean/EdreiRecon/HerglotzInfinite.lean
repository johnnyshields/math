/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.HerglotzReduction
import EdreiRecon.InfiniteParamMeasure
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# `thm:spectral-image`(2) ⟹ (3) at infinitely many parameters

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.1 (`thm:spectral-image`),
clause (2) ⟹ (3), on the full Schoenberg--Edrei class rather than on the finite stratum.

`PickImage.three_of_two` and `HerglotzReduction.three_of_two_of_pick` prove the leg for a
`Fintype` of poles and land in `ParamMeasure`, a finitely supported mass function.  The paper's
clause (3) says *purely atomic*, and a purely atomic measure may have countably many atoms, so
the finite version is a narrowing.  This module removes it.

Two things had to be built.

* `hasDerivAt_herglotzTsum_zero` is the normalization `R'(0) = γ + Σ_i c_i/λ_i²`, by
  **term-by-term differentiation of the tsum**.  The bound is uniform on the ball
  `‖u‖ < δ/2`: every pole is at distance at least `δ` from the origin, so
  `|λ_i - u| ≥ |λ_i|/2` there and `‖c_i/(λ_i - u)²‖ ≤ 4c_i/λ_i²`, which is summable.  The series
  itself converges at the center because every summand vanishes at `u = 0` -- that is what the
  regularization `-1/λ_i` is for -- so `hasDerivAt_tsum_of_isPreconnected` applies with no
  further hypothesis.
* `paramMeasureOfPoles` is the quantized measure: `γδ_0 + Σ_i (c_i/λ_i²) δ_{1/λ_i}`.  It is an
  honest `Measure ℝ` of the same shape as `InfiniteParamMeasure.tauEdrei`, and everything
  clause (3) asserts about it is proved -- probability, quantization at every nonzero atom, and
  containment of the atoms in `[-1,1]`.

The containment is not an extra hypothesis: `c_i = n_i|λ_i|` with `n_i ≥ 1` makes the atom mass
`n_i/|λ_i| ≥ 1/|λ_i|`, and total mass one then forces `|λ_i| ≥ 1`, hence `|1/λ_i| ≤ 1`.  This is
the paper's "total mass one forces `|s| ≤ 1`" read at infinitely many atoms.

`three_of_two_infinite` is the leg, and `three_of_two_infinite_of_pick` states it on clause (2)
as the paper writes it, using `Shields.eq_affine_add_regularizedParts_of_pick` for the analytic
step -- the infinite-parameter counterpart of what `HerglotzReduction` does at finite `ι`, and
again with neither the Herglotz--Nevanlinna representation nor Donoghue's reflection lemma.

Sorry-free.
-/

open MeasureTheory Filter Topology

namespace EdreiRecon

/-! ## The regularized germ at infinitely many poles -/

section Germ

variable {c lam : ℕ → ℝ}

/-- The regularized partial fraction of `hrep` at countably many poles. -/
noncomputable def herglotzTsum (gam : ℝ) (c lam : ℕ → ℝ) (u : ℂ) : ℂ :=
  (gam : ℂ) * u + ∑' i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))

/-- Away from the origin by less than half the pole gap, no denominator is small: with
`δ ≤ |λ_i|` and `‖u‖ < δ/2` one has `|λ_i|/2 ≤ ‖λ_i - u‖`. -/
theorem half_le_norm_sub {delta x : ℝ} (hx : delta ≤ |x|) {u : ℂ}
    (hu : ‖u‖ < delta / 2) : |x| / 2 ≤ ‖(x : ℂ) - u‖ := by
  have habs : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h := norm_sub_norm_le (x : ℂ) u
  rw [habs] at h
  have : ‖u‖ < |x| / 2 := lt_of_lt_of_le hu (by linarith)
  linarith

/-- The derivative bound, uniform on `‖u‖ < δ/2`: `‖c_i/(λ_i - u)²‖ ≤ 4c_i/λ_i²`. -/
theorem norm_regularizedTerm_deriv_le {delta x k : ℝ} (hdelta : 0 < delta) (hk : 0 ≤ k)
    (hx : delta ≤ |x|) {u : ℂ} (hu : ‖u‖ < delta / 2) :
    ‖(k : ℂ) / ((x : ℂ) - u) ^ 2‖ ≤ 4 * (k / x ^ 2) := by
  have hx0 : 0 < |x| := lt_of_lt_of_le hdelta hx
  have hhalf := half_le_norm_sub hx hu
  have hden : 0 < ‖(x : ℂ) - u‖ := lt_of_lt_of_le (by positivity) hhalf
  have hsq : |x| ^ 2 / 4 ≤ ‖(x : ℂ) - u‖ ^ 2 := by nlinarith
  have hxsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : (0 : ℝ) < |x| ^ 2 := by positivity
  have hcancel : k / |x| ^ 2 * |x| ^ 2 = k := div_mul_cancel₀ k h4.ne'
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, norm_pow,
    div_le_iff₀ (by positivity : (0 : ℝ) < ‖(x : ℂ) - u‖ ^ 2), hxsq]
  nlinarith [hsq, hcancel, div_nonneg hk h4.le]

/-- Each regularized summand is holomorphic off its own pole, with derivative
`c_i/(λ_i - u)²`. -/
theorem hasDerivAt_regularizedTerm {x k : ℝ} {u : ℂ} (hu : (x : ℂ) - u ≠ 0) :
    HasDerivAt (fun z : ℂ => (k : ℂ) * (1 / ((x : ℂ) - z) - 1 / (x : ℂ)))
      ((k : ℂ) / ((x : ℂ) - u) ^ 2) u := by
  have hsub : HasDerivAt (fun z : ℂ => (x : ℂ) - z) (-1) u :=
    HasDerivAt.const_sub _ (hasDerivAt_id u)
  have hinv : HasDerivAt (fun z : ℂ => ((x : ℂ) - z)⁻¹) (((x : ℂ) - u)⁻¹ ^ 2) u := by
    have h := hsub.fun_inv hu
    simpa using h
  have h := (hinv.sub_const (((x : ℂ))⁻¹)).const_mul ((k : ℝ) : ℂ)
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq ?_ |>.congr_deriv rfl
  · rw [div_eq_mul_inv, ← inv_pow]
  · filter_upwards with z
    rw [one_div, one_div]

/-- **`R'(0) = γ + Σ_i c_i/λ_i²` at infinitely many poles**, by term-by-term differentiation.

The bound `‖c_i/(λ_i - u)²‖ ≤ 4c_i/λ_i²` is uniform on the ball `‖u‖ < δ/2`, the series
converges at the center because every regularized summand vanishes there, and
`hasDerivAt_tsum_of_isPreconnected` does the rest. -/
theorem hasDerivAt_herglotzTsum_zero {gam delta : ℝ} (hdelta : 0 < delta)
    (hc : ∀ i, 0 ≤ c i) (hlam : ∀ i, delta ≤ |lam i|)
    (hsum : Summable fun i => c i / lam i ^ 2) :
    HasDerivAt (herglotzTsum gam c lam) ((gam : ℂ) + ((∑' i, c i / lam i ^ 2 : ℝ) : ℂ)) 0 := by
  have hball : IsOpen (Metric.ball (0 : ℂ) (delta / 2)) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) (delta / 2)) :=
    (convex_ball (0 : ℂ) (delta / 2)).isPreconnected
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (delta / 2) := by
    simpa [Metric.mem_ball] using (by linarith : (0 : ℝ) < delta / 2)
  have hne : ∀ (i : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) (delta / 2) →
      ((lam i : ℝ) : ℂ) - z ≠ 0 := by
    intro i z hz
    have hnorm : ‖z‖ < delta / 2 := by simpa [Metric.mem_ball] using hz
    have := half_le_norm_sub (hlam i) hnorm
    have habs : 0 < |lam i| := lt_of_lt_of_le hdelta (hlam i)
    intro hzero
    rw [hzero, norm_zero] at this
    linarith
  have hkey : HasDerivAt (fun z : ℂ => ∑' i, (c i : ℂ) * (1 / ((lam i : ℂ) - z) - 1 / (lam i : ℂ)))
      (∑' i, (c i : ℂ) / ((lam i : ℂ) - 0) ^ 2) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected (u := fun i => 4 * (c i / lam i ^ 2))
      (g := fun i z => (c i : ℂ) * (1 / ((lam i : ℂ) - z) - 1 / (lam i : ℂ)))
      (g' := fun i z => (c i : ℂ) / ((lam i : ℂ) - z) ^ 2)
      (hsum.mul_left 4) hball hconn (fun i z hz => ?_) (fun i z hz => ?_) h0 ?_ h0
    · exact hasDerivAt_regularizedTerm (hne i z hz)
    · exact norm_regularizedTerm_deriv_le hdelta (hc i) (hlam i)
        (by simpa [Metric.mem_ball] using hz)
    · refine summable_of_ne_finset_zero (s := (∅ : Finset ℕ)) fun i _ => ?_
      simp
  have hcast : (∑' i, (c i : ℂ) / ((lam i : ℂ) - 0) ^ 2)
      = ((∑' i, c i / lam i ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun i => by rw [sub_zero]; push_cast; ring
  have hlin : HasDerivAt (fun u : ℂ => (gam : ℂ) * u) (gam : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((gam : ℝ) : ℂ)
  rw [← hcast]
  exact hlin.add hkey

end Germ

/-! ## The quantized parameter measure at countably many atoms -/

section Measure

variable {gam : ℝ} {c lam : ℕ → ℝ}

/-- **Clause (3)'s measure at infinitely many parameters**:
`τ = γδ_0 + Σ_i (c_i/λ_i²) δ_{1/λ_i}`, the transport of the poles of `R` to atoms. -/
noncomputable def paramMeasureOfPoles (gam : ℝ) (c lam : ℕ → ℝ) : Measure ℝ :=
  ENNReal.ofReal gam • Measure.dirac 0
    + atomMeasure (fun i => c i / lam i ^ 2) (fun i => 1 / lam i)

theorem paramMeasureOfPoles_univ (hm : ∀ i, 0 ≤ c i / lam i ^ 2)
    (hsum : Summable fun i => c i / lam i ^ 2) :
    paramMeasureOfPoles gam c lam Set.univ
      = ENNReal.ofReal gam + ENNReal.ofReal (∑' i, c i / lam i ^ 2) := by
  rw [paramMeasureOfPoles, Measure.coe_add, Pi.add_apply, atomMeasure_univ hm hsum,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]

/-- `R'(0) = 1` makes the measure a probability measure -- the normalization of clause (3). -/
theorem isProbabilityMeasure_paramMeasureOfPoles (hgam : 0 ≤ gam)
    (hm : ∀ i, 0 ≤ c i / lam i ^ 2) (hsum : Summable fun i => c i / lam i ^ 2)
    (hnorm : gam + ∑' i, c i / lam i ^ 2 = 1) :
    IsProbabilityMeasure (paramMeasureOfPoles gam c lam) := by
  refine ⟨?_⟩
  rw [paramMeasureOfPoles_univ hm hsum, ← ENNReal.ofReal_add hgam (tsum_nonneg hm), hnorm,
    ENNReal.ofReal_one]

/-- **`eq:residue-quantization` at every atom.**  At the pole `λ_i` the residue is `-c_i`, and
the atom at `s = 1/λ_i` carries mass `c_i/λ_i²`, whose ratio to `|s|` is `c_i/|λ_i|` -- an
integer exactly when the residue quantization holds. -/
theorem quantized_paramMeasureOfPoles {i : ℕ} (hl : lam i ≠ 0) {n : ℕ}
    (hq : c i = n * |lam i|) :
    c i / lam i ^ 2 = n * |1 / lam i| := by
  have habs : 0 < |lam i| := abs_pos.2 hl
  have hsq : lam i ^ 2 = |lam i| ^ 2 := (sq_abs (lam i)).symm
  rw [hq, hsq, abs_div, abs_one]
  field_simp

/-- **Total mass one confines the atoms to `[-1,1]`.**  A nonzero atom carries mass `n_i/|λ_i|`
with `n_i ≥ 1`, so `1/|λ_i| ≤ 1`.  Nothing here is assumed: it is `hnorm` plus the
quantization. -/
theorem abs_inv_le_one_of_quantized (hgam : 0 ≤ gam) (hc : ∀ i, 0 < c i)
    (hl : ∀ i, lam i ≠ 0) (hm : ∀ i, 0 ≤ c i / lam i ^ 2)
    (hsum : Summable fun i => c i / lam i ^ 2)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|)
    (hnorm : gam + ∑' i, c i / lam i ^ 2 = 1) (i : ℕ) : |1 / lam i| ≤ 1 := by
  obtain ⟨n, hn⟩ := hquant i
  have habs : 0 < |lam i| := abs_pos.2 (hl i)
  have hpos : 0 < c i / lam i ^ 2 :=
    div_pos (hc i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hl i))))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hn
      rw [Nat.cast_zero, zero_mul] at hn
      exact absurd hn (by linarith [hc i] : c i ≠ 0)
    · exact_mod_cast h0
  have hle : c i / lam i ^ 2 ≤ 1 := by
    have h := hsum.le_tsum i fun k _ => hm k
    linarith
  rw [quantized_paramMeasureOfPoles (hl i) hn] at hle
  have habsinv : 0 < |1 / lam i| := abs_pos.2 (one_div_ne_zero (hl i))
  nlinarith

theorem paramMeasureOfPoles_compl_Icc (hgam : 0 ≤ gam) (hc : ∀ i, 0 < c i)
    (hl : ∀ i, lam i ≠ 0) (hsum : Summable fun i => c i / lam i ^ 2)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|)
    (hnorm : gam + ∑' i, c i / lam i ^ 2 = 1) :
    paramMeasureOfPoles gam c lam (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  have hm : ∀ i, 0 ≤ c i / lam i ^ 2 := fun i =>
    (div_pos (hc i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hl i))))).le
  have hmem : ∀ i, 1 / lam i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    have h := abs_inv_le_one_of_quantized hgam hc hl hm hsum hquant hnorm i
    rw [Set.mem_Icc]
    constructor <;> [linarith [neg_abs_le (1 / lam i)]; linarith [le_abs_self (1 / lam i)]]
  rw [paramMeasureOfPoles, Measure.coe_add, Pi.add_apply,
    atomMeasure_compl_eq_zero measurableSet_Icc hmem, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Set.indicator_of_notMem (by simp), mul_zero, add_zero]

/-- The atom at `1/λ_j` carries exactly the transported residue `c_j/λ_j²`. -/
theorem paramMeasureOfPoles_atom (hl : ∀ i, lam i ≠ 0)
    (hinj : Function.Injective lam) (j : ℕ) :
    paramMeasureOfPoles gam c lam {1 / lam j} = ENNReal.ofReal (c j / lam j ^ 2) := by
  have hs : MeasurableSet ({1 / lam j} : Set ℝ) := measurableSet_singleton _
  have hne : (0 : ℝ) ∉ ({1 / lam j} : Set ℝ) := by
    simp only [Set.mem_singleton_iff]
    exact fun h => one_div_ne_zero (hl j) h.symm
  have hsingle : ∀ i, i ≠ j →
      ENNReal.ofReal (c i / lam i ^ 2) * ({1 / lam j} : Set ℝ).indicator 1 (1 / lam i) = 0 := by
    intro i hij
    rw [Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_singleton_iff]
    intro heq
    refine hij (hinj ?_)
    have h := congrArg (fun t : ℝ => t⁻¹) heq
    simpa [one_div, inv_inv] using h
  rw [paramMeasureOfPoles, Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Set.indicator_of_notMem hne, mul_zero, zero_add,
    atomMeasure_apply hs, tsum_eq_single j hsingle,
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]

end Measure

/-! ## The leg -/

section Leg

variable {R E : ℂ → ℂ} {gam delta C : ℝ} {c lam : ℕ → ℝ}

/-- Near the origin no pole interferes: `‖u‖ < δ ≤ |λ_i|` rules out `λ_i = u`. -/
theorem eventuallyEq_herglotzTsum (hdelta : 0 < delta) (hlam : ∀ i, delta ≤ |lam i|)
    (hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = herglotzTsum gam c lam u) :
    R =ᶠ[𝓝 (0 : ℂ)] herglotzTsum gam c lam := by
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (by simpa [Metric.mem_ball] using hdelta : (0 : ℂ) ∈ Metric.ball (0 : ℂ) delta)] with u hu
  refine hrep u fun i heq => ?_
  have hnorm : ‖u‖ < delta := by simpa [Metric.mem_ball] using hu
  have : ‖((lam i : ℝ) : ℂ)‖ = |lam i| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [heq] at this
  linarith [hlam i]

/-- The normalization of clause (3): `R'(0) = 1` is `γ + Σ_i c_i/λ_i² = 1`. -/
theorem total_of_hasDerivAt_one (hdelta : 0 < delta) (hc : ∀ i, 0 ≤ c i)
    (hlam : ∀ i, delta ≤ |lam i|) (hsum : Summable fun i => c i / lam i ^ 2)
    (hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = herglotzTsum gam c lam u)
    (hR1 : HasDerivAt R 1 0) : gam + (∑' i, c i / lam i ^ 2) = 1 := by
  have hderiv :=
    (hasDerivAt_herglotzTsum_zero (gam := gam) hdelta hc hlam hsum).congr_of_eventuallyEq
      (eventuallyEq_herglotzTsum hdelta hlam hrep)
  have h := hderiv.unique hR1
  have hcast : (((gam + ∑' i, c i / lam i ^ 2 : ℝ)) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast
    push_cast at h
    exact h
  exact_mod_cast hcast

/-- **`eq:parameter-measure` off the poles.**  The regularized partial fraction is the germ of
the transported measure: `R(u) = u(γ + Σ_i m_i/(1 - s_i u))` with `m_i = c_i/λ_i²`,
`s_i = 1/λ_i`.  This is `PickImage.term_partial_fraction` read termwise under the tsum. -/
theorem herglotzTsum_eq_kernel (hdelta : 0 < delta) (hlam : ∀ i, delta ≤ |lam i|) {u : ℂ}
    (hu : ∀ i, (lam i : ℂ) ≠ u) :
    herglotzTsum gam c lam u
      = u * ((gam : ℂ)
        + ∑' i, ((c i / lam i ^ 2 : ℝ) : ℂ) / (1 - ((1 / lam i : ℝ) : ℂ) * u)) := by
  have hl0 : ∀ i, lam i ≠ 0 := fun i hz => by
    have h := hlam i
    rw [hz, abs_zero] at h
    linarith
  have hterm : ∀ i, (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))
      = u * (((c i / lam i ^ 2 : ℝ) : ℂ) / (1 - ((1 / lam i : ℝ) : ℂ) * u)) := by
    intro i
    have hlc : ((lam i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl0 i)
    have hsub : ((lam i : ℝ) : ℂ) - u ≠ 0 := sub_ne_zero.2 (hu i)
    have hden : (1 : ℂ) - ((1 / lam i : ℝ) : ℂ) * u ≠ 0 := by
      have hval : (1 : ℂ) - ((1 / lam i : ℝ) : ℂ) * u
          = (((lam i : ℝ) : ℂ) - u) / ((lam i : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [hval]
      exact div_ne_zero hsub hlc
    push_cast
    field_simp
    ring
  rw [herglotzTsum, tsum_congr hterm, tsum_mul_left, mul_add]
  ring

/-- **`thm:spectral-image`(2) ⟹ (3), at countably many poles.**

The hypotheses are `PickImage.three_of_two`'s, with `Fintype ι` replaced by summability of the
transported masses; the conclusion is the same statement about an honest `Measure ℝ` with
countably many atoms, which is what the paper's "purely atomic" actually asserts.

`hR1` is `R'(0) = 1`; `total_of_hasDerivAt_one` turns it into the normalization
`γ + Σ_i c_i/λ_i² = 1` by term-by-term differentiation, and every other clause follows from that
together with the residue quantization. -/
theorem three_of_two_infinite (hgam : 0 ≤ gam) (hdelta : 0 < delta) (hc : ∀ i, 0 < c i)
    (hlam : ∀ i, delta ≤ |lam i|) (hinj : Function.Injective lam)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|)
    (hsum : Summable fun i => c i / lam i ^ 2)
    (hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = herglotzTsum gam c lam u)
    (hR1 : HasDerivAt R 1 0) :
    gam + (∑' i, c i / lam i ^ 2) = 1 ∧
      IsProbabilityMeasure (paramMeasureOfPoles gam c lam) ∧
      paramMeasureOfPoles gam c lam (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (∀ i, ∃ n : ℕ, c i / lam i ^ 2 = n * |1 / lam i|) ∧
      (∀ j, paramMeasureOfPoles gam c lam {1 / lam j} = ENNReal.ofReal (c j / lam j ^ 2)) ∧
      ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
        R u = u * ((gam : ℂ)
          + ∑' i, ((c i / lam i ^ 2 : ℝ) : ℂ) / (1 - ((1 / lam i : ℝ) : ℂ) * u)) := by
  have hl0 : ∀ i, lam i ≠ 0 := fun i hz => by
    have h := hlam i
    rw [hz, abs_zero] at h
    linarith
  have hm : ∀ i, 0 ≤ c i / lam i ^ 2 := fun i =>
    (div_pos (hc i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hl0 i))))).le
  have hnorm := total_of_hasDerivAt_one hdelta (fun i => (hc i).le) hlam hsum hrep hR1
  refine ⟨hnorm, isProbabilityMeasure_paramMeasureOfPoles hgam hm hsum hnorm,
    paramMeasureOfPoles_compl_Icc hgam hc hl0 hsum hquant hnorm, fun i => ?_,
    fun j => paramMeasureOfPoles_atom hl0 hinj j, fun u hu => ?_⟩
  · obtain ⟨n, hn⟩ := hquant i
    exact ⟨n, quantized_paramMeasureOfPoles (hl0 i) hn⟩
  · rw [hrep u hu, herglotzTsum_eq_kernel hdelta hlam hu]

/-- **The same leg on clause (2) as the paper states it.**

`R` is meromorphic on `ℂ` with simple poles at the real `λ_i` of residue `-c_i` -- stated by
exhibiting the entire remainder `E`, so nothing is assumed about the entire part -- it is real on
the axis, it is Pick on the upper half-plane, and it is normalized by `R(0) = 0`, `R'(0) = 1`.

The analytic step is `Shields.eq_affine_add_regularizedParts_of_pick`: subtracting the principal
parts leaves an affine function with real nonnegative slope, proved from a *lower* bound on
`Im E · Im z` rather than from the Herglotz--Nevanlinna representation.  `R(0) = 0` then pins the
additive constant to zero, because every regularized summand vanishes at the origin. -/
theorem three_of_two_infinite_of_pick (hdelta : 0 < delta) (hc : ∀ i, 0 < c i)
    (hlam : ∀ i, delta ≤ |lam i|) (hinj : Function.Injective lam)
    (hquant : ∀ i, ∃ n : ℕ, c i = n * |lam i|)
    (hC : HasSum (fun i => c i / lam i ^ 2) C) (hE : Differentiable ℂ E)
    (hsplit : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      HasSum (fun i => (c i : ℂ) * (1 / ((lam i : ℂ) - u) - 1 / (lam i : ℂ))) (R u - E u))
    (hconjR : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
      R ((starRingEnd ℂ) u) = (starRingEnd ℂ) (R u))
    (hpick : ∀ z : ℂ, 0 < z.im → 0 ≤ (R z).im) (hR0 : R 0 = 0) (hR1 : HasDerivAt R 1 0) :
    ∃ gam : ℝ, 0 ≤ gam ∧ gam + C = 1 ∧
      IsProbabilityMeasure (paramMeasureOfPoles gam c lam) ∧
      paramMeasureOfPoles gam c lam (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (∀ i, ∃ n : ℕ, c i / lam i ^ 2 = n * |1 / lam i|) ∧
      (∀ j, paramMeasureOfPoles gam c lam {1 / lam j} = ENNReal.ofReal (c j / lam j ^ 2)) ∧
      ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) →
        R u = u * ((gam : ℂ)
          + ∑' i, ((c i / lam i ^ 2 : ℝ) : ℂ) / (1 - ((1 / lam i : ℝ) : ℂ) * u)) := by
  have hl0 : ∀ i, lam i ≠ 0 := fun i hz => by
    have h := hlam i
    rw [hz, abs_zero] at h
    linarith
  obtain ⟨gam, b, hgam, haff⟩ :=
    Shields.eq_affine_add_regularizedParts_of_pick (fun i => (hc i).le) hl0 hE hC hsplit hconjR
      hpick
  -- `R(0) = 0` pins the additive constant: every regularized summand vanishes at the origin
  have hzero : ∀ i, (lam i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hl0 i)
  have hb : b = 0 := by
    have hs0 := hsplit 0 hzero
    have hvanish : ∀ i, (c i : ℂ) * (1 / ((lam i : ℂ) - 0) - 1 / (lam i : ℂ)) = 0 := by
      intro i
      rw [sub_zero, sub_self, mul_zero]
    have h0 : R 0 - E 0 = 0 := by
      have hts := hs0.tsum_eq
      rw [tsum_congr hvanish, tsum_zero] at hts
      exact hts.symm
    have hE0 : E 0 = 0 := by
      rw [hR0, zero_sub, neg_eq_zero] at h0
      exact h0
    have := haff 0
    rw [hE0, mul_zero, zero_add] at this
    exact_mod_cast this.symm
  have hrep : ∀ u : ℂ, (∀ i, (lam i : ℂ) ≠ u) → R u = herglotzTsum gam c lam u := by
    intro u hu
    have hs := hsplit u hu
    rw [herglotzTsum, hs.tsum_eq, haff u, hb]
    push_cast
    ring
  obtain ⟨hnorm, h1, h2, h3, h4, h5⟩ :=
    three_of_two_infinite hgam hdelta hc hlam hinj hquant hC.summable hrep hR1
  rw [hC.tsum_eq] at hnorm
  exact ⟨gam, hgam, hnorm, h1, h2, h3, h4, h5⟩

end Leg

end EdreiRecon
