/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.RayDominance

/-!
# Dominance on a ray, with varying coefficients and a lexicographic order

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
closing step of the converse of `lem:appNF-effective-rank` in the form the rest of the argument
delivers it.

`RayDominance.eventually_raySum_ne_zero` asks the dominant index to have *strictly* the largest
`Re(ν_je^{iψ})`.  The expansion `eq:appNF-exponential-sum` does not present its terms that way:
the exponential is constant on each multi-index `(k_i)`, so many terms share the dominant
exponent and are separated only by the power of `c` — which is the paper's second comparison,
the degree count on `Θ_{i_*}`.  And their coefficients are not constants but functions of `c`
converging to the coefficient, which is what `EffectiveRankLimit.tendsto_det_scaledBlock`
produces.

Both are supplied here:

* `genTerm` — one term `a(R)c^de^{cν}` with a *varying* coefficient.
* `eventually_scale_le` — the numeric comparison at the heart of it: the lexicographic gap
  `σ < σ₀`, or `σ = σ₀` with `d < d₀`, sends the ratio of two such moduli to zero.
* `eventually_genSum_ne_zero` — hence a finite sum of such terms is eventually nonzero as soon as
  one index has a nonzero limiting coefficient and strictly the largest `(σ, d)` in the
  lexicographic order.  No hypothesis constrains the other coefficients beyond their converging.

Sorry-free.
-/

open Filter Topology Complex

namespace NewtonBoundary

/-- One term on the ray with a coefficient that varies with `R`. -/
noncomputable def genTerm (a : ℝ → ℂ) (ν : ℂ) (d : ℕ) (ψ R : ℝ) : ℂ := rayTerm (a R) ν d ψ R

/-- **The lexicographic comparison.**  A term of modulus `A R^de^{Rσ}` is eventually below any
fixed fraction of one of modulus `a₀R^{d₀}e^{Rσ₀}` as soon as `(σ, d) < (σ₀, d₀)`
lexicographically: the exponential gap absorbs any power, and at equal exponentials the strictly
smaller power does the work by itself. -/
theorem eventually_scale_le {A a₀ ε : ℝ} (hA : 0 ≤ A) (ha₀ : 0 < a₀) (hε : 0 < ε)
    {d d₀ : ℕ} {σ σ₀ : ℝ} (hlex : σ < σ₀ ∨ (σ = σ₀ ∧ d < d₀)) :
    ∀ᶠ R : ℝ in atTop, A * R ^ d * Real.exp (R * σ) ≤ ε * (a₀ * R ^ d₀ * Real.exp (R * σ₀)) := by
  rcases hlex with hlt | ⟨heq, hd⟩
  · set δ : ℝ := σ₀ - σ with hδdef
    have hδ : 0 < δ := by simp only [hδdef]; linarith
    have hlim := tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero hδ d
    have hpos : 0 < ε * a₀ / (A + 1) := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hpos), eventually_ge_atTop (1 : ℝ)]
      with R hR hR1
    have hR0 : (0 : ℝ) ≤ R := by linarith
    have hsmall : R ^ d * Real.exp (-(δ * R)) ≤ ε * a₀ / (A + 1) := le_of_lt hR
    have hAle : A * (R ^ d * Real.exp (-(δ * R))) ≤ ε * a₀ := by
      have h1 : A * (R ^ d * Real.exp (-(δ * R))) ≤ A * (ε * a₀ / (A + 1)) :=
        mul_le_mul_of_nonneg_left hsmall hA
      have h2 : A * (ε * a₀ / (A + 1)) ≤ ε * a₀ := by
        rw [mul_div_assoc'] at *
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < A + 1)]
        nlinarith [mul_pos hε ha₀]
      linarith
    have hexp : Real.exp (R * σ) = Real.exp (R * σ₀) * Real.exp (-(δ * R)) := by
      rw [← Real.exp_add, hδdef]
      ring_nf
    have hd₀ : (1 : ℝ) ≤ R ^ d₀ := one_le_pow₀ hR1
    have hE : (0 : ℝ) < Real.exp (R * σ₀) := Real.exp_pos _
    calc A * R ^ d * Real.exp (R * σ)
        = (A * (R ^ d * Real.exp (-(δ * R)))) * Real.exp (R * σ₀) := by rw [hexp]; ring
      _ ≤ (ε * a₀) * Real.exp (R * σ₀) := mul_le_mul_of_nonneg_right hAle hE.le
      _ ≤ (ε * a₀) * (R ^ d₀ * Real.exp (R * σ₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hE, hd₀]
      _ = ε * (a₀ * R ^ d₀ * Real.exp (R * σ₀)) := by ring
  · subst heq
    have hstep : ∃ q : ℕ, d₀ = d + (q + 1) := ⟨d₀ - d - 1, by omega⟩
    obtain ⟨q, hq⟩ := hstep
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (A / (ε * a₀))]
      with R hR1 hR2
    have hR0 : (0 : ℝ) < R := by linarith
    have hAR : A ≤ ε * a₀ * R := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < ε * a₀)] at hR2
      linarith
    have hq1 : (1 : ℝ) ≤ R ^ q := one_le_pow₀ hR1
    have hpowd : (0 : ℝ) < R ^ d := by positivity
    have hE : (0 : ℝ) < Real.exp (R * σ) := Real.exp_pos _
    have hkey : A * R ^ d ≤ ε * (a₀ * R ^ d₀) := by
      have hpos : 0 < ε * a₀ * R := by positivity
      have s1 : A * R ^ d ≤ (ε * a₀ * R) * R ^ d := mul_le_mul_of_nonneg_right hAR hpowd.le
      have s2 : (ε * a₀ * R) * R ^ d ≤ (ε * a₀ * R) * R ^ d * R ^ q := by
        nlinarith [mul_pos hpos hpowd, hq1]
      have s3 : (ε * a₀ * R) * R ^ d * R ^ q = ε * (a₀ * R ^ d₀) := by
        rw [hq, pow_add, pow_succ]; ring
      linarith
    calc A * R ^ d * Real.exp (R * σ)
        = (A * R ^ d) * Real.exp (R * σ) := rfl
      _ ≤ (ε * (a₀ * R ^ d₀)) * Real.exp (R * σ) := mul_le_mul_of_nonneg_right hkey hE.le
      _ = ε * (a₀ * R ^ d₀ * Real.exp (R * σ)) := by ring

/-- **The dominance, lexicographically and with varying coefficients.**  A finite sum of terms
`a_j(R)c^{d_j}e^{cν_j}` on the ray `c = Re^{iψ}` is nonzero for all large `R` as soon as one index
has a nonzero limiting coefficient and strictly the largest pair `(Re(ν_je^{iψ}), d_j)` in the
lexicographic order. -/
theorem eventually_genSum_ne_zero {n : ℕ} {a : Fin n → ℝ → ℂ} {L ν : Fin n → ℂ} {d : Fin n → ℕ}
    {ψ : ℝ} (j₀ : Fin n) (hconv : ∀ j, Tendsto (a j) atTop (𝓝 (L j))) (hL : L j₀ ≠ 0)
    (hlex : ∀ j, j ≠ j₀ →
      (ν j * Complex.exp ((ψ : ℂ) * I)).re < (ν j₀ * Complex.exp ((ψ : ℂ) * I)).re ∨
        ((ν j * Complex.exp ((ψ : ℂ) * I)).re = (ν j₀ * Complex.exp ((ψ : ℂ) * I)).re
          ∧ d j < d j₀)) :
    ∀ᶠ R : ℝ in atTop, ∑ j, genTerm (a j) (ν j) (d j) ψ R ≠ 0 := by
  classical
  set ε : ℝ := 1 / (2 * n) with hεdef
  have hn : 0 < n := Fin.pos j₀
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hL0 : 0 < ‖L j₀‖ := norm_pos_iff.mpr hL
  have hnorm : ∀ j, Tendsto (fun R => ‖a j R‖) atTop (𝓝 ‖L j‖) := fun j => (hconv j).norm
  have hdom : ∀ᶠ R : ℝ in atTop, ‖L j₀‖ / 2 ≤ ‖a j₀ R‖ := by
    have := (hnorm j₀).eventually (eventually_gt_nhds (by linarith : ‖L j₀‖ / 2 < ‖L j₀‖))
    filter_upwards [this] with R hR
    exact hR.le
  have hbdd : ∀ j, ∀ᶠ R : ℝ in atTop, ‖a j R‖ ≤ ‖L j‖ + 1 := by
    intro j
    have := (hnorm j).eventually (eventually_lt_nhds (by linarith : ‖L j‖ < ‖L j‖ + 1))
    filter_upwards [this] with R hR
    exact hR.le
  have hall : ∀ᶠ R : ℝ in atTop, ∀ j ∈ Finset.univ.erase j₀,
      ‖genTerm (a j) (ν j) (d j) ψ R‖ ≤ ε * ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖ := by
    rw [eventually_all_finset]
    intro j hj
    have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
    have hscale := eventually_scale_le (A := ‖L j‖ + 1) (a₀ := ‖L j₀‖ / 2) (ε := ε)
      (by positivity) (by linarith) hε (d := d j) (d₀ := d j₀) (hlex j hjne)
    filter_upwards [hscale, hbdd j, hdom, eventually_ge_atTop (0 : ℝ)] with R hs hb hdo hR0
    rw [genTerm, genTerm, norm_rayTerm hR0, norm_rayTerm hR0]
    have h1 : ‖a j R‖ * R ^ d j * Real.exp (R * (ν j * Complex.exp ((ψ : ℂ) * I)).re)
        ≤ (‖L j‖ + 1) * R ^ d j * Real.exp (R * (ν j * Complex.exp ((ψ : ℂ) * I)).re) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    have h2 : ε * (‖L j₀‖ / 2 * R ^ d j₀
          * Real.exp (R * (ν j₀ * Complex.exp ((ψ : ℂ) * I)).re))
        ≤ ε * (‖a j₀ R‖ * R ^ d j₀
          * Real.exp (R * (ν j₀ * Complex.exp ((ψ : ℂ) * I)).re)) := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hdo (by positivity)
    linarith
  filter_upwards [hall, hdom, eventually_gt_atTop (0 : ℝ)] with R hR hdo hRpos hzero
  have hdompos : 0 < ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖ := by
    rw [genTerm, norm_rayTerm hRpos.le]
    have : 0 < ‖a j₀ R‖ := by linarith
    positivity
  have htail : ∑ j ∈ Finset.univ.erase j₀, ‖genTerm (a j) (ν j) (d j) ψ R‖
      ≤ (n : ℝ) * (ε * ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖) := by
    calc ∑ j ∈ Finset.univ.erase j₀, ‖genTerm (a j) (ν j) (d j) ψ R‖
        ≤ ∑ _j ∈ Finset.univ.erase j₀, ε * ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖ :=
          Finset.sum_le_sum hR
      _ = ((Finset.univ.erase j₀).card : ℝ) * (ε * ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε * ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.erase j₀).card ≤ n := by simp
          exact_mod_cast hcard
  have hhalf : (n : ℝ) * ε = 1 / 2 := by
    rw [hεdef]
    field_simp
  have hsplit : genTerm (a j₀) (ν j₀) (d j₀) ψ R
      = -∑ j ∈ Finset.univ.erase j₀, genTerm (a j) (ν j) (d j) ψ R := by
    have hmem : j₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j₀
    rw [← Finset.sum_erase_add _ _ hmem] at hzero
    linear_combination hzero
  have hle : ‖genTerm (a j₀) (ν j₀) (d j₀) ψ R‖
      ≤ ∑ j ∈ Finset.univ.erase j₀, ‖genTerm (a j) (ν j) (d j) ψ R‖ := by
    rw [hsplit, norm_neg]
    exact norm_sum_le _ _
  nlinarith [hle, htail, hdompos, hhalf]

end NewtonBoundary
