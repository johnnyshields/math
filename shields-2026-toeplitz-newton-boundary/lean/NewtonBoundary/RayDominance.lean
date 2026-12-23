import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Common

/-!
# Dominance of one exponential term along a ray

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), the closing step of the converse of
`lem:appNF-effective-rank`.

After the block-matching expansion `eq:appNF-VGV`, the quantity whose non-vanishing is wanted
is a finite sum of terms

    a_j · c^{d_j} · e^{c ν_j},        c = R e^{iψ},

one per admissible multi-index: `a_j` is the coefficient `appNF_leading_coeff_ne_zero` shows
nonzero for the greedy index, `d_j` collects the powers of `c`, and `ν_j = ∑_i k_i ζ_i` is the
exponent the matching contributes.  The appendix concludes by letting `R → ∞` along the ray and
observing that the greedy term dominates the finitely many others.

That is what is proved here, in the form the conclusion needs: **strictly largest real part
wins**, whatever the polynomial prefactors.  An exponential gap `Re(ν_{j₀}e^{iψ}) > Re(ν_je^{iψ})`
beats any fixed power of `R`, so a single nonzero coefficient at the maximizing index forces the
whole sum to be nonzero for all large `R` — and therefore not identically zero.

Proved here:

* `tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero` — `R^k e^{-δR} → 0` for `δ > 0`, Mathlib's
  `tendsto_pow_mul_exp_neg_atTop_nhds_zero` rescaled.
* `norm_rayTerm` — the modulus of one term on the ray, `‖a‖R^d e^{Rσ}` with
  `σ = Re(ν e^{iψ})`.
* `eventually_norm_rayTerm_le` — each subdominant term is eventually below any fixed positive
  fraction of the dominant one.
* `eventually_raySum_ne_zero` — **the dominance.**  With `a_{j₀} ≠ 0` and
  `Re(ν_je^{iψ}) < Re(ν_{j₀}e^{iψ})` for every `j ≠ j₀`, the sum is nonzero for all large `R`.
* `raySum_ne_zero` — the same conclusion as a bare existence statement, which is the form
  "`𝒥_k ≢ 0`" is used in.

**Scope.**  This is the analytic half of the appendix's last step, stated for an abstract
family.  Its combinatorial half — that the greedy multi-index is the unique maximizer — is
`EffectiveRank.exists_unique_strict_max`, and the identification of the `a_j`, `d_j`, `ν_j` with
the matching minors of `eq:appNF-VGV` is the part of the converse that remains unformalized.  No
hypothesis here says the `ν_j` are distinct or the `d_j` bounded: only the one strict inequality
is used, and the prefactor exponents are arbitrary.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Filter

open scoped Topology

/-! ### The limit that makes an exponential gap beat a power -/

/-- `R^k e^{-δR} → 0` for every `δ > 0` and every `k`.  Mathlib has the case `δ = 1`; the
rescaling is what lets a gap of size `δ` in the real parts absorb a fixed power of `R`. -/
theorem tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ k * Real.exp (-(δ * R))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => (δ * x) ^ k * Real.exp (-(δ * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hδ)
  have hconst := hbase.const_mul ((δ ^ k)⁻¹)
  rw [mul_zero] at hconst
  refine hconst.congr fun R => ?_
  rw [mul_pow]
  field_simp

/-! ### One term on the ray -/

/-- The ray `c = R e^{iψ}`. -/
noncomputable def ray (ψ : ℝ) (R : ℝ) : ℂ := (R : ℂ) * Complex.exp ((ψ : ℂ) * I)

/-- One term of the sum: `a · c^d · e^{cν}` at `c = R e^{iψ}`. -/
noncomputable def rayTerm (a ν : ℂ) (d : ℕ) (ψ R : ℝ) : ℂ :=
  a * ray ψ R ^ d * Complex.exp (ray ψ R * ν)

/-- **The modulus of one term on the ray.**  `‖a c^d e^{cν}‖ = ‖a‖ R^d e^{Rσ}` with
`σ = Re(ν e^{iψ})`: the phase drops out of the power and the exponential contributes only the
real part, which is the whole reason the comparison below is between real numbers. -/
theorem norm_rayTerm {a ν : ℂ} {d : ℕ} {ψ R : ℝ} (hR : 0 ≤ R) :
    ‖rayTerm a ν d ψ R‖
      = ‖a‖ * R ^ d * Real.exp (R * (ν * Complex.exp ((ψ : ℂ) * I)).re) := by
  have hre : ((R : ℂ) * Complex.exp ((ψ : ℂ) * I) * ν).re
      = R * (ν * Complex.exp ((ψ : ℂ) * I)).re := by
    rw [show ((R : ℂ) * Complex.exp ((ψ : ℂ) * I) * ν)
        = (R : ℂ) * (ν * Complex.exp ((ψ : ℂ) * I)) by ring]
    simp
  rw [rayTerm, ray, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, mul_one, Complex.norm_exp, hre]

/-! ### The comparison -/

/-- Each subdominant term is eventually below any fixed positive fraction of the dominant one.
The gap `δ = σ_{j₀} - σ_j > 0` in the real parts absorbs both the ratio of the powers — bounded
by `R^{d}` once `R ≥ 1`, since the dominant power is then at least one — and the constant. -/
theorem eventually_norm_rayTerm_le {a a₀ ν ν₀ : ℂ} {d d₀ : ℕ} {ψ ε : ℝ} (ha₀ : a₀ ≠ 0)
    (hε : 0 < ε)
    (hlt : (ν * Complex.exp ((ψ : ℂ) * I)).re < (ν₀ * Complex.exp ((ψ : ℂ) * I)).re) :
    ∀ᶠ R : ℝ in atTop,
      ‖rayTerm a ν d ψ R‖ ≤ ε * ‖rayTerm a₀ ν₀ d₀ ψ R‖ := by
  set σ := (ν * Complex.exp ((ψ : ℂ) * I)).re with hσ
  set σ₀ := (ν₀ * Complex.exp ((ψ : ℂ) * I)).re with hσ₀
  set δ := σ₀ - σ with hδdef
  have hδ : 0 < δ := by simp only [hδdef]; linarith
  have ha₀norm : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  have hlim := tendsto_pow_mul_exp_neg_mul_atTop_nhds_zero hδ d
  have hbound : ∀ᶠ R : ℝ in atTop,
      ‖a‖ * (R ^ d * Real.exp (-(δ * R))) ≤ ε * ‖a₀‖ := by
    rcases eq_or_lt_of_le (norm_nonneg a) with h | h
    · filter_upwards with R
      rw [← h, zero_mul]
      positivity
    · have hpos : 0 < ε * ‖a₀‖ / ‖a‖ := by positivity
      filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with R hR
      have hRle : R ^ d * Real.exp (-(δ * R)) ≤ ε * ‖a₀‖ / ‖a‖ := le_of_lt hR
      calc ‖a‖ * (R ^ d * Real.exp (-(δ * R))) ≤ ‖a‖ * (ε * ‖a₀‖ / ‖a‖) :=
            mul_le_mul_of_nonneg_left hRle h.le
        _ = ε * ‖a₀‖ := by field_simp
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with R hR hR1
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hpow : (1 : ℝ) ≤ R ^ d₀ := one_le_pow₀ hR1
  rw [norm_rayTerm hR0, norm_rayTerm hR0, ← hσ, ← hσ₀]
  -- `e^{Rσ} = e^{Rσ₀} · e^{-(δR)}`, so the whole comparison is the bound just obtained.
  have hexp : Real.exp (R * σ) = Real.exp (R * σ₀) * Real.exp (-(δ * R)) := by
    rw [← Real.exp_add, hδdef]
    ring_nf
  have hexp₀ : 0 < Real.exp (R * σ₀) := Real.exp_pos _
  calc ‖a‖ * R ^ d * Real.exp (R * σ)
      = (‖a‖ * (R ^ d * Real.exp (-(δ * R)))) * Real.exp (R * σ₀) := by rw [hexp]; ring
    _ ≤ (ε * ‖a₀‖) * Real.exp (R * σ₀) := mul_le_mul_of_nonneg_right hR hexp₀.le
    _ ≤ (ε * ‖a₀‖) * (R ^ d₀ * Real.exp (R * σ₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [hexp₀, hpow]
    _ = ε * (‖a₀‖ * R ^ d₀ * Real.exp (R * σ₀)) := by ring

/-! ### The dominance -/

/-- **The closing step of the converse of `lem:appNF-effective-rank`.**  A finite sum of terms
`a_j c^{d_j} e^{cν_j}` on the ray `c = R e^{iψ}` is nonzero for all large `R`, provided one
index has a nonzero coefficient and strictly the largest `Re(ν_je^{iψ})`.

The polynomial prefactors are irrelevant: the exponential gap dominates any fixed power.  No
hypothesis constrains the other coefficients, so this is exactly "the greedy term dominates the
finitely many others". -/
theorem eventually_raySum_ne_zero {n : ℕ} {a ν : Fin n → ℂ} {d : Fin n → ℕ} {ψ : ℝ}
    (j₀ : Fin n) (ha : a j₀ ≠ 0)
    (hmax : ∀ j, j ≠ j₀ → (ν j * Complex.exp ((ψ : ℂ) * I)).re
        < (ν j₀ * Complex.exp ((ψ : ℂ) * I)).re) :
    ∀ᶠ R : ℝ in atTop, ∑ j, rayTerm (a j) (ν j) (d j) ψ R ≠ 0 := by
  classical
  set ε : ℝ := 1 / (2 * n) with hεdef
  have hn : 0 < n := Fin.pos j₀
  have hε : 0 < ε := by rw [hεdef]; positivity
  -- Every subdominant term is eventually below `ε` times the dominant one.
  have hall : ∀ᶠ R : ℝ in atTop, ∀ j ∈ Finset.univ.erase j₀,
      ‖rayTerm (a j) (ν j) (d j) ψ R‖ ≤ ε * ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖ := by
    rw [eventually_all_finset]
    intro j hj
    exact eventually_norm_rayTerm_le ha hε (hmax j (Finset.ne_of_mem_erase hj))
  filter_upwards [hall, eventually_gt_atTop (0 : ℝ)] with R hR hRpos hzero
  have hdom : 0 < ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖ := by
    rw [norm_rayTerm hRpos.le]
    have : 0 < ‖a j₀‖ := norm_pos_iff.mpr ha
    positivity
  -- The tail is at most `n·ε = 1/2` of the dominant term, so it cannot cancel it.
  have htail : ∑ j ∈ Finset.univ.erase j₀, ‖rayTerm (a j) (ν j) (d j) ψ R‖
      ≤ (n : ℝ) * (ε * ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖) := by
    calc ∑ j ∈ Finset.univ.erase j₀, ‖rayTerm (a j) (ν j) (d j) ψ R‖
        ≤ ∑ _j ∈ Finset.univ.erase j₀, ε * ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖ :=
          Finset.sum_le_sum hR
      _ = ((Finset.univ.erase j₀).card : ℝ) * (ε * ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε * ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.erase j₀).card ≤ n := by simp
          exact_mod_cast hcard
  have hhalf : (n : ℝ) * ε = 1 / 2 := by
    rw [hεdef]
    field_simp
  -- The dominant term equals minus the tail, so its norm is at most the tail's.
  have hsplit : rayTerm (a j₀) (ν j₀) (d j₀) ψ R
      = -∑ j ∈ Finset.univ.erase j₀, rayTerm (a j) (ν j) (d j) ψ R := by
    have hmem : j₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j₀
    rw [← Finset.sum_erase_add _ _ hmem] at hzero
    linear_combination hzero
  have hle : ‖rayTerm (a j₀) (ν j₀) (d j₀) ψ R‖
      ≤ ∑ j ∈ Finset.univ.erase j₀, ‖rayTerm (a j) (ν j) (d j) ψ R‖ := by
    rw [hsplit, norm_neg]
    exact norm_sum_le _ _
  nlinarith [hle, htail, hdom, hhalf]

/-- The dominance as a bare non-vanishing statement: some `R` makes the sum nonzero, so the
family is not identically zero on the ray. -/
theorem raySum_ne_zero {n : ℕ} {a ν : Fin n → ℂ} {d : Fin n → ℕ} {ψ : ℝ}
    (j₀ : Fin n) (ha : a j₀ ≠ 0)
    (hmax : ∀ j, j ≠ j₀ → (ν j * Complex.exp ((ψ : ℂ) * I)).re
        < (ν j₀ * Complex.exp ((ψ : ℂ) * I)).re) :
    ∃ R : ℝ, ∑ j, rayTerm (a j) (ν j) (d j) ψ R ≠ 0 :=
  (eventually_raySum_ne_zero j₀ ha hmax).exists

end NewtonBoundary
