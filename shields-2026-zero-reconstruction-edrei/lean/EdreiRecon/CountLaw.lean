import Mathlib
import EdreiRecon.Core

/-!
# The Pólya-frequency count law and projective rigidity

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3.4 «Projective rigidity»
(`subsec:scalar-rigidity`, `cor:all-arrays-recovered`, `cor:count-law`).

A Schoenberg--Edrei symbol with finitely many parameters is the formal power series
`symbolSeries γ α β = e^{γz} ∏_i (1 + α_i z) ∏_j (1 - β_j z)⁻¹`.  Three statements about
it are proved here.

* The count law (`cor:count-law`).  `pgf_countLaw` identifies `symbolSeries γ α β` divided
  by its value `symbolAtOne γ α β` at `z = 1` with the probability generating function of
  a `PMF ℕ`: an independent sum of one Poisson`(γ)`, one Bernoulli`(α_i/(1+α_i))` per
  numerator parameter, and one Geometric`(1 - β_j)` on `ℕ₀` per denominator parameter.
  The mathematical core is `pgf_convPMF`, that the generating function of a sum of
  independent laws on `ℕ₀` is the product of their generating functions, together with
  the three closed forms `pgf_poissonLaw`, `pgf_bernoulliLaw`, `pgf_geomLaw`.  The
  hypothesis `β_j < 1` that makes the normalization legitimate is supplied by
  `beta_lt_one` from the normalization `γ + ∑ α_i + ∑ β_j = 1` and the exclusion of the
  degenerate symbol `(1-z)⁻¹`; `exists_bound_lt_one` is the countable form of the
  uniform bound, from summability of the parameters alone.  `hasSum_coeff_symbolSeries`
  is the analytic payoff: the coefficients of `D(z)/D(1)` sum to one, so `D` converges at
  `z = 1` and its radius of convergence is at least one.

* Projective rigidity (`cor:all-arrays-recovered`).  `symbolSeries_rigid` proves that a
  finite symbol with strictly positive parameters determines `γ` and both parameter
  multisets.  The transcendence step is `eq_zero_of_rescale_exp_mul_poly`: a formal
  `e^{γz}` times a nonzero polynomial is a polynomial only when `γ = 0`.

* The dilation.  `det_dilate_toeplitz` (equivalently `toeplitzMinor_dilate`) is the
  factor `c^{kn}` picked up by the `n × n` Toeplitz minor at shift `k` under `d_m ↦ c^m
  d_m`, and `dilation_not_summable` is the caveat that a dilation large enough to carry a
  denominator parameter to the unit circle destroys summability, so the dilated symbol has
  no value at `z = 1` to normalize by.

Sorry-free.
-/

namespace EdreiRecon

open scoped ENNReal Nat
open PowerSeries

/-! ## Probability generating functions -/

/-- The probability generating function of a law on `ℕ₀`, as a formal power series over `ℝ`. -/
noncomputable def pgf (p : PMF ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (p n).toReal

@[simp] theorem coeff_pgf (p : PMF ℕ) (n : ℕ) : coeff n (pgf p) = (p n).toReal :=
  coeff_mk _ _

/-- The coefficients of a generating function sum to one.  Equivalently, the series
converges at `z = 1` with value `1`, so its radius of convergence is at least one. -/
theorem hasSum_coeff_pgf (p : PMF ℕ) : HasSum (fun n => coeff n (pgf p)) 1 := by
  simp only [coeff_pgf]
  have h1 : ∑' n, p n ≠ ⊤ := by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
  have h2 := ENNReal.hasSum_toReal h1
  rwa [← ENNReal.tsum_toReal_eq fun n => p.apply_ne_top n, PMF.tsum_coe,
    ENNReal.toReal_one] at h2

/-- The law of the sum of two independent `ℕ₀`-valued variables. -/
noncomputable def convPMF (p q : PMF ℕ) : PMF ℕ :=
  p.bind fun a => q.map (a + ·)

theorem convPMF_apply (p q : PMF ℕ) (n : ℕ) :
    convPMF p q n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p ij.1 * q ij.2 := by
  have inner : ∀ a : ℕ, (q.map (a + ·)) n = if a ≤ n then q (n - a) else 0 := by
    intro a
    rw [PMF.map_apply]
    by_cases h : a ≤ n
    · rw [ite_eq_left h]
      have key : ∀ b : ℕ, (n = a + b) ↔ (b = n - a) := fun b => by omega
      simp only [key]
      rw [tsum_eq_single (n - a) fun b hb => by simp [hb]]
      simp
    · rw [ite_eq_right h]
      exact ENNReal.summable.tsum_eq_zero_iff.2 fun b => ite_eq_right (by omega)
  rw [convPMF, PMF.bind_apply]
  simp only [inner, mul_ite, mul_zero]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (by
    intro b hb
    simp only [Finset.mem_range, not_lt] at hb
    exact ite_eq_right (by omega))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Finset.mem_range] at ha
  exact ite_eq_left (by omega)

/-- The generating function of an independent sum is the product of the generating functions. -/
theorem pgf_convPMF (p q : PMF ℕ) : pgf (convPMF p q) = pgf p * pgf q := by
  ext n
  rw [coeff_pgf, convPMF_apply, coeff_mul]
  rw [ENNReal.toReal_sum fun ij _ =>
    ENNReal.mul_ne_top (p.apply_ne_top ij.1) (q.apply_ne_top ij.2)]
  exact Finset.sum_congr rfl fun ij _ => by rw [ENNReal.toReal_mul, coeff_pgf, coeff_pgf]

/-- The law of a finite independent sum, indexed by a list of component laws. -/
noncomputable def convList : List (PMF ℕ) → PMF ℕ
  | [] => PMF.pure 0
  | p :: ps => convPMF p (convList ps)

@[simp] theorem pgf_pure_zero : pgf (PMF.pure 0) = 1 := by
  ext n
  rw [coeff_pgf, PMF.pure_apply, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- The generating function of an independent sum is the product of the generating functions. -/
theorem pgf_convList (ps : List (PMF ℕ)) : pgf (convList ps) = (ps.map pgf).prod := by
  induction ps with
  | nil => simp [convList]
  | cons p ps ih => rw [convList, pgf_convPMF, List.map_cons, List.prod_cons, ih]

/-! ## The three component laws

Mathlib's `ProbabilityTheory.poissonPMF` and `ProbabilityTheory.geometricPMF` are `PMF ℕ`-valued
but deprecated in favor of measure-valued replacements, and `PMF.bernoulli` is deprecated and
lives on `Bool`; the three laws are therefore built here, on `ℕ₀`, from the surviving
normalization lemma for the Poisson case. -/

private theorem hasSum_ofReal_one {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (h : HasSum f 1) :
    HasSum (fun n => ENNReal.ofReal (f n)) 1 := by
  have hsum : ∑' n, ENNReal.ofReal (f n) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq, ENNReal.ofReal_one]
  exact hsum ▸ ENNReal.summable.hasSum

private theorem poisson_term_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    0 ≤ Real.exp (-γ) * γ ^ n / n ! :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hγ n)) (Nat.cast_nonneg _)

/-- `Poisson(γ)` on `ℕ₀`: mass `e^{-γ}γⁿ/n!` at `n`. -/
noncomputable def poissonLaw (γ : ℝ) (hγ : 0 ≤ γ) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (Real.exp (-γ) * γ ^ n / n !),
    hasSum_ofReal_one (poisson_term_nonneg hγ)
      (ProbabilityTheory.hasSum_one_poissonMeasure ⟨γ, hγ⟩)⟩

@[simp] theorem poissonLaw_apply (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    poissonLaw γ hγ n = ENNReal.ofReal (Real.exp (-γ) * γ ^ n / n !) := rfl

/-- `Geom(q)` on `ℕ₀`: mass `q(1-q)ⁿ` at `n`, the number of failures before the first success. -/
noncomputable def geomLaw (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (q * (1 - q) ^ n), by
    refine hasSum_ofReal_one (fun n => by positivity [sub_nonneg.mpr h1]) ?_
    have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h1) (sub_lt_self 1 h0)).mul_left q
    rwa [sub_sub_cancel, mul_inv_cancel₀ h0.ne'] at h⟩

@[simp] theorem geomLaw_apply (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1) (n : ℕ) :
    geomLaw q h0 h1 n = ENNReal.ofReal (q * (1 - q) ^ n) := rfl

/-- `Bernoulli(q)` as a law on `ℕ₀`, supported on `{0,1}`. -/
noncomputable def bernoulliLaw (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : PMF ℕ :=
  PMF.ofFinset
    (fun n => if n = 0 then ENNReal.ofReal (1 - q) else if n = 1 then ENNReal.ofReal q else 0)
    {0, 1}
    (by
      have e0 : (if (0 : ℕ) = 0 then ENNReal.ofReal (1 - q) else
          if (0 : ℕ) = 1 then ENNReal.ofReal q else 0) = ENNReal.ofReal (1 - q) := by simp
      have e1 : (if (1 : ℕ) = 0 then ENNReal.ofReal (1 - q) else
          if (1 : ℕ) = 1 then ENNReal.ofReal q else 0) = ENNReal.ofReal q := by simp
      rw [Finset.sum_insert (by simp), Finset.sum_singleton, e0, e1,
        ← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one])
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [ite_eq_right ha.1, ite_eq_right ha.2])

@[simp] theorem bernoulliLaw_apply (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    bernoulliLaw q h0 h1 n =
      if n = 0 then ENNReal.ofReal (1 - q) else if n = 1 then ENNReal.ofReal q else 0 := rfl

/-! ## Generating functions of the component laws -/

/-- The formal power series `1/(1-βz)`. -/
noncomputable def geomSeries (β : ℝ) : PowerSeries ℝ := mk fun n => β ^ n

@[simp] theorem coeff_geomSeries (β : ℝ) (n : ℕ) : coeff n (geomSeries β) = β ^ n := coeff_mk _ _

/-- `geomSeries β` is the inverse of `1 - βz`, which is what its name asserts. -/
theorem geomSeries_mul_one_sub (β : ℝ) : geomSeries β * (1 - C β * X) = 1 := by
  have hg : geomSeries β = rescale β (mk 1) := by ext n; simp [geomSeries]
  rw [hg, ← rescale_X, ← map_one (rescale β), ← map_sub, ← map_mul,
    mk_one_mul_one_sub_eq_one, map_one]

theorem pgf_poissonLaw (γ : ℝ) (hγ : 0 ≤ γ) :
    pgf (poissonLaw γ hγ) = C (Real.exp (-γ)) * rescale γ (exp ℝ) := by
  ext n
  rw [coeff_pgf, poissonLaw_apply, ENNReal.toReal_ofReal (poisson_term_nonneg hγ n),
    coeff_C_mul, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast]
  ring

theorem pgf_geomLaw (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1) :
    pgf (geomLaw q h0 h1) = C q * geomSeries (1 - q) := by
  ext n
  rw [coeff_pgf, geomLaw_apply,
    ENNReal.toReal_ofReal (by positivity [sub_nonneg.mpr h1]), coeff_C_mul, coeff_geomSeries]

theorem pgf_bernoulliLaw (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    pgf (bernoulliLaw q h0 h1) = C (1 - q) + C q * X := by
  ext n
  rw [coeff_pgf, bernoulliLaw_apply, map_add, coeff_C, coeff_C_mul, coeff_X]
  match n with
  | 0 => simp [ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 - q by linarith)]
  | 1 => simp [ENNReal.toReal_ofReal h0]
  | (n + 2) => simp

/-! ## The normalized symbol and its count law -/

/-- The Schoenberg--Edrei symbol `e^{γz} ∏_i (1 + α_i z) / ∏_j (1 - β_j z)` as a formal
power series, with finitely many `α` and `β`.  The reciprocal factors are the
geometric series, so no inversion is performed. -/
noncomputable def symbolSeries {m k : ℕ} (γ : ℝ) (α : Fin m → ℝ) (β : Fin k → ℝ) :
    PowerSeries ℝ :=
  rescale γ (exp ℝ) * (∏ i, (1 + C (α i) * X)) * ∏ j, geomSeries (β j)

/-- The value `D(1) = e^{γ} ∏_i (1 + α_i) / ∏_j (1 - β_j)` of the symbol at `z = 1`. -/
noncomputable def symbolAtOne {m k : ℕ} (γ : ℝ) (α : Fin m → ℝ) (β : Fin k → ℝ) : ℝ :=
  Real.exp γ * (∏ i, (1 + α i)) / ∏ j, (1 - β j)

private theorem bern_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a / (1 + a) :=
  div_nonneg ha (by linarith)

private theorem bern_le_one {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

/-- The law of `N = N_γ + ∑_i N_i + ∑_j N'_j` with `N_γ ~ Poisson(γ)`,
`N_i ~ Bernoulli(α_i/(1+α_i))` and `N'_j ~ Geom(1-β_j)` on `ℕ₀`, all independent:
the convolution of the component laws. -/
noncomputable def countLaw {m k : ℕ} (γ : ℝ) (hγ : 0 ≤ γ) (α : Fin m → ℝ) (hα : ∀ i, 0 ≤ α i)
    (β : Fin k → ℝ) (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1) : PMF ℕ :=
  convList (poissonLaw γ hγ ::
    ((List.ofFn fun i => bernoulliLaw (α i / (1 + α i)) (bern_nonneg (hα i)) (bern_le_one (hα i)))
      ++ List.ofFn fun j =>
        geomLaw (1 - β j) (by linarith [hβ1 j]) (by linarith [hβ0 j])))

/-- The Bernoulli factor in the form it enters the symbol: with `q = α/(1+α)`,
`(1-q) + qz = (1 + αz)/(1 + α)`. -/
theorem pgf_bernoulli_symbol {a : ℝ} (ha : 0 ≤ a) :
    pgf (bernoulliLaw (a / (1 + a)) (bern_nonneg ha) (bern_le_one ha))
      = C (1 + a)⁻¹ * (1 + C a * X) := by
  have h1 : (0 : ℝ) < 1 + a := by linarith
  have e0 : 1 - a / (1 + a) = (1 + a)⁻¹ := by field_simp; ring
  have e1 : a / (1 + a) = (1 + a)⁻¹ * a := by rw [inv_mul_eq_div]
  rw [pgf_bernoulliLaw, e0, e1, map_mul]
  ring

/-- The generating function of the count law is the symbol normalized to total mass one:
`D(z)/D(1)`. -/
theorem pgf_countLaw {m k : ℕ} (γ : ℝ) (hγ : 0 ≤ γ) (α : Fin m → ℝ) (hα : ∀ i, 0 ≤ α i)
    (β : Fin k → ℝ) (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1) :
    pgf (countLaw γ hγ α hα β hβ0 hβ1)
      = C (symbolAtOne γ α β)⁻¹ * symbolSeries γ α β := by
  rw [countLaw, pgf_convList]
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]
  rw [pgf_poissonLaw]
  rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => pgf_bernoulli_symbol (hα i)]
  rw [Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) =>
    pgf_geomLaw (1 - β j) (by linarith [hβ1 j]) (by linarith [hβ0 j])]
  simp only [sub_sub_cancel, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_inv_distrib]
  rw [symbolSeries, symbolAtOne, inv_div, div_eq_mul_inv, mul_inv, Real.exp_neg,
    map_mul, map_mul]
  set E := rescale γ (exp ℝ)
  set P := ∏ i, (1 + C (α i) * X)
  set G := ∏ j, geomSeries (β j)
  ring

/-- The count law read off the symbol: the coefficients of `D(z)/D(1)` are nonnegative and
sum to one, so `D` converges at `z = 1` and the normalized symbol is the generating
function of a law on `ℕ₀`. -/
theorem hasSum_coeff_symbolSeries {m k : ℕ} (γ : ℝ) (hγ : 0 ≤ γ) (α : Fin m → ℝ)
    (hα : ∀ i, 0 ≤ α i) (β : Fin k → ℝ) (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1) :
    HasSum (fun n => coeff n (C (symbolAtOne γ α β)⁻¹ * symbolSeries γ α β)) 1 := by
  rw [← pgf_countLaw γ hγ α hα β hβ0 hβ1]
  exact hasSum_coeff_pgf _

/-! ## The normalization chain

Under `eq:Qn`'s normalization `γ + ∑ α_i + ∑ β_j = 1` with all parameters nonnegative,
every `β_j` is at most one, and a `β_j` equal to one forces every other parameter to
vanish — leaving the symbol `1/(1-z)`, whose limiting zero measure is `δ_1`.  Excluding
that one symbol gives `β_j < 1` for all `j`, hence `D(1) > 0` and finite. -/

@[simp] theorem geomSeries_zero : geomSeries (0 : ℝ) = 1 := by
  ext n
  rw [coeff_geomSeries, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [ite_eq_right (by omega), zero_pow (by omega)]

theorem beta_le_one {m k : ℕ} {γ : ℝ} {α : Fin m → ℝ} {β : Fin k → ℝ}
    (hγ : 0 ≤ γ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsum : γ + (∑ i, α i) + ∑ j, β j = 1) (j : Fin k) : β j ≤ 1 := by
  have h1 : β j ≤ ∑ j', β j' :=
    Finset.single_le_sum (fun j' _ => hβ j') (Finset.mem_univ j)
  have h2 : (0 : ℝ) ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα i
  linarith

/-- A `β_j` at the boundary exhausts the normalization: every other parameter vanishes. -/
theorem degenerate_of_beta_eq_one {m k : ℕ} {γ : ℝ} {α : Fin m → ℝ} {β : Fin k → ℝ}
    (hγ : 0 ≤ γ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsum : γ + (∑ i, α i) + ∑ j, β j = 1) {j₀ : Fin k} (hj₀ : β j₀ = 1) :
    γ = 0 ∧ (∀ i, α i = 0) ∧ ∀ j, j ≠ j₀ → β j = 0 := by
  have hα0 : (0 : ℝ) ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => hα i
  have hsplit : β j₀ + ∑ j ∈ Finset.univ.erase j₀, β j = ∑ j, β j :=
    Finset.add_sum_erase _ _ (Finset.mem_univ j₀)
  have herase : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.erase j₀, β j :=
    Finset.sum_nonneg fun j _ => hβ j
  have hγ0 : γ = 0 := by rw [hj₀] at hsplit; linarith
  have hαz : ∑ i, α i = 0 := by rw [hj₀] at hsplit; linarith
  refine ⟨hγ0, ?_, ?_⟩
  · exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hα i).1 hαz i (Finset.mem_univ i)
  · have hez : ∑ j ∈ Finset.univ.erase j₀, β j = 0 := by rw [hj₀] at hsplit; linarith
    intro j hj
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hβ j).1 hez j
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- The degenerate symbol is `1/(1-z)`, whose coefficient sequence is constant. -/
theorem symbolSeries_degenerate {m k : ℕ} {γ : ℝ} {α : Fin m → ℝ} {β : Fin k → ℝ}
    {j₀ : Fin k} (hγ0 : γ = 0) (hα0 : ∀ i, α i = 0) (hj₀ : β j₀ = 1)
    (hβ0 : ∀ j, j ≠ j₀ → β j = 0) :
    symbolSeries γ α β = geomSeries 1 := by
  have hprodα : (∏ i, (1 + C (α i) * X)) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [hα0 i]; simp
  have hprodβ : (∏ j, geomSeries (β j)) = geomSeries 1 := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀), hj₀]
    rw [Finset.prod_eq_one fun j hj => by
      rw [hβ0 j (Finset.mem_erase.1 hj).1, geomSeries_zero], one_mul]
  rw [symbolSeries, hγ0, hprodα, hprodβ, rescale_zero_apply, constantCoeff_exp]
  simp

/-- Every `β_j` is strictly below one once the symbol `1/(1-z)` — the one whose limiting
zero measure is `δ_1` — is excluded. -/
theorem beta_lt_one {m k : ℕ} {γ : ℝ} {α : Fin m → ℝ} {β : Fin k → ℝ}
    (hγ : 0 ≤ γ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hsum : γ + (∑ i, α i) + ∑ j, β j = 1)
    (hne : symbolSeries γ α β ≠ geomSeries 1) (j : Fin k) : β j < 1 := by
  rcases lt_or_eq_of_le (beta_le_one hγ hα hβ hsum j) with h | h
  · exact h
  · obtain ⟨hγ0, hα0, hβ0⟩ := degenerate_of_beta_eq_one hγ hα hβ hsum h
    exact absurd (symbolSeries_degenerate hγ0 hα0 h hβ0) hne

/-- `D(1) = e^{γ} ∏ (1+α_i) / ∏ (1-β_j)` is positive, hence finite and invertible, once
every `β_j < 1`. -/
theorem symbolAtOne_pos {m k : ℕ} {γ : ℝ} {α : Fin m → ℝ} {β : Fin k → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, β j < 1) : 0 < symbolAtOne γ α β := by
  rw [symbolAtOne]
  refine div_pos (mul_pos (Real.exp_pos γ) (Finset.prod_pos fun i _ => by linarith [hα i]))
    (Finset.prod_pos fun j _ => by linarith [hβ j])

/-- The countable form of the bound: a summable sequence of parameters each below one is
bounded by a single constant below one.  This is `sup_j β_j < 1`, in the form that makes
the radius of convergence of `∏_j 1/(1-β_j z)` exceed one. -/
theorem exists_bound_lt_one {β : ℕ → ℝ} (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j < 1)
    (hs : Summable β) : ∃ c : ℝ, c < 1 ∧ ∀ j, β j ≤ c := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs.tendsto_atTop_zero (1 / 2) (by norm_num)
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  refine ⟨max (1 / 2) ((Finset.range (N + 1)).sup' hne β), ?_, ?_⟩
  · refine max_lt (by norm_num) ((Finset.sup'_lt_iff hne).2 fun j _ => hβ1 j)
  · intro j
    by_cases h : j ≤ N
    · exact le_max_of_le_right (Finset.le_sup' β (Finset.mem_range.2 (by omega)))
    · have := hN j (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ0 j)] at this
      exact le_max_of_le_left this.le

/-! ## Projective rigidity

The Schoenberg--Edrei factorization is unique in the finite (rational) case: the exponential
parameter and the two parameter multisets are determined by the series.  The load-bearing
step is that a formal exponential `e^{γX}` is a rational power series only when `γ = 0`;
the recovery of the multisets is then the fact that the numerator contributes only negative
roots and the denominator only positive ones, so no cancellation between them is possible. -/

private theorem rescale_exp_ne_zero (γ : ℝ) : rescale γ (exp ℝ) ≠ 0 := by
  intro hz
  have hc : constantCoeff (rescale γ (exp ℝ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]; simp
  rw [hz] at hc; simp at hc

private theorem derivative_rescale_exp (γ : ℝ) :
    d⁄dX (rescale γ (exp ℝ)) = C γ * rescale γ (exp ℝ) := by
  ext n
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hcast : ∀ p : ℕ, (algebraMap ℚ ℝ) (1 / (p ! : ℚ)) = 1 / (p ! : ℝ) := fun p => by
    rw [map_div₀, map_one, map_natCast]
  simp only [coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, hcast]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- A formal exponential is a rational power series only when its parameter vanishes:
if `e^{γX} · P = Q` with `P`, `Q` polynomials and `P ≠ 0`, then `γ = 0`. -/
theorem eq_zero_of_rescale_exp_mul_poly {γ : ℝ} {P Q : Polynomial ℝ} (hP : P ≠ 0)
    (h : rescale γ (exp ℝ) * (P : ℝ⟦X⟧) = (Q : ℝ⟦X⟧)) : γ = 0 := by
  by_contra hγ
  have hQne : Q ≠ 0 := by
    intro hz
    apply hP
    have h0 : rescale γ (exp ℝ) * (P : ℝ⟦X⟧) = 0 := by rw [h, hz]; simp
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (rescale_exp_ne_zero γ)
    · exact Polynomial.coe_eq_zero_iff.1 h1
  have hd := congrArg (d⁄dX) h
  rw [Derivation.leibniz, derivative_rescale_exp, derivative_coe, derivative_coe] at hd
  simp only [smul_eq_mul] at hd
  have keyP : Polynomial.derivative Q * P - Q * Polynomial.derivative P
      = Polynomial.C γ * (P * Q) := by
    refine Polynomial.coe_inj.1 ?_
    push_cast [Polynomial.coe_C]
    linear_combination ((Polynomial.derivative P : ℝ⟦X⟧) + C γ * (P : ℝ⟦X⟧)) * h
      - (P : ℝ⟦X⟧) * hd
  have hPb : P.degree ≠ ⊥ := fun hb => hP (Polynomial.degree_eq_bot.1 hb)
  have hQb : Q.degree ≠ ⊥ := fun hb => hQne (Polynomial.degree_eq_bot.1 hb)
  have h1 : (Polynomial.derivative Q * P).degree < P.degree + Q.degree := by
    rw [Polynomial.degree_mul, add_comm P.degree Q.degree]
    exact WithBot.add_lt_add_right hPb (Polynomial.degree_derivative_lt hQne)
  have h2 : (Q * Polynomial.derivative P).degree < P.degree + Q.degree := by
    rw [Polynomial.degree_mul, add_comm Q.degree]
    exact WithBot.add_lt_add_right hQb (Polynomial.degree_derivative_lt hP)
  have hlt := (Polynomial.degree_sub_le _ _).trans_lt (max_lt h1 h2)
  rw [keyP, Polynomial.degree_C_mul hγ, Polynomial.degree_mul] at hlt
  exact lt_irrefl _ hlt

/-- Two formal exponentials differing by a rational factor have the same parameter. -/
theorem gamma_eq_of_rescale_exp_mul_poly {γ γ' : ℝ} {P Q : Polynomial ℝ} (hP : P ≠ 0)
    (h : rescale γ (exp ℝ) * (P : ℝ⟦X⟧) = rescale γ' (exp ℝ) * (Q : ℝ⟦X⟧)) : γ = γ' := by
  have hmul : rescale (-γ' + γ) (exp ℝ) * (P : ℝ⟦X⟧) = (Q : ℝ⟦X⟧) := by
    have : rescale (-γ') (exp ℝ) * (rescale γ (exp ℝ) * (P : ℝ⟦X⟧))
        = rescale (-γ') (exp ℝ) * (rescale γ' (exp ℝ) * (Q : ℝ⟦X⟧)) := by rw [h]
    rw [← mul_assoc, ← mul_assoc, exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add,
      neg_add_cancel, rescale_zero_apply, constantCoeff_exp, map_one, one_mul] at this
    exact this
  have := eq_zero_of_rescale_exp_mul_poly hP hmul
  linarith

/-- The numerator `∏_i (1 + α_i z)` as a polynomial. -/
noncomputable def alphaPoly {m : ℕ} (α : Fin m → ℝ) : Polynomial ℝ :=
  ∏ i, (Polynomial.C (α i) * Polynomial.X + 1)

/-- The denominator `∏_j (1 - β_j z)` as a polynomial. -/
noncomputable def betaPoly {k : ℕ} (β : Fin k → ℝ) : Polynomial ℝ :=
  ∏ j, (Polynomial.C (-β j) * Polynomial.X + 1)

theorem alphaPoly_ne_zero {m : ℕ} (α : Fin m → ℝ) : alphaPoly α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ h => by
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this

theorem betaPoly_ne_zero {k : ℕ} (β : Fin k → ℝ) : betaPoly β ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ h => by
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this

theorem coe_alphaPoly {m : ℕ} (α : Fin m → ℝ) :
    ((alphaPoly α : Polynomial ℝ) : ℝ⟦X⟧) = ∏ i, (1 + C (α i) * X) := by
  rw [alphaPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
  ring

theorem coe_betaPoly {k : ℕ} (β : Fin k → ℝ) :
    ((betaPoly β : Polynomial ℝ) : ℝ⟦X⟧) = ∏ j, (1 - C (β j) * X) := by
  rw [betaPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_mul,
    Polynomial.coe_neg, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, map_neg]
  ring

theorem geomSeries_prod_mul_betaPoly {k : ℕ} (β : Fin k → ℝ) :
    (∏ j, geomSeries (β j)) * ∏ j, (1 - C (β j) * X) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => geomSeries_mul_one_sub (β j)

private theorem mul_cancel_geom {E E' A A' Gb Gb' Bb Bb' : ℝ⟦X⟧}
    (hb : Gb * Bb = 1) (hb' : Gb' * Bb' = 1) (h : E * A * Gb = E' * A' * Gb') :
    E * (A * Bb') = E' * (A' * Bb) := by
  linear_combination (Bb * Bb') * h - (E * A * Bb') * hb + (E' * A' * Bb) * hb'

theorem roots_alphaPoly {m : ℕ} {α : Fin m → ℝ} (hα : ∀ i, 0 < α i) :
    (alphaPoly α).roots = (Multiset.map α Finset.univ.val).map fun a => -a⁻¹ := by
  have hfac : ∀ i : Fin m, (Polynomial.C (α i) * Polynomial.X + 1 : Polynomial ℝ).roots
      = {-(α i)⁻¹} := by
    intro i
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from (map_one _).symm,
      Polynomial.roots_C_mul_X_add_C _ (hα i).ne', mul_one]
  rw [alphaPoly, Polynomial.roots_prod _ _ (alphaPoly_ne_zero α)]
  simp only [hfac, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]

theorem roots_betaPoly {k : ℕ} {β : Fin k → ℝ} (hβ : ∀ j, 0 < β j) :
    (betaPoly β).roots = (Multiset.map β Finset.univ.val).map fun b => b⁻¹ := by
  have hfac : ∀ j : Fin k, (Polynomial.C (-β j) * Polynomial.X + 1 : Polynomial ℝ).roots
      = {(β j)⁻¹} := by
    intro j
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from (map_one _).symm,
      Polynomial.roots_C_mul_X_add_C _ (neg_ne_zero.2 (hβ j).ne'), mul_one, inv_neg, neg_neg]
  rw [betaPoly, Polynomial.roots_prod _ _ (betaPoly_ne_zero β)]
  simp only [hfac, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]

private theorem multiset_split {S₁ T₁ S₂ T₂ : Multiset ℝ}
    (hS₁ : ∀ x ∈ S₁, x < 0) (hT₁ : ∀ x ∈ T₁, 0 < x)
    (hS₂ : ∀ x ∈ S₂, x < 0) (hT₂ : ∀ x ∈ T₂, 0 < x)
    (h : S₁ + T₁ = S₂ + T₂) : S₁ = S₂ ∧ T₁ = T₂ := by
  constructor
  · have hf := congrArg (Multiset.filter fun x : ℝ => x < 0) h
    rwa [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hS₁,
      Multiset.filter_eq_self.2 hS₂,
      Multiset.filter_eq_nil.2 (fun x hx => not_lt.2 (hT₁ x hx).le),
      Multiset.filter_eq_nil.2 (fun x hx => not_lt.2 (hT₂ x hx).le), add_zero, add_zero] at hf
  · have hf := congrArg (Multiset.filter fun x : ℝ => 0 < x) h
    rwa [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hT₁,
      Multiset.filter_eq_self.2 hT₂,
      Multiset.filter_eq_nil.2 (fun x hx => not_lt.2 (hS₁ x hx).le),
      Multiset.filter_eq_nil.2 (fun x hx => not_lt.2 (hS₂ x hx).le), zero_add, zero_add] at hf

/-- Projective rigidity in the finite case: the exponential parameter and both parameter
multisets of a Schoenberg--Edrei symbol are determined by the formal power series. -/
theorem symbolSeries_rigid {m k m' k' : ℕ} {γ γ' : ℝ}
    {α : Fin m → ℝ} {β : Fin k → ℝ} {α' : Fin m' → ℝ} {β' : Fin k' → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hα' : ∀ i, 0 < α' i) (hβ' : ∀ j, 0 < β' j)
    (h : symbolSeries γ α β = symbolSeries γ' α' β') :
    γ = γ' ∧ Multiset.map α Finset.univ.val = Multiset.map α' Finset.univ.val
      ∧ Multiset.map β Finset.univ.val = Multiset.map β' Finset.univ.val := by
  rw [symbolSeries, symbolSeries] at h
  have hkey : rescale γ (exp ℝ) * ((alphaPoly α * betaPoly β' : Polynomial ℝ) : ℝ⟦X⟧)
      = rescale γ' (exp ℝ) * ((alphaPoly α' * betaPoly β : Polynomial ℝ) : ℝ⟦X⟧) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, coe_alphaPoly, coe_alphaPoly,
      coe_betaPoly, coe_betaPoly]
    exact mul_cancel_geom (geomSeries_prod_mul_betaPoly β) (geomSeries_prod_mul_betaPoly β') h
  have hPne : alphaPoly α * betaPoly β' ≠ 0 :=
    mul_ne_zero (alphaPoly_ne_zero α) (betaPoly_ne_zero β')
  have hQne : alphaPoly α' * betaPoly β ≠ 0 :=
    mul_ne_zero (alphaPoly_ne_zero α') (betaPoly_ne_zero β)
  have hγγ : γ = γ' := gamma_eq_of_rescale_exp_mul_poly hPne hkey
  rw [hγγ] at hkey
  have hPQ : alphaPoly α * betaPoly β' = alphaPoly α' * betaPoly β :=
    Polynomial.coe_inj.1 (mul_left_cancel₀ (rescale_exp_ne_zero γ') hkey)
  have hroots := congrArg Polynomial.roots hPQ
  rw [Polynomial.roots_mul hPne, Polynomial.roots_mul hQne, roots_alphaPoly hα,
    roots_alphaPoly hα', roots_betaPoly hβ, roots_betaPoly hβ'] at hroots
  have hneg : ∀ {n : ℕ} {a : Fin n → ℝ}, (∀ i, 0 < a i) →
      ∀ x ∈ (Multiset.map a Finset.univ.val).map fun c : ℝ => -c⁻¹, x < 0 := by
    intro n a ha x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hc
    exact neg_lt_zero.2 (inv_pos.2 (ha i))
  have hpos : ∀ {n : ℕ} {a : Fin n → ℝ}, (∀ i, 0 < a i) →
      ∀ x ∈ (Multiset.map a Finset.univ.val).map fun c : ℝ => c⁻¹, 0 < x := by
    intro n a ha x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hc
    exact inv_pos.2 (ha i)
  obtain ⟨hA, hB⟩ := multiset_split (hneg hα) (hpos hβ') (hneg hα') (hpos hβ) hroots
  have hinjA : Function.Injective fun a : ℝ => -a⁻¹ := fun a b hab =>
    inv_injective (neg_injective hab)
  exact ⟨hγγ, Multiset.map_injective hinjA hA, (Multiset.map_injective inv_injective hB).symm⟩

/-! ## The dilation

Rigidity is projective: the dilation `z ↦ cz` rescales all three parameter families
together and leaves the limiting measure fixed, so only the normalized parameters are
determined.  On the determinant side it multiplies the `n × n` Toeplitz minor at shift `k`
by `c^{kn}`; on the probabilistic side it destroys the count law as soon as one
denominator parameter is present. -/

private theorem prod_zpow_sum {c : ℝ} (hc : c ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, c ^ (f i) = c ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

/-- The dilation `d_m ↦ c^m d_m` multiplies the `n × n` Toeplitz minor at shift `k` by
`c^{kn}`: each permutation term collects the exponent `∑_i (k + σ(i) - i) = kn`, since
`σ` permutes the row indices. -/
theorem det_dilate_toeplitz {n : ℕ} (k : ℤ) {c : ℝ} (hc : c ≠ 0) (d : ℤ → ℝ) :
    (Matrix.of fun i j : Fin n =>
        c ^ (k + (j : ℕ) - (i : ℕ)) * d (k + (j : ℕ) - (i : ℕ))).det
      = c ^ (k * n) * (Matrix.of fun i j : Fin n => d (k + (j : ℕ) - (i : ℕ))).det := by
  have h2 : (Matrix.of fun i j : Fin n => (fun j' : Fin n => c ^ (k + (j' : ℕ))) j *
      (Matrix.of fun i j : Fin n => d (k + (j : ℕ) - (i : ℕ))) i j).det
      = (∏ j : Fin n, c ^ (k + (j : ℕ)))
        * (Matrix.of fun i j : Fin n => d (k + (j : ℕ) - (i : ℕ))).det :=
    Matrix.det_mul_row _ _
  have h1 : (Matrix.of fun i j : Fin n => (fun i' : Fin n => c ^ (-(i' : ℕ) : ℤ)) i *
      (Matrix.of fun i j : Fin n => (fun j' : Fin n => c ^ (k + (j' : ℕ))) j *
        (Matrix.of fun i j : Fin n => d (k + (j : ℕ) - (i : ℕ))) i j) i j).det
      = (∏ i : Fin n, c ^ (-(i : ℕ) : ℤ))
        * (Matrix.of fun i j : Fin n => (fun j' : Fin n => c ^ (k + (j' : ℕ))) j *
            (Matrix.of fun i j : Fin n => d (k + (j : ℕ) - (i : ℕ))) i j).det :=
    Matrix.det_mul_column _ _
  have hEq : (Matrix.of fun i j : Fin n =>
      c ^ (k + (j : ℕ) - (i : ℕ)) * d (k + (j : ℕ) - (i : ℕ)))
      = Matrix.of fun i j : Fin n => (fun i' : Fin n => c ^ (-(i' : ℕ) : ℤ)) i *
        (Matrix.of fun i j : Fin n => (fun j' : Fin n => c ^ (k + (j' : ℕ))) j *
          (Matrix.of fun i j : Fin n => d (k + (j : ℕ) - (i : ℕ))) i j) i j := by
    ext i j
    simp only [Matrix.of_apply]
    rw [← mul_assoc, ← zpow_add₀ hc]
    congr 2
    ring
  have hsum : (∑ i : Fin n, (-(i : ℕ) : ℤ)) + ∑ j : Fin n, (k + (j : ℕ)) = k * n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_neg_distrib]
    ring
  rw [hEq, h1, h2, ← mul_assoc, prod_zpow_sum hc, prod_zpow_sum hc, ← zpow_add₀ hc, hsum]

/-- The dilation law on the paper's rectangle test `R_{n,k}`: dilating a coefficient
sequence by `c` multiplies `𝒟_{n,k}` by `c^{kn}`, so the rigidity equivalence is
projective — the tests see the parameters only up to a common scaling. -/
theorem toeplitzMinor_dilate {n : ℕ} (k : ℤ) {c : ℝ} (hc : c ≠ 0) (d : ℤ → ℝ) :
    toeplitzMinor (fun m => c ^ m * d m) n k = c ^ (k * n) * toeplitzMinor d n k :=
  det_dilate_toeplitz k hc d

/-- A geometric factor at or outside the unit circle has a non-summable coefficient
sequence, so the dilated symbol has no value at `z = 1`. -/
theorem not_summable_geomSeries {b : ℝ} (hb : 1 ≤ b) :
    ¬ Summable fun n => coeff n (geomSeries b) := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs.tendsto_atTop_zero (1 / 2) (by norm_num)
  have hd := hN N le_rfl
  have hpow : (1 : ℝ) ≤ coeff N (geomSeries b) := by
    rw [coeff_geomSeries]; exact one_le_pow₀ hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hd
  linarith

/-- The dilation caveat of `subsec:scalar-rigidity`: a positive denominator parameter is
carried to the closed unit disk by every dilation `c ≥ β⁻¹`, and the dilated geometric
factor is then not summable — there is no `D(1)` to normalize by, hence no count law. -/
theorem dilation_not_summable {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : b⁻¹ ≤ c) :
    ¬ Summable fun n => coeff n (geomSeries (c * b)) := by
  refine not_summable_geomSeries ?_
  calc (1 : ℝ) = b⁻¹ * b := (inv_mul_cancel₀ hb.ne').symm
    _ ≤ c * b := mul_le_mul_of_nonneg_right hc hb.le

/-- The same caveat against `symbolAtOne_pos`: no dilation `c ≥ (β j₀)⁻¹` satisfies the
hypothesis under which `D(1)` is positive. -/
theorem not_forall_dilate_lt_one {k : ℕ} {β : Fin k → ℝ} {j₀ : Fin k} (hb : 0 < β j₀)
    {c : ℝ} (hc : (β j₀)⁻¹ ≤ c) : ¬ ∀ j, c * β j < 1 := fun h =>
  absurd (h j₀) (not_lt.2 (by
    calc (1 : ℝ) = (β j₀)⁻¹ * β j₀ := (inv_mul_cancel₀ hb.ne').symm
      _ ≤ c * β j₀ := mul_le_mul_of_nonneg_right hc hb.le))

end EdreiRecon
