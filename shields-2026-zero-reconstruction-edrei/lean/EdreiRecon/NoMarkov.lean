import EdreiRecon.Core
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# No universal pushforward and no fixed Markov kernel

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5.7 «Duality and intrinsic
nonlinearity» (`subsec:riesz-nonlinear`, `prop:no-Markov`).

The proposition says that for odd `k ≥ 3` no affine map on the Borel probability measures of
`[0,1]` agrees with the exterior transform `𝒯_k`, so `𝒯_k` is in particular neither a
universal pushforward `φ_{k#}` nor integration against a fixed Markov kernel `K_k(p,dq)`,
because the balanced terminal rational stratum carries two overlapping scalar measures
whose images are distinct point masses.  The **affine** clause is `AffineTransport`; this
module proves the two special cases directly, and from a weaker overlap hypothesis.

Four things are proved here.

*The Dirac identification.*  `ae_kernel_eq_dirac_of_bind_eq_dirac`: if `μ.bind κ = δ q`
for a Markov kernel `κ`, then `κ p = δ q` for `μ`-a.e. `p`.  The paper reaches this
through the extremality of a point mass in the convex set of Borel probability measures;
the proof here uses no extreme-point theory.  A point mass gives the complement of its
atom measure zero, so `∫ κ p {q}ᶜ dμ = 0`, and a nonnegative integrand with vanishing
integral vanishes a.e.  `ae_eq_of_map_eq_dirac` is the pushforward case.

*The contradiction.*  `no_common_kernel` and `no_common_pushforward`.  The overlap
hypothesis is `¬ μ₁ ⟂ₘ μ₂`, strictly weaker than the paper's `μ₂ ≪ μ₁`:
`not_mutuallySingular_of_overlap` derives it from absolute continuity in one direction on a
single set of positive `μ₂`-measure, so neither global absolute continuity nor mutual
absolute continuity is consumed.  Neither `μ₁` nor `μ₂` is assumed to be a probability
measure.  The affine clause is not reachable from non-singularity and does consume
`μ₂ ≪ μ₁`; it is `AffineTransport.not_exists_affine_of_absolutelyContinuous`.

*The terminal points.*  `TerminalData` records the Edrei parameter multisets of a
balanced terminal rational symbol; `TerminalData.cayley k` and
`TerminalData.shiftedPole k` are the two witnesses `D₁(z) = ((1+z)/(1-z))^k` and
`D₂(z) = (1+z)^k/((1-2z)(1-z)^{k-1})` the paper names, and their terminal points
`p_* = B_*/(A_* + B_*)` are computed to be `1/2` and `2/3`.

*The balanced collapse.*  `eq:balanced-collapse` is quoted in the paper from the companion
classification.  At `k = R = 3` it is proved here instead, for `n = 4, 5, 6` and both
witnesses, by expanding the staircase determinant `𝒟_{n,3}` of `eq:candD` over `ℚ`:
`cayley_balanced_collapse_four` through `shiftedPole_balanced_collapse_six`.  Each is
stated in the shape of `eq:balanced-collapse`, `𝒟_{n,R}(p) = K_{A,C}(A_*+B_*)^{n-R} p^R
(p - p_*)^{n-R}`, with `K_{A,C} = 512`, `A_* + B_* = 2`, `p_* = 1/2` for `D₁` and
`K_{A,C} = 1728`, `A_* + B_* = 3`, `p_* = 2/3` for `D₂`.  `candD_eq_zero_iff` reads off
that the only zeros are `p = 0` and `p = p_*`.  `TerminalAnchor.cayley_three_collapse_of_spec`
and `shiftedPole_three_collapse_of_spec` then give the same collapse at **every** `n`, and
`balanced_collapse_candCoeffZ_of_spec` at every odd rank, with nothing assumed about the
initial value; the three degrees below are the exact-arithmetic instances of it.  That shape
needs `R` odd, which holds here
and throughout `prop:no-Markov`: the general balanced identity has affine factor
`p A_* + (-1)^R (1-p) B_*`, and for even `R` its zero `B_*/(B_* - A_*)` lies outside
`[0,1]`, or is absent when `A_* = B_*`.

The Taylor coefficients `d_1, …, d_8` of the two symbols enter as explicit numeric
hypotheses rather than being derived from `eq:SE-symbol`; that identification is checked
in exact rational arithmetic by `scripts/verify_no_markov_terminal_determinant.py`, which
also confirms the collapse at `n = 3, 4, 5, 6`, and is not formalized.

`no_universal_kernel_or_pushforward` assembles the two special cases.  Two inputs the paper
quotes rather than proves are hypotheses of its statement, visible in its type:
`T μ₁ = δ q₁` and `T μ₂ = δ q₂`, which on the two witnesses is the balanced collapse
`eq:balanced-collapse` together with the identification of `𝒯_k` as the limiting zero
measure of `P_{n,k}`, and `¬ μ₁ ⟂ₘ μ₂`, which is the mutual absolute continuity of the two
rank-one measures supplied by the fractional Cayley density `eq:app-fractional-density`.
Nothing else is assumed.  `no_markov_at_balanced_terminal` is the same statement with the
two terminal points supplied by the witnesses.

Sorry-free.
-/

namespace EdreiRecon

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Dirac

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A probability measure that gives a point full mass is the point mass there. -/
theorem eq_dirac_of_measure_singleton_eq_one [MeasurableSingletonClass β] {ν : Measure β}
    [IsProbabilityMeasure ν] {q : β} (h : ν {q} = 1) : ν = Measure.dirac q := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hq : q ∈ s
  · have h1 : ν s = 1 :=
      le_antisymm prob_le_one (h ▸ measure_mono (Set.singleton_subset_iff.mpr hq))
    simp [h1, hq]
  · have hsub : s ⊆ ({q} : Set β)ᶜ :=
      fun x hx hxq => hq (by rwa [Set.mem_singleton_iff.mp hxq] at hx)
    have h0 : ν s = 0 :=
      measure_mono_null hsub ((prob_compl_eq_zero_iff (measurableSet_singleton q)).mpr h)
    simp [h0, hq]

/-- If the `μ`-average of a kernel is the point mass at `q`, then `μ`-almost every fiber
gives no mass to the complement of `q`. -/
theorem ae_measure_compl_singleton_eq_zero [MeasurableSingletonClass β] (κ : Kernel α β)
    (μ : Measure α) {q : β} (h : μ.bind κ = Measure.dirac q) :
    ∀ᵐ p ∂μ, κ p ({q} : Set β)ᶜ = 0 := by
  have hs : MeasurableSet ({q} : Set β)ᶜ := (measurableSet_singleton q).compl
  have hint : ∫⁻ p, κ p ({q} : Set β)ᶜ ∂μ = 0 := by
    rw [← Measure.bind_apply hs κ.aemeasurable, h, Measure.dirac_apply]
    simp
  filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hs)).mp hint] with p hp using hp

/-- If the `μ`-average of a kernel is the point mass at `q`, then `μ`-almost every fiber
gives no mass to any other point. -/
theorem ae_measure_singleton_eq_zero [MeasurableSingletonClass β] (κ : Kernel α β)
    (μ : Measure α) {q r : β} (hr : r ≠ q) (h : μ.bind κ = Measure.dirac q) :
    ∀ᵐ p ∂μ, κ p ({r} : Set β) = 0 := by
  have hs : MeasurableSet ({r} : Set β) := measurableSet_singleton r
  have hint : ∫⁻ p, κ p ({r} : Set β) ∂μ = 0 := by
    rw [← Measure.bind_apply hs κ.aemeasurable, h, Measure.dirac_apply]
    simp [hr.symm]
  filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hs)).mp hint] with p hp using hp

/-- The Dirac identification of `prop:no-Markov`, with no extreme-point theory: a Markov
kernel whose `μ`-average is a point mass equals that point mass `μ`-almost everywhere. -/
theorem ae_kernel_eq_dirac_of_bind_eq_dirac [MeasurableSingletonClass β] (κ : Kernel α β)
    [IsMarkovKernel κ] (μ : Measure α) {q : β} (h : μ.bind κ = Measure.dirac q) :
    ∀ᵐ p ∂μ, κ p = Measure.dirac q := by
  filter_upwards [ae_measure_compl_singleton_eq_zero κ μ h] with p hp
  exact eq_dirac_of_measure_singleton_eq_one
    ((prob_compl_eq_zero_iff (measurableSet_singleton q)).mp hp)

/-- The deterministic case: a measurable map whose pushforward is a point mass is
constant almost everywhere. -/
theorem ae_eq_of_map_eq_dirac [MeasurableSingletonClass β] {φ : α → β} (hφ : Measurable φ)
    (μ : Measure α) {q : β} (h : μ.map φ = Measure.dirac q) : ∀ᵐ p ∂μ, φ p = q := by
  have hs : MeasurableSet ({q} : Set β)ᶜ := (measurableSet_singleton q).compl
  have h0 : μ (φ ⁻¹' ({q} : Set β)ᶜ) = 0 := by
    rw [← Measure.map_apply hφ hs, h, Measure.dirac_apply]
    simp
  rw [ae_iff]
  exact h0

end Dirac

section Contradiction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Absolute continuity on a set of positive `μ₂`-measure implies mutual non-singularity,
which is what the two special cases consume.  The paper's hypothesis is the global
`μ₂ ≪ μ₁`, which gives this at `E = univ`; neither `μ₁ E ≠ 0` nor absolute continuity in
the other direction is used. -/
theorem not_mutuallySingular_of_overlap {μ₁ μ₂ : Measure α} {E : Set α} (h₂ : μ₂ E ≠ 0)
    (hac : μ₂.restrict E ≪ μ₁.restrict E) : ¬ μ₁ ⟂ₘ μ₂ := by
  rintro ⟨s, hs, hs₁, hs₂⟩
  have h1 : μ₁.restrict E s = 0 := by
    rw [Measure.restrict_apply hs]
    exact measure_mono_null Set.inter_subset_left hs₁
  have h2 : μ₂ (s ∩ E) = 0 := by
    have := hac h1
    rwa [Measure.restrict_apply hs] at this
  refine h₂ (measure_mono_null (?_ : E ⊆ s ∩ E ∪ sᶜ ∩ E) ?_)
  · intro x hx
    by_cases hxs : x ∈ s <;> simp [hxs, hx]
  · exact measure_union_null h2 (measure_mono_null Set.inter_subset_left hs₂)

/-- No fixed Markov kernel sends two measures that are not mutually singular to two
distinct point masses.  Neither `μ₁` nor `μ₂` is assumed to be a probability measure. -/
theorem no_common_kernel [MeasurableSingletonClass β] (κ : Kernel α β) [IsMarkovKernel κ]
    (μ₁ μ₂ : Measure α) {q₁ q₂ : β} (hq : q₁ ≠ q₂) (h₁ : μ₁.bind κ = Measure.dirac q₁)
    (h₂ : μ₂.bind κ = Measure.dirac q₂) (hov : ¬ μ₁ ⟂ₘ μ₂) : False := by
  refine hov ⟨{p | κ p ({q₁} : Set β) ≠ 1}, ?_, ?_, ?_⟩
  · exact κ.measurable_coe (measurableSet_singleton q₁)
      (measurableSet_singleton (1 : ℝ≥0∞)).compl
  · rw [← ae_iff]
    filter_upwards [ae_kernel_eq_dirac_of_bind_eq_dirac κ μ₁ h₁] with p hp
    rw [hp]
    exact Measure.dirac_apply_of_mem (Set.mem_singleton q₁)
  · refine measure_mono_null (?_ : _ ⊆ {p | ¬ κ p ({q₁} : Set β) = 0}) ?_
    · intro p hp
      change ¬ κ p ({q₁} : Set β) = 0
      rw [not_not.mp hp]
      exact one_ne_zero
    · rw [← ae_iff]
      exact ae_measure_singleton_eq_zero κ μ₂ hq h₂

/-- No universal measurable map sends two measures that are not mutually singular to two
distinct point masses. -/
theorem no_common_pushforward [MeasurableSingletonClass β] {φ : α → β} (hφ : Measurable φ)
    (μ₁ μ₂ : Measure α) {q₁ q₂ : β} (hq : q₁ ≠ q₂) (h₁ : μ₁.map φ = Measure.dirac q₁)
    (h₂ : μ₂.map φ = Measure.dirac q₂) (hov : ¬ μ₁ ⟂ₘ μ₂) : False := by
  refine hov ⟨φ ⁻¹' ({q₁} : Set β)ᶜ, hφ (measurableSet_singleton q₁).compl, ?_, ?_⟩
  · rw [← Measure.map_apply hφ (measurableSet_singleton q₁).compl, h₁, Measure.dirac_apply]
    simp
  · rw [← Set.preimage_compl, compl_compl,
      ← Measure.map_apply hφ (measurableSet_singleton q₁), h₂, Measure.dirac_apply]
    simpa using hq.symm

/-- The overlap hypothesis of `no_common_kernel` is load-bearing rather than decorative:
without it the remaining hypotheses are satisfiable.  The identity kernel carries the
mutually singular pair `δ₀`, `δ₁` to the distinct point masses `δ₀`, `δ₁`. -/
theorem exists_common_kernel_of_mutuallySingular :
    ∃ (κ : Kernel ℝ ℝ) (_ : IsMarkovKernel κ) (μ₁ μ₂ : Measure ℝ) (q₁ q₂ : ℝ),
      q₁ ≠ q₂ ∧ μ₁ ⟂ₘ μ₂ ∧ μ₁.bind κ = Measure.dirac q₁ ∧ μ₂.bind κ = Measure.dirac q₂ := by
  refine ⟨Kernel.id, inferInstance, Measure.dirac 0, Measure.dirac 1, 0, 1, by norm_num,
    ⟨({0} : Set ℝ)ᶜ, (measurableSet_singleton (0 : ℝ)).compl, ?_, ?_⟩, ?_, ?_⟩
  · rw [Measure.dirac_apply]; simp
  · rw [compl_compl, Measure.dirac_apply]; norm_num
  · rw [Measure.dirac_bind Kernel.id.measurable, Kernel.id_apply]
  · rw [Measure.dirac_bind Kernel.id.measurable, Kernel.id_apply]

end Contradiction

section TerminalPoints

/-- The Edrei parameter data of a symbol on the balanced terminal rational stratum: two
positive parameter multisets `{α_i}`, `{β_j}` of equal cardinality, so `a = b = R`. -/
structure TerminalData where
  /-- The zero parameters `α_i` of `eq:SE-symbol`. -/
  alphas : Multiset ℝ
  /-- The pole parameters `β_j` of `eq:SE-symbol`. -/
  betas : Multiset ℝ
  alphas_pos : ∀ x ∈ alphas, 0 < x
  betas_pos : ∀ x ∈ betas, 0 < x
  balanced : Multiset.card alphas = Multiset.card betas

namespace TerminalData

variable (T : TerminalData)

/-- The rational rank `R = max(a, b)`, which on a balanced stratum is `a = b`. -/
def rank : ℕ := Multiset.card T.alphas

/-- `A_* = ∏_i α_i` of `eq:terminal-resultant`. -/
def aStar : ℝ := T.alphas.prod

/-- `B_* = ∏_j β_j` of `eq:terminal-resultant`. -/
def bStar : ℝ := T.betas.prod

/-- The terminal collapse point `p_* = B_*/(A_* + B_*)` of `eq:balanced-collapse`. -/
noncomputable def pStar : ℝ := T.bStar / (T.aStar + T.bStar)

theorem aStar_pos : 0 < T.aStar := Multiset.prod_pos T.alphas_pos

theorem bStar_pos : 0 < T.bStar := Multiset.prod_pos T.betas_pos

theorem pStar_mem_Ioo : T.pStar ∈ Set.Ioo (0 : ℝ) 1 := by
  have ha := T.aStar_pos
  have hb := T.bStar_pos
  have hsum : 0 < T.aStar + T.bStar := by linarith
  rw [Set.mem_Ioo]
  refine ⟨div_pos hb hsum, ?_⟩
  change T.bStar / (T.aStar + T.bStar) < 1
  rw [div_lt_one hsum]
  linarith

/-- `D₁(z) = ((1+z)/(1-z))^k`: `k` zero parameters equal to `1` and `k` pole parameters
equal to `1`. -/
def cayley (k : ℕ) : TerminalData where
  alphas := Multiset.replicate k 1
  betas := Multiset.replicate k 1
  alphas_pos x hx := by simpa using (Multiset.eq_of_mem_replicate hx) ▸ zero_lt_one
  betas_pos x hx := by simpa using (Multiset.eq_of_mem_replicate hx) ▸ zero_lt_one
  balanced := rfl

/-- `D₂(z) = (1+z)^k/((1-2z)(1-z)^{k-1})`: `k` zero parameters equal to `1`, and pole
parameters one `2` together with `k-1` ones. -/
def shiftedPole (k : ℕ) (hk : 1 ≤ k) : TerminalData where
  alphas := Multiset.replicate k 1
  betas := 2 ::ₘ Multiset.replicate (k - 1) 1
  alphas_pos x hx := by simpa using (Multiset.eq_of_mem_replicate hx) ▸ zero_lt_one
  betas_pos x hx := by
    rcases Multiset.mem_cons.mp hx with h | h
    · simp [h]
    · simpa using (Multiset.eq_of_mem_replicate h) ▸ zero_lt_one
  balanced := by
    simp only [Multiset.card_replicate, Multiset.card_cons]
    omega

@[simp] theorem cayley_rank (k : ℕ) : (cayley k).rank = k := Multiset.card_replicate k 1

@[simp] theorem cayley_aStar (k : ℕ) : (cayley k).aStar = 1 := by
  simp [aStar, cayley, Multiset.prod_replicate]

@[simp] theorem cayley_bStar (k : ℕ) : (cayley k).bStar = 1 := by
  simp [bStar, cayley, Multiset.prod_replicate]

/-- The first witness collapses at `p_* = 1/2`. -/
@[simp] theorem cayley_pStar (k : ℕ) : (cayley k).pStar = 1 / 2 := by
  change (cayley k).bStar / ((cayley k).aStar + (cayley k).bStar) = 1 / 2
  rw [cayley_aStar, cayley_bStar]
  norm_num

@[simp] theorem shiftedPole_rank (k : ℕ) (hk : 1 ≤ k) : (shiftedPole k hk).rank = k :=
  Multiset.card_replicate k 1

@[simp] theorem shiftedPole_aStar (k : ℕ) (hk : 1 ≤ k) : (shiftedPole k hk).aStar = 1 := by
  simp [aStar, shiftedPole, Multiset.prod_replicate]

@[simp] theorem shiftedPole_bStar (k : ℕ) (hk : 1 ≤ k) : (shiftedPole k hk).bStar = 2 := by
  simp [bStar, shiftedPole, Multiset.prod_replicate]

/-- The second witness collapses at `p_* = 2/3`. -/
@[simp] theorem shiftedPole_pStar (k : ℕ) (hk : 1 ≤ k) : (shiftedPole k hk).pStar = 2 / 3 := by
  change (shiftedPole k hk).bStar / ((shiftedPole k hk).aStar + (shiftedPole k hk).bStar) = 2 / 3
  rw [shiftedPole_aStar k hk, shiftedPole_bStar k hk]
  norm_num

/-- The two witnesses have the same rank `k`, so both sit on the balanced terminal stratum
`a = b = R = k` at which `eq:balanced-collapse` applies. -/
theorem rank_eq (k : ℕ) (hk : 1 ≤ k) : (cayley k).rank = (shiftedPole k hk).rank := by
  rw [cayley_rank, shiftedPole_rank]

/-- The two terminal points differ, which is what drives the contradiction. -/
theorem pStar_ne (k : ℕ) (hk : 1 ≤ k) : (cayley k).pStar ≠ (shiftedPole k hk).pStar := by
  rw [cayley_pStar, shiftedPole_pStar k hk]
  norm_num

end TerminalData

end TerminalPoints

section BalancedCollapse

/-- The staircase array of `eq:candD` formed from the Taylor coefficients `d` of a
symbol: `c_0(p) = 1`, `c_m(p) = p·d_m` for `m ≥ 1`, and `c_m(p) = 0` for `m < 0`. -/
def staircaseSeq (d : ℤ → ℚ) (p : ℚ) : ℤ → ℚ :=
  fun m => if m < 0 then 0 else if m = 0 then 1 else p * d m

/-- The candidate determinant `𝒟_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}` of
`eq:candD`: the Toeplitz minor of the staircase array. -/
def candD (d : ℤ → ℚ) (p : ℚ) (n : ℕ) (k : ℤ) : ℚ := toeplitzMinor (staircaseSeq d p) n k

/-- `𝒟_{4,3}` written out.  Only `d_1, …, d_6` are consulted; the entries below the
staircase step are the constant `1` of `c_0`. -/
theorem candD_four_three (d : ℤ → ℚ) (p : ℚ) :
    candD d p 4 3 =
      (!![p * d 3, p * d 4, p * d 5, p * d 6;
          p * d 2, p * d 3, p * d 4, p * d 5;
          p * d 1, p * d 2, p * d 3, p * d 4;
          1,       p * d 1, p * d 2, p * d 3] : Matrix (Fin 4) (Fin 4) ℚ).det := by
  unfold candD toeplitzMinor
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [staircaseSeq]

/-- `𝒟_{5,3}` written out. -/
theorem candD_five_three (d : ℤ → ℚ) (p : ℚ) :
    candD d p 5 3 =
      (!![p * d 3, p * d 4, p * d 5, p * d 6, p * d 7;
          p * d 2, p * d 3, p * d 4, p * d 5, p * d 6;
          p * d 1, p * d 2, p * d 3, p * d 4, p * d 5;
          1,       p * d 1, p * d 2, p * d 3, p * d 4;
          0,       1,       p * d 1, p * d 2, p * d 3] : Matrix (Fin 5) (Fin 5) ℚ).det := by
  unfold candD toeplitzMinor
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [staircaseSeq]

/-- `𝒟_{6,3}` written out. -/
theorem candD_six_three (d : ℤ → ℚ) (p : ℚ) :
    candD d p 6 3 =
      (!![p * d 3, p * d 4, p * d 5, p * d 6, p * d 7, p * d 8;
          p * d 2, p * d 3, p * d 4, p * d 5, p * d 6, p * d 7;
          p * d 1, p * d 2, p * d 3, p * d 4, p * d 5, p * d 6;
          1,       p * d 1, p * d 2, p * d 3, p * d 4, p * d 5;
          0,       1,       p * d 1, p * d 2, p * d 3, p * d 4;
          0,       0,       1,       p * d 1, p * d 2, p * d 3] :
        Matrix (Fin 6) (Fin 6) ℚ).det := by
  unfold candD toeplitzMinor
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [staircaseSeq]

section Cayley

/-- `eq:balanced-collapse` for `D₁(z) = ((1+z)/(1-z))^3` at `n = 4`, `R = 3`:
`K_{A,C} = 512`, `A_* + B_* = 2`, `p_* = 1/2`. -/
theorem cayley_balanced_collapse_four (d : ℤ → ℚ) (h1 : d 1 = 6) (h2 : d 2 = 18) (h3 : d 3 = 38)
    (h4 : d 4 = 66) (h5 : d 5 = 102) (h6 : d 6 = 146) (p : ℚ) :
    candD d p 4 3 = 512 * 2 ^ 1 * p ^ 3 * (p - 1 / 2) ^ 1 := by
  rw [candD_four_three]
  simp [Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, h1, h2, h3, h4, h5, h6]
  ring

/-- `eq:balanced-collapse` for `D₁` at `n = 5`. -/
theorem cayley_balanced_collapse_five (d : ℤ → ℚ) (h1 : d 1 = 6) (h2 : d 2 = 18) (h3 : d 3 = 38)
    (h4 : d 4 = 66) (h5 : d 5 = 102) (h6 : d 6 = 146) (h7 : d 7 = 198) (p : ℚ) :
    candD d p 5 3 = 512 * 2 ^ 2 * p ^ 3 * (p - 1 / 2) ^ 2 := by
  rw [candD_five_three]
  simp [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3), Fin.succAbove,
    Matrix.det_fin_three, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ,
    h1, h2, h3, h4, h5, h6, h7]
  ring

/-- `eq:balanced-collapse` for `D₁` at `n = 6`. -/
theorem cayley_balanced_collapse_six (d : ℤ → ℚ) (h1 : d 1 = 6) (h2 : d 2 = 18) (h3 : d 3 = 38)
    (h4 : d 4 = 66) (h5 : d 5 = 102) (h6 : d 6 = 146) (h7 : d 7 = 198) (h8 : d 8 = 258) (p : ℚ) :
    candD d p 6 3 = 512 * 2 ^ 3 * p ^ 3 * (p - 1 / 2) ^ 3 := by
  rw [candD_six_three]
  simp [Matrix.det_succ_row_zero (n := 5), Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

end Cayley

section ShiftedPole

/-- `eq:balanced-collapse` for `D₂(z) = (1+z)^3/((1-2z)(1-z)^2)` at `n = 4`, `R = 3`:
`K_{A,C} = 1728`, `A_* + B_* = 3`, `p_* = 2/3`. -/
theorem shiftedPole_balanced_collapse_four (d : ℤ → ℚ) (h1 : d 1 = 7) (h2 : d 2 = 26)
    (h3 : d 3 = 72) (h4 : d 4 = 172) (h5 : d 5 = 380) (h6 : d 6 = 804) (p : ℚ) :
    candD d p 4 3 = 1728 * 3 ^ 1 * p ^ 3 * (p - 2 / 3) ^ 1 := by
  rw [candD_four_three]
  simp [Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, h1, h2, h3, h4, h5, h6]
  ring

/-- `eq:balanced-collapse` for `D₂` at `n = 5`. -/
theorem shiftedPole_balanced_collapse_five (d : ℤ → ℚ) (h1 : d 1 = 7) (h2 : d 2 = 26)
    (h3 : d 3 = 72) (h4 : d 4 = 172) (h5 : d 5 = 380) (h6 : d 6 = 804) (h7 : d 7 = 1660) (p : ℚ) :
    candD d p 5 3 = 1728 * 3 ^ 2 * p ^ 3 * (p - 2 / 3) ^ 2 := by
  rw [candD_five_three]
  simp [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3), Fin.succAbove,
    Matrix.det_fin_three, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ,
    h1, h2, h3, h4, h5, h6, h7]
  ring

/-- `eq:balanced-collapse` for `D₂` at `n = 6`. -/
theorem shiftedPole_balanced_collapse_six (d : ℤ → ℚ) (h1 : d 1 = 7) (h2 : d 2 = 26)
    (h3 : d 3 = 72) (h4 : d 4 = 172) (h5 : d 5 = 380) (h6 : d 6 = 804) (h7 : d 7 = 1660)
    (h8 : d 8 = 3380) (p : ℚ) :
    candD d p 6 3 = 1728 * 3 ^ 3 * p ^ 3 * (p - 2 / 3) ^ 3 := by
  rw [candD_six_three]
  simp [Matrix.det_succ_row_zero (n := 5), Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

end ShiftedPole

/-- Wherever the collapse holds, `𝒟_{n,3}` vanishes exactly at `p = 0` and at the terminal
point.  Every zero of `P_{n,3} = 𝒟_{n,3}/p^3` is therefore `p_*`, which is what makes the
limiting zero measure a point mass. -/
theorem candD_eq_zero_iff {d : ℤ → ℚ} {p c t : ℚ} {n m : ℕ} (hc : c ≠ 0) (hm : m ≠ 0)
    (h : candD d p n 3 = c * p ^ 3 * (p - t) ^ m) :
    candD d p n 3 = 0 ↔ p = 0 ∨ p = t := by
  rw [h]
  simp [hc, hm, sub_eq_zero, pow_eq_zero_iff]

/-- The rational collapse point of `D₁` is the real terminal point `p_*` of
`TerminalData.cayley`. -/
theorem cayley_pStar_eq_collapse_root (k : ℕ) :
    (TerminalData.cayley k).pStar = ((1 / 2 : ℚ) : ℝ) := by
  rw [TerminalData.cayley_pStar]
  norm_num

/-- The rational collapse point of `D₂` is the real terminal point `p_*` of
`TerminalData.shiftedPole`. -/
theorem shiftedPole_pStar_eq_collapse_root (k : ℕ) (hk : 1 ≤ k) :
    (TerminalData.shiftedPole k hk).pStar = ((2 / 3 : ℚ) : ℝ) := by
  rw [TerminalData.shiftedPole_pStar k hk]
  norm_num

end BalancedCollapse

section Assembly

open TerminalData

/-- The kernel and pushforward clauses of `prop:no-Markov`, from its two quoted inputs.

`T` is the transform `𝒯_k` on its domain `Dom`, and `μ₁`, `μ₂` are the two rank-one
measures of the balanced terminal rational stratum.  `hov` is the overlap of the two
rank-one measures, which on the witnesses comes from the fractional Cayley density
`eq:app-fractional-density`; the implication from the paper's form of the overlap
hypothesis is `not_mutuallySingular_of_overlap`.  No other property of `T` is used.

`hT₁` and `hT₂` each factor into two ingredients.  One of them, the balanced collapse
`eq:balanced-collapse`, is proved: above at `k = R = 3` and `n = 4, 5, 6` in exact rational
arithmetic, and in `TerminalAnchor` at every `n` and every odd rank with no hypothesis on the
initial value.  The other, the identification of `𝒯_k` as the limit of the empirical zero
measure of `P_{n,k}` (`thm:moment-Toeplitz`), is not formalized, so `hT₁` and `hT₂` remain
hypotheses -- that identification, and not the collapse, is what they now carry. -/
theorem no_universal_kernel_or_pushforward (Dom : Set (Measure ℝ)) (T : Measure ℝ → Measure ℝ)
    (μ₁ μ₂ : Measure ℝ) (hμ₁ : μ₁ ∈ Dom) (hμ₂ : μ₂ ∈ Dom) {q₁ q₂ : ℝ} (hq : q₁ ≠ q₂)
    (hT₁ : T μ₁ = Measure.dirac q₁) (hT₂ : T μ₂ = Measure.dirac q₂) (hov : ¬ μ₁ ⟂ₘ μ₂) :
    (¬ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ μ ∈ Dom, T μ = μ.bind κ) ∧
      ¬ ∃ φ : ℝ → ℝ, Measurable φ ∧ ∀ μ ∈ Dom, T μ = μ.map φ := by
  constructor
  · rintro ⟨κ, hκ, hall⟩
    exact no_common_kernel κ μ₁ μ₂ hq ((hall μ₁ hμ₁).symm.trans hT₁)
      ((hall μ₂ hμ₂).symm.trans hT₂) hov
  · rintro ⟨φ, hφ, hall⟩
    exact no_common_pushforward hφ μ₁ μ₂ hq ((hall μ₁ hμ₁).symm.trans hT₁)
      ((hall μ₂ hμ₂).symm.trans hT₂) hov

set_option linter.unusedVariables false in
/-- The same two clauses at the two witnesses the paper names, with the terminal points
`1/2` and `2/3` supplied by `TerminalData.cayley` and `TerminalData.shiftedPole` rather
than assumed to differ.

`hk` and `hk3` are recorded because the paper states the proposition for odd `k ≥ 3`;
they enter through membership of the two symbols in the domain of `𝒯_k`, which here is
the hypothesis `hμ₁`, `hμ₂`, and the argument below uses neither directly. -/
theorem no_markov_at_balanced_terminal (k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k)
    (Dom : Set (Measure ℝ)) (T : Measure ℝ → Measure ℝ) (μ₁ μ₂ : Measure ℝ)
    (hμ₁ : μ₁ ∈ Dom) (hμ₂ : μ₂ ∈ Dom)
    (hT₁ : T μ₁ = Measure.dirac (cayley k).pStar)
    (hT₂ : T μ₂ = Measure.dirac (shiftedPole k (by omega)).pStar) (hov : ¬ μ₁ ⟂ₘ μ₂) :
    (¬ ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ∀ μ ∈ Dom, T μ = μ.bind κ) ∧
      ¬ ∃ φ : ℝ → ℝ, Measurable φ ∧ ∀ μ ∈ Dom, T μ = μ.map φ :=
  no_universal_kernel_or_pushforward Dom T μ₁ μ₂ hμ₁ hμ₂ (pStar_ne k (by omega)) hT₁ hT₂ hov

end Assembly

end EdreiRecon
