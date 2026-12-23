/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.InfiniteParamMeasure
import Shields.MeasureTheory.CompactIntervalMoments

/-!
# Clause (2) of `cor:topological-embedding`, at infinitely many parameters

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.3
(`cor:topological-embedding`), clause (2), on the full Schoenberg--Edrei class.

`ParamWeakLimit` proves the clause on the finite-parameter stratum, where `τ_μ` is a
`ParamMeasure` -- a finitely supported quantized mass function.  The general symbol's parameter
measure is `InfiniteParamMeasure.tauEdrei`, an honest `Measure ℝ` with countably many atoms, and
the corollary's argument does not care which it is.  Both halves of its one-sentence proof
survive verbatim:

* the measures are **supported in the fixed compact `[-1,1]`**, which is
  `tauEdrei_compl_Icc` -- and that in turn rests on `param_le_one`, every individual parameter
  being at most `1` because the whole family sums to `1`;
* so weak convergence and moment convergence are the same thing, by
  `Shields.tendsto_iff_tendsto_integral_pow` on that interval.

The uniformity of the support bound is exactly what makes the moment criterion legitimate, and it
is the same fact the paper cites when it says the measures are "supported in the fixed compact".

Nothing here needs the parameters to be finitely many, and nothing needs quantization.

Sorry-free.
-/

open Filter Topology MeasureTheory Set

namespace EdreiRecon

/-- The parameter measure of a general Schoenberg--Edrei symbol, as a `ProbabilityMeasure`. -/
noncomputable def tauEdreiProb (gam : ℝ) (α β : ℕ → ℝ) (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) : ProbabilityMeasure ℝ :=
  ⟨tauEdrei gam α β, isProbabilityMeasure_tauEdrei hgam hα hβ hsα hsβ hnorm⟩

@[simp] theorem tauEdreiProb_coe {gam : ℝ} {α β : ℕ → ℝ} (hgam : 0 ≤ gam) (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ j, 0 ≤ β j) (hsα : Summable α) (hsβ : Summable β)
    (hnorm : gam + (∑' i, α i) + ∑' j, β j = 1) :
    ((tauEdreiProb gam α β hgam hα hβ hsα hsβ hnorm : ProbabilityMeasure ℝ) : Measure ℝ)
      = tauEdrei gam α β := rfl

/-- **Clause (2) of `cor:topological-embedding`, at infinitely many parameters.**  A sequence of
Schoenberg--Edrei parameter measures converges weakly exactly when all of its moments converge.

The support bound `[-1,1]` is uniform in the sequence -- it is forced by the normalization
`γ + Σαᵢ + Σβⱼ = 1` alone -- which is what licenses the moment criterion. -/
theorem tendsto_tauEdreiProb_iff_tendsto_moments {ι : Type*} {L : Filter ι}
    {gam : ι → ℝ} {α β : ι → ℕ → ℝ} {gam₀ : ℝ} {α₀ β₀ : ℕ → ℝ}
    (hgam : ∀ i, 0 ≤ gam i) (hα : ∀ i j, 0 ≤ α i j) (hβ : ∀ i j, 0 ≤ β i j)
    (hsα : ∀ i, Summable (α i)) (hsβ : ∀ i, Summable (β i))
    (hnorm : ∀ i, gam i + (∑' j, α i j) + ∑' j, β i j = 1)
    (hgam₀ : 0 ≤ gam₀) (hα₀ : ∀ j, 0 ≤ α₀ j) (hβ₀ : ∀ j, 0 ≤ β₀ j)
    (hsα₀ : Summable α₀) (hsβ₀ : Summable β₀)
    (hnorm₀ : gam₀ + (∑' j, α₀ j) + ∑' j, β₀ j = 1) :
    Tendsto (fun i => tauEdreiProb (gam i) (α i) (β i) (hgam i) (hα i) (hβ i) (hsα i) (hsβ i)
        (hnorm i)) L (𝓝 (tauEdreiProb gam₀ α₀ β₀ hgam₀ hα₀ hβ₀ hsα₀ hsβ₀ hnorm₀))
      ↔ ∀ k : ℕ, Tendsto (fun i => ∫ s, s ^ k ∂(tauEdrei (gam i) (α i) (β i))) L
          (𝓝 (∫ s, s ^ k ∂(tauEdrei gam₀ α₀ β₀))) := by
  refine Shields.tendsto_iff_tendsto_integral_pow (by norm_num : (-1 : ℝ) ≤ 1) ?_ ?_
  · intro i
    rw [tauEdreiProb_coe]
    exact tauEdrei_compl_Icc (hgam i) (hα i) (hβ i) (hsα i) (hsβ i) (hnorm i)
  · rw [tauEdreiProb_coe]
    exact tauEdrei_compl_Icc hgam₀ hα₀ hβ₀ hsα₀ hsβ₀ hnorm₀

/-- The direction the corollary uses: moment convergence, which the kernel's Taylor coefficients
deliver, gives the weak limit. -/
theorem tendsto_tauEdreiProb_of_tendsto_moments {ι : Type*} {L : Filter ι}
    {gam : ι → ℝ} {α β : ι → ℕ → ℝ} {gam₀ : ℝ} {α₀ β₀ : ℕ → ℝ}
    (hgam : ∀ i, 0 ≤ gam i) (hα : ∀ i j, 0 ≤ α i j) (hβ : ∀ i j, 0 ≤ β i j)
    (hsα : ∀ i, Summable (α i)) (hsβ : ∀ i, Summable (β i))
    (hnorm : ∀ i, gam i + (∑' j, α i j) + ∑' j, β i j = 1)
    (hgam₀ : 0 ≤ gam₀) (hα₀ : ∀ j, 0 ≤ α₀ j) (hβ₀ : ∀ j, 0 ≤ β₀ j)
    (hsα₀ : Summable α₀) (hsβ₀ : Summable β₀)
    (hnorm₀ : gam₀ + (∑' j, α₀ j) + ∑' j, β₀ j = 1)
    (hmom : ∀ k : ℕ, Tendsto (fun i => ∫ s, s ^ k ∂(tauEdrei (gam i) (α i) (β i))) L
      (𝓝 (∫ s, s ^ k ∂(tauEdrei gam₀ α₀ β₀)))) :
    Tendsto (fun i => tauEdreiProb (gam i) (α i) (β i) (hgam i) (hα i) (hβ i) (hsα i) (hsβ i)
      (hnorm i)) L (𝓝 (tauEdreiProb gam₀ α₀ β₀ hgam₀ hα₀ hβ₀ hsα₀ hsβ₀ hnorm₀)) :=
  (tendsto_tauEdreiProb_iff_tendsto_moments hgam hα hβ hsα hsβ hnorm hgam₀ hα₀ hβ₀ hsα₀ hsβ₀
    hnorm₀).2 hmom

end EdreiRecon
