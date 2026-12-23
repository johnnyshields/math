/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.LogPotential
import EdreiRecon.WeakLimit

/-!
# The logarithmic kernel as a continuous curve in `L¹`

The `L¹` theory of the kernel `z ↦ log ‖z - p‖` now lives in
`Shields.Analysis.Complex.LogPotential`, shared across the papers in this repository and
written in the form a Mathlib pull request would take.  Nothing was dropped in the move and
no statement changed; what remains here is the re-export together with the one corollary
that is not paper-independent, because it consumes `EdreiRecon.WeakLimit`.

Everything rests on one inequality.  For `z` at distance at most `R` from `p`,

  `|log ‖z - p‖| ≤ |log (z.im - p.im)| + |log R|`,

valid off the horizontal line through `p` (`abs_log_norm_sub_le`).  The right-hand side is a
function of the imaginary part alone, so a single dominating function serves the whole
parameter interval `[0,1]` and dominated convergence replaces every uniform-integrability
argument.  The consequence used here is `tendsto_integral_abs_logPotential_sub`: weak
convergence of probability measures on `[0,1]` gives `L¹(Q)` convergence of their
logarithmic potentials on every compact `Q ⊆ ℂ`, including the part of `Q` that meets
`[0,1]`.

`tendsto_integral_abs_logPotential_empirical_sub` specializes that to the empirical zero
measures of `thm:riesz`, drawing the weak convergence from
`EdreiRecon.tendsto_empirical_of_tendsto_powerSum`: convergence of the normalized power sums
of the rank-`k` zeros is by itself enough.  `EdreiRecon.PotentialTheory` is where that
becomes a field of `EdreiRecon.Missing`.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

export Shields (abs_log_norm_sub_le volume_im_eq ae_im_ne measurable_logKernel_left
  measurableSet_reProdIm integrableOn_reProdIm integrableOn_dominating exists_norm_le
  integrableOn_dominating_of_isBounded integrableOn_logIm_add integrableOn_log_norm_sub
  tendsto_integral_abs_log_norm_sub logKernelL1 norm_toLp_eq dist_logKernelL1
  continuous_logKernelL1 isCompact_image_logKernelL1 measurable_logKernel_uncurry
  measurable_logPotential norm_sub_le_of_mem_Icc abs_logPotential_le integrableOn_logPotential
  tendsto_logPotential_of_tendsto tendsto_integral_abs_logPotential_sub)

/-- The empirical form used by `thm:riesz`: convergence of the normalized power sums of the
rank-`k` zeros is by itself enough for `L¹(Q)` convergence of the potentials. -/
theorem tendsto_integral_abs_logPotential_empirical_sub {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    {Q : Set ℂ} (hQ : IsCompact Q) :
    Tendsto (fun n => ∫ z in Q, |logPotential (μs n) z - logPotential μ z|) atTop (𝓝 0) :=
  tendsto_integral_abs_logPotential_sub
    (fun n => by rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n))
    hμ (tendsto_empirical_of_tendsto_powerSum hemp hroot hμ hpow) hQ

end EdreiRecon
