/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.LogPotential
import EdreiClass.WeakLimit

/-!
# The logarithmic kernel as a continuous curve in `L¹`

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A «Uniform meromorphic
Andréief and residue estimates» (`app:uniform-asymptotics`, `lem:app-log-kernel`,
`cor:app-riesz-input`).

The `L¹` theory itself now lives in `Shields.Analysis.Complex.LogPotential`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing
was dropped in the move and no statement changed; what remains here is the re-export together
with the one corollary that is not paper-independent, because it consumes
`EdreiClass.WeakLimit`.

Everything rests on one inequality.  For `z` at distance at most `R` from `p`,

  `|log ‖z - p‖| ≤ |log (z.im - p.im)| + |log R|`,

valid off the horizontal line through `p` (`abs_log_norm_sub_le`).  The right-hand side is a
function of the imaginary part alone, so it is integrable on every bounded plane region by
Fubini and the interval integrability of the logarithm, and — this is what makes the whole
appendix work — it does not change when `p` moves along the real axis.  A single dominating
function therefore serves the entire parameter interval `[0,1]`, and dominated convergence
replaces every uniform-integrability argument.

`lem:app-log-kernel` is `continuous_logKernelL1` together with `isCompact_image_logKernelL1`,
its second assertion, and `eq:app-potential-L1` is `tendsto_integral_abs_logPotential_sub`.
The empirical form below draws its weak convergence from
`EdreiClass.tendsto_empirical_of_tendsto_powerSum`, so that convergence of the normalized
power sums of the rank-`k` zeros gives `eq:app-potential-L1` outright.

What is NOT proved is `cor:app-riesz-input`.  That corollary is a statement about the
exceptional parameter set — that the only Riesz charge sits on the `k | k+1` switching band and
at `z ∈ {0,1}` — and it consumes Pick–Edrei critical rigidity, circular rigidity, real
switching and the no-escape lemma, none of which is formalized here.  Its two named inputs are
`thm:app-cluster` and `prop:app-L1`; `lem:app-log-kernel` reaches it only through the second.
This file's conclusion IS a field of `EdreiClass.Missing` once monicity is used, since the
paper's `u_{n,k}` is the logarithmic potential of `μ_{n,k}` identically —
`PotentialTheory.missing_logPotential_of_tendsto_powerSum` makes that step.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiClass

export Shields (abs_log_norm_sub_le volume_im_eq ae_im_ne measurable_logKernel_left
  measurableSet_reProdIm integrableOn_reProdIm integrableOn_dominating exists_norm_le
  integrableOn_dominating_of_isBounded integrableOn_logIm_add integrableOn_log_norm_sub
  tendsto_integral_abs_log_norm_sub logKernelL1 norm_toLp_eq dist_logKernelL1
  continuous_logKernelL1 isCompact_image_logKernelL1 measurable_logKernel_uncurry
  measurable_logPotential norm_sub_le_of_mem_Icc abs_logPotential_le integrableOn_logPotential
  tendsto_logPotential_of_tendsto tendsto_integral_abs_logPotential_sub)

/-- The empirical form used by `thm:riesz`: convergence of the normalized power sums of the
rank-`k` zeros is by itself enough for `eq:app-potential-L1`. -/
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

end EdreiClass
