/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Terminal
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The compactness in `cor:atomic-compactification`

Formalizes the existence half of `shields-2026-zero-reconstruction-edrei.tex`, §5
(`cor:atomic-compactification`): that a limiting measure exists at all.

`Terminal` proves the arithmetic of the weights — `θ_0` and `θ_1` as `eq:atomic-measure` writes
them, their densities, at most one endpoint atom, and `ω_k > 0` — and records three clauses it
does not prove.  Two of those three are quoted from the companion classification and from
Delvaux--Duits: the closed form of the multiplicity `δ_0(n,k)`, and absolute continuity of the
residual.  The third is **existence of the limiting measure**, and that one is not quoted from
anywhere: it is a compactness statement, and the corollary is named for it.

`Mathlib.MeasureTheory.Measure.Prokhorov` supplies what it needs.  Probability measures giving
no mass outside a fixed compact form a **compact** set of probability measures, so any family of
them has a cluster point that is again carried by that compact.  Applied to the empirical
measures of the zeros of `P_{n,k}`, all of which lie in `[0,1]`, this gives a limit measure
along a subnet with no hypothesis about moments, multiplicities, or the residual's regularity.

What this does **not** give, and what stays with the two quoted clauses, is *which* measure the
limit is: uniqueness of the cluster point needs the moments to converge, and identifying it with
`eq:atomic-measure` needs the multiplicity closed form.  Compactness gives existence; it never
gives identification.  At `k = 1` the tree does have the full limit —
`ReversedPolynomial.exists_tendsto_empirical_of_reversed` through
`PowerSumsUnconditional`, where the power sums converge — so what is added here is the general
`k`, where they are not available.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace EdreiRecon

/-! ## Weak compactness on a fixed compact carrier -/

/-- **Probability measures carried by `[0,1]` form a compact set.**  Prokhorov's theorem at the
constant compact `K_n = [0,1]` and the null tightness bound `u_n = 0`. -/
theorem isCompact_probabilityMeasure_carried_Icc :
    IsCompact {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0} := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (E := ℝ) (u := fun _ : ℕ => (0 : NNReal)) (K := fun _ : ℕ => Icc (0 : ℝ) 1)
    tendsto_const_nhds (fun _ => isCompact_Icc) (Or.inl inferInstance)
  convert h using 1
  ext μ
  have hiff : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ↔ μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ⟨fun hh => by exact_mod_cast hh, fun hh => by exact_mod_cast hh⟩
  simp only [Set.mem_ofPred_eq, nonpos_iff_eq_zero, hiff]
  exact ⟨fun hμ _ => hμ, fun hμ => hμ 0⟩

/-- **Existence of a limit measure, by compactness.**  A family of probability measures all
carried by `[0,1]` has a cluster point along any nontrivial filter, and the cluster point is
carried by `[0,1]` too.

This is `cor:atomic-compactification`'s existence clause: the limiting object is produced, and
nothing about the zeros beyond their location is used. -/
theorem exists_clusterPt_of_carried_Icc {ι : Type*} {L : Filter ι} [L.NeBot]
    (μs : ι → ProbabilityMeasure ℝ)
    (h : ∀ i, ((μs i : Measure ℝ)) (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧ MapClusterPt μ L μs := by
  obtain ⟨μ, hmem, hcl⟩ := isCompact_probabilityMeasure_carried_Icc.exists_clusterPt
    (f := L.map μs) (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' h)))
  exact ⟨μ, hmem, hcl⟩

/-- The same statement along `atTop` on `ℕ`, which is the corollary's own indexing: the
empirical measures of the zeros at degree `n` have a limit point as `n → ∞`. -/
theorem exists_clusterPt_atTop_of_carried_Icc (μs : ℕ → ProbabilityMeasure ℝ)
    (h : ∀ n, ((μs n : Measure ℝ)) (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      MapClusterPt μ atTop μs :=
  exists_clusterPt_of_carried_Icc μs h

end EdreiRecon
