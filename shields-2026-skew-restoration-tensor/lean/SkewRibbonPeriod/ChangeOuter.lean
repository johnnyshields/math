-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/ChangeOuter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/ChangeOuter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/ChangeOuter.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.OuterIndependent
import SkewRibbonPeriod.LocalGluing

/-!
# Changing a proper outer

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:oim`).

If `D ∘_ω E` is source-minimal and `E` is not a line, then for every connected `A` with at least
two cells the chart `A ∘_ω E` is source-minimal, its period divides every proper period at that
source, and the connected Schur class of `A ∘_ω E` has no member with a proper line-inner chart.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- A line diagram contains a translate of a diagram only if the diagram is itself a line. -/
theorem lineInner_of_translate_subset {E T : Diagram} {u : ℤ × ℤ}
    (hsub : translate u E ⊆ T) (hT : IsRowDiagram T ∨ IsColumnDiagram T) :
    IsRowDiagram E ∨ IsColumnDiagram E := by
  have hmem : ∀ x ∈ E, x + u ∈ T := fun x hx =>
    hsub (by rw [mem_translate]; simpa using hx)
  rcases hT with ⟨r, hr⟩ | ⟨c, hc⟩
  · left
    refine ⟨r - u.1, fun x hx => ?_⟩
    have := hr _ (hmem x hx)
    simp only [Prod.fst_add] at this
    omega
  · right
    refine ⟨c - u.2, fun x hx => ?_⟩
    have := hc _ (hmem x hx)
    simp only [Prod.snd_add] at this
    omega

/-- A composition contains a translate of its marked inner. -/
theorem exists_translate_subset_compose {ω : MarkedInner} {A : Diagram} (hA : A.Nonempty) :
    ∃ u, translate u ω.E ⊆ ω.compose A := by
  obtain ⟨d, hd⟩ := hA
  refine ⟨ω.origin A d, fun x hx => ?_⟩
  rw [MarkedInner.mem_compose ⟨d, hd⟩]
  exact Or.inl ⟨d, hd, hx⟩

/-- **`lem:oim`.** -/
theorem change_outer {D : Diagram} {ω : MarkedInner}
    (hχ : (⟨D, ω⟩ : Chart).IsSourceMinimal (ω.compose D)) (hnl : ¬ LineInner ω)
    {A : Diagram} (hA : IsConnectedSkew A) (hAc : 2 ≤ A.card) :
    (⟨A, ω⟩ : Chart).IsSourceMinimal (ω.compose A) ∧
    (∀ ψ : Chart, ψ.IsProperLegal → ψ.IsChartOf (ω.compose A) → ω.period ∣ ψ.period) ∧
    (∀ H, connectedClass (cellSchur (ω.compose A)) H → ¬ HasProperLineChart H) := by
  have hmin : (⟨A, ω⟩ : Chart).IsSourceMinimal (ω.compose A) :=
    Chart.IsSourceMinimal.outer_independent hχ hnl hA hAc
  refine ⟨hmin, fun ψ hψ cψ => hmin.period_dvd hnl hψ cψ, ?_⟩
  rintro H hH ⟨ψ, hψ, ⟨t, ht⟩, hline⟩
  have hω : ω.IsLegal := hmin.1.2.2.2
  have hG : IsConnectedSkew (ω.compose A) := hω.isConnectedSkew_compose hA
  have hs : cellSchur (ω.compose A) = cellSchur ψ.parent := by
    rw [← hH.2, ht, cellSchur_translate]
  obtain ⟨ψ', hψ', hω', -, cψ'⟩ := hψ.exists_chart_of_line hline hG.1 hs
  have hline' : LineInner ψ'.ω := by rw [hω']; exact hline
  have hdvd : ω.period ∣ ψ'.period := hmin.period_dvd hnl hψ' cψ'
  have hp : 0 < ω.period := hω.period_pos
  have hr : 0 < ψ'.period := hψ'.2.2.2.period_pos
  rcases (Int.le_of_dvd hr hdvd).lt_or_eq with hlt | heq
  · obtain ⟨V, t', hV, hVc, hE, -⟩ := gluing_divisible hmin.1 hψ' hmin.2.1 cψ' hlt hdvd
    obtain ⟨u, hu⟩ := exists_translate_subset_compose (ω := ω) hV.2.1
    have hsub : translate (t' + u) ω.E ⊆ ψ'.ω.E := by
      rw [hE, ← translate_translate]
      intro x hx
      rw [mem_translate] at hx ⊢
      exact hu hx
    exact hnl (lineInner_of_translate_subset hsub hline')
  · obtain ⟨δ, hδ, -⟩ := hmin.1.equal_periods_cases hψ' hmin.2.1 cψ' heq
    have hsub : translate δ ω.E ⊆ ψ'.ω.E := by
      rw [hδ]
    exact hnl (lineInner_of_translate_subset hsub hline')

end SkewRibbonPeriod
