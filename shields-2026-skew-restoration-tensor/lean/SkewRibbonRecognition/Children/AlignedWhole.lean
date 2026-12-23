-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/AlignedWhole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/AlignedWhole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/AlignedWhole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.AlignedFinish
import SkewRibbonRecognition.Children.SameMark
import SkewGluing.MainTheorems

/-!
# The aligned finish, whole parents

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The aligned finish" (`sec:children`,
`ge:aligned-finish`), the whole-parent assertion.

Two sources `E = V ∘_μ J` and `U = V' ∘_{μ'} J` with proper charts over the same chart
`J = A_J ∘_κ K`, whose marks have periods divisible by that of `κ`, both have proper legal charts
through the same full marked inner `κ` with strictly smaller outers.  If the two whole Schur
functions agree, the genuine outers have equal Schur functions (`aligned_finish_whole`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`ge:aligned-finish`, whole parents.** -/
theorem aligned_finish_whole {χ : Chart} (hχ : χ.IsProperLegal) {μ μ' : MarkedInner}
    (hμ : μ.IsLegal) (hμ' : μ'.IsLegal) (hE : μ.E = χ.parent) (hE' : μ'.E = χ.parent)
    (hd : χ.period ∣ μ.period) (hd' : χ.period ∣ μ'.period) {V V' : Diagram}
    (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V') (hV2 : 2 ≤ V.card) (hV2' : 2 ≤ V'.card)
    (hs : cellSchur (μ.compose V) = cellSchur (μ'.compose V')) :
    ∃ B B' : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧ (Chart.mk B' χ.ω).IsProperLegal ∧
      (Chart.mk B χ.ω).IsChartOf (μ.compose V) ∧ (Chart.mk B' χ.ω).IsChartOf (μ'.compose V') ∧
      B.card < (μ.compose V).card ∧ B'.card < (μ'.compose V').card ∧
      cellSchur B = cellSchur B' := by
  obtain ⟨B, hB, hBof, hBc, ν, γ, hre, rfl⟩ := aligned_finish_chart hχ hμ hE hd hV hV2
  obtain ⟨B', hB', hBof', hBc', ν', γ', hre', rfl⟩ := aligned_finish_chart hχ hμ' hE' hd' hV' hV2'
  refine ⟨_, _, hB, hB', hBof, hBof', hBc, hBc', ?_⟩
  have hceq : μ.compose V = χ.ω.compose (ν.compose (γ V)) := hre.compose_eq V hV
  have hceq' : μ'.compose V' = χ.ω.compose (ν'.compose (γ' V')) := hre'.compose_eq V' hV'
  rw [hceq, hceq'] at hs
  exact same_mark_injective hχ.2.2.2 hB.1 hB'.1 hs

/-- **`ge:aligned-finish`, the prescribed fiber.**  A diagram `U` with a proper legal chart through
the same marked inner `K` as a chart of the connected whole parent `E`, with an outer of equal
Schur function, lies in the fiber of any source-minimal chart of `E`
(`shields-2026-skew-gluing.tex#thm:source-minimal-domination`). -/
theorem aligned_finish_fiber {E : Diagram} (hE : IsConnectedSkew E) {χ₀ : Chart}
    (hmin : χ₀.IsSourceMinimal E) {K : MarkedInner} {B B' : Diagram}
    (hB : (Chart.mk B K).IsProperLegal) (hBof : (Chart.mk B K).IsChartOf E)
    (hB' : (Chart.mk B' K).IsProperLegal) (hs : cellSchur B = cellSchur B') {t : ℤ × ℤ} :
    translate t (K.compose B') ∈ fiberClass cellSchur χ₀.ω (cellSchur χ₀.D) := by
  have hdom := SkewGluing.source_minimal_domination (cellSchur E) ⟨E, hE, rfl⟩ χ₀ hmin
  refine hdom.1 _ hB hBof ?_
  exact ⟨K.compose B', ⟨B', hB'.1, hB'.2.1, hs.symm, Or.inl rfl⟩, t, rfl⟩

end SkewRibbonRecognition
