-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/AlignedFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/AlignedFinish.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/AlignedFinish.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.StrictArea
import SkewGluing.MinimalFibers
import SkewGluing.Aligned

/-!
# The aligned finish

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The aligned finish" (`sec:children`,
`ge:aligned-finish`), the first two assertions.

For an actual proper chart `J = A_J ∘_κ K` and a legal mark `μ` on `J` whose period is divisible by
the period of `κ`, full aligned gluing gives a legal mark `ν` on `A_J` and a gauge `γ` with
`V ∘_μ J = (γ V ∘_ν A_J) ∘_κ K` for every connected `V` (`aligned_finish_lift`), and equal outer
functions stay equal.  When the period of `μ` is strictly larger than that of `κ`, the chart
`(V, μ)` of the source `V ∘_μ J` is not source-minimal (`aligned_finish_not_minimal`); no
minimum on `J` or `K` is used.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`ge:aligned-finish`, source lift.**  The reassociation exists, with one `(ν, γ)` for all
outers `V`, and it preserves equality of outer functions. -/
theorem aligned_finish_lift {χ : Chart} (hχ : χ.IsProperLegal) {μ : MarkedInner} (hμ : μ.IsLegal)
    (hE : μ.E = χ.parent) (hdvd : χ.period ∣ μ.period) :
    ∃ (ν : MarkedInner) (γ : Diagram → Diagram), MarkedInner.IsReassociation χ.ω μ χ.D ν γ ∧
      ∀ V V' : Diagram, IsConnectedSkew V → IsConnectedSkew V' → cellSchur V = cellSchur V' →
        IsConnectedSkew (γ V) ∧ cellSchur (ν.compose (γ V)) = cellSchur (ν.compose (γ V')) := by
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨ν, γ, hre⟩ := MarkedInner.IsLegal.aligned hχ.2.2.2 hχ.1 hμ hE (a := a)
    (by simpa [Chart.period, MarkedInner.period, mul_comm] using ha)
  refine ⟨ν, γ, hre, fun V V' hV hV' hs => ?_⟩
  have hc : ∀ W, IsConnectedSkew W → IsConnectedSkew (γ W) := by
    intro W hW
    rcases hre.gamma with h | ⟨h, -⟩
    · rw [h]; exact hW
    · rw [h]; exact isConnectedSkew_antitranspose hW
  have hs' : cellSchur (γ V) = cellSchur (γ V') := by
    rcases hre.gamma with h | ⟨h, -⟩
    · rw [h]; exact hs
    · rw [h]; simp only [cellSchur_antitranspose, hs]
  exact ⟨hc V hV, cellSchur_compose_eq hre.legal (hc V hV) (hc V' hV') hs'⟩

/-- The lifted chart of a source: for a connected `V` of at least two cells, the aligned lift
presents `V ∘_μ J` as a proper legal chart through the same full marked inner `κ`, with a
strictly smaller outer. -/
theorem aligned_finish_chart {χ : Chart} (hχ : χ.IsProperLegal) {μ : MarkedInner}
    (hμ : μ.IsLegal) (hE : μ.E = χ.parent) (hdvd : χ.period ∣ μ.period) {V : Diagram}
    (hV : IsConnectedSkew V) (hV2 : 2 ≤ V.card) :
    ∃ B : Diagram, (Chart.mk B χ.ω).IsProperLegal ∧ (Chart.mk B χ.ω).IsChartOf (μ.compose V) ∧
      B.card < (μ.compose V).card ∧
      ∃ (ν : MarkedInner) (γ : Diagram → Diagram), MarkedInner.IsReassociation χ.ω μ χ.D ν γ ∧
        B = ν.compose (γ V) := by
  obtain ⟨ν, γ, hre, hcon⟩ := aligned_finish_lift hχ hμ hE hdvd
  have hγV : IsConnectedSkew (γ V) := (hcon V V hV hV rfl).1
  have hγcard : (γ V).card = V.card := by
    rcases hre.gamma with h | ⟨h, -⟩
    · rw [h]; rfl
    · rw [h]; exact card_antitranspose V
  have hD'conn : IsConnectedSkew (ν.compose (γ V)) := hre.legal.isConnectedSkew_compose hγV
  have hproper : (Chart.mk (γ V) ν).IsProperLegal :=
    ⟨hγV, by rw [hγcard]; exact hV2,
      by rw [show (Chart.mk (γ V) ν).ω.E = χ.D from hre.inner]; exact hχ.2.1, hre.legal⟩
  have harea := SkewRibbonPeriod.strict_area hproper
  have hD'card : 2 ≤ (ν.compose (γ V)).card := by
    have := harea.2.1
    simp only [Chart.parent] at this
    rw [hγcard] at this
    omega
  have hχ' : (Chart.mk (ν.compose (γ V)) χ.ω).IsProperLegal :=
    ⟨hD'conn, hD'card, hχ.2.2.1, hχ.2.2.2⟩
  have hceq : μ.compose V = χ.ω.compose (ν.compose (γ V)) := hre.compose_eq V hV
  have hof : (Chart.mk (ν.compose (γ V)) χ.ω).IsChartOf (μ.compose V) :=
    ⟨0, by rw [translate_zero]; exact hceq⟩
  have harea' := SkewRibbonPeriod.strict_area hχ'
  refine ⟨ν.compose (γ V), hχ', hof, ?_, ν, γ, hre, rfl⟩
  have := harea'.2.1
  simp only [Chart.parent] at this
  rw [hceq]; exact this

/-- **`ge:aligned-finish`, the minimum.**  If the period of the mark `μ` on `J` is a strictly
larger multiple of the period of `κ`, the chart `(V, μ)` of `V ∘_μ J` is not source-minimal. -/
theorem aligned_finish_not_minimal {χ : Chart} (hχ : χ.IsProperLegal) {μ : MarkedInner}
    (hμ : μ.IsLegal) (hE : μ.E = χ.parent) (hdvd : χ.period ∣ μ.period)
    (hlt : χ.period < μ.period) {V : Diagram} (hV : IsConnectedSkew V) :
    ¬ (Chart.mk V μ).IsSourceMinimal (μ.compose V) := by
  intro hmin
  obtain ⟨B, hχ', hof, -⟩ := aligned_finish_chart hχ hμ hE hdvd hV hmin.1.2.1
  have hle := hmin.2.2 _ hχ' hof
  rw [Chart.IsProperLegal.score_eq hmin.1 hmin.2.1, Chart.IsProperLegal.score_eq hχ' hof] at hle
  have hpos : 0 < χ.period := hχ.2.2.2.period_pos
  have hdvd' : χ.period.toNat ∣ (Chart.mk V μ).period.toNat := by
    have : (Chart.mk V μ).period = μ.period := rfl
    rw [this]
    have e1 : (χ.period.toNat : ℤ) = χ.period := Int.toNat_of_nonneg hpos.le
    have e2 : (μ.period.toNat : ℤ) = μ.period := Int.toNat_of_nonneg hμ.period_pos.le
    exact Int.natCast_dvd_natCast.1 (by rw [e1, e2]; exact hdvd)
  have hlt' : χ.period.toNat < (Chart.mk V μ).period.toNat := by
    have : (Chart.mk V μ).period = μ.period := rfl
    rw [this]; omega
  have := score_lt_of_dvd (N := span (μ.compose V)) hdvd' hlt'
  exact absurd hle (not_le.2 this)

end SkewRibbonRecognition
