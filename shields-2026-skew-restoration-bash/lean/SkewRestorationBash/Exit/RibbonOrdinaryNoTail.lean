/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailRow

/-!
# Ordinary no-tail ribbon-outer exit

The chart exit for a source-minimal chart whose outer is a ribbon and whose mark is ordinary
of positive width with no middle tail.  The VV gauge reduces to the HH gauge by
antitransposition for every ribbon outer.  The HH gauge with a row outer is proved
(`ribbon_hh_no_tail_row_chart`); the HH gauge with a non-row ribbon outer, which is exactly
the case with a live occurrence, is the single named hypothesis `RibbonHHNoTailLiveExit`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The HH no-tail ribbon exit with a live occurrence: the outer is a ribbon but not a row. -/
def RibbonHHNoTailLiveExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → RibbonOrdinaryNoTail χ →
    χ.ω.case = .a → ¬ IsRowDiagram χ.D → IsConnectedSkew H → cellSchur F = cellSchur H →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty

/-- The ordinary no-tail ribbon-outer chart exit. -/
def RibbonOrdinaryNoTailChartExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → RibbonOrdinaryNoTail χ →
    IsConnectedSkew H → cellSchur F = cellSchur H →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The VV live gauge reduces to the HH live gauge on the antitransposed pair. -/
theorem ribbon_vv_no_tail_chart_of_hh {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalNonempty) (hcase : χ.ω.case = .b)
    (hphase : χ.ω.IsPhases χ.ω.widthZ 0) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hrow : ¬ IsRowDiagram χ.D) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hHH : RibbonHHNoTailLiveExit) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H := by
  obtain ⟨hmin, hD, _, _, hw, hcaseA, hleg, hPh⟩ :=
    ordinary_vv_source_frame hχ hcase hω.2 hphase
  have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
    (ordinary_antitranspose_whole_eq_iff F H).mpr hwhole
  have hphase' : χ.at.ω.IsPhases χ.at.ω.widthZ 0 := by rw [hw]; exact hPh
  obtain ⟨ψ, hproper, hChart, hW⟩ :=
    hHH (antitranspose F) (antitranspose H) χ.at hmin
      ⟨hleg, Or.inl hcaseA, hphase', by rw [hD]; exact hI⟩ hcaseA (by rw [hD]; exact hrow)
      (isConnectedSkew_antitranspose hH) hanti
  have hηH := FoldSupplied.at_chartOf hproper hChart
  rw [antitranspose_antitranspose] at hηH
  exact ⟨ψ.at, hproper.at hW, hηH⟩

/-- The ordinary no-tail ribbon-outer exit, conditional only on the HH live gauge. -/
theorem ribbon_ordinary_no_tail_chart_exit (hHH : RibbonHHNoTailLiveExit) :
    RibbonOrdinaryNoTailChartExit := by
  intro F H χ hχ hR hH hs
  obtain ⟨hω, hc, hph, hI⟩ := hR
  by_cases hrow : IsRowDiagram χ.D
  · rcases hc with ha | hb
    · obtain ⟨ψ, h1, h2, _⟩ := ribbon_hh_no_tail_row_chart hχ hω ha hph hrow hH hs
      exact ⟨ψ, h1, h2⟩
    · exact ribbon_vv_no_tail_row_chart hχ hω hb hph hrow hH hs
  · rcases hc with ha | hb
    · obtain ⟨ψ, h1, h2, _⟩ := hHH F H χ hχ ⟨hω, Or.inl ha, hph, hI⟩ ha hrow hH hs
      exact ⟨ψ, h1, h2⟩
    · exact ribbon_vv_no_tail_chart_of_hh hχ hω hb hph hI hrow hH hs hHH

end SkewRestorationBash
