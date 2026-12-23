/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Statement
import SkewRestorationBash.OrdinaryNoTailsExit
import SkewRestorationBash.OrdinaryFrameTransport

/-!
# Ordinary no-tail ribbon outer, charts without the area package

The source-minimal chart whose mark is ordinary (case (a) or (b)) of positive width
with no middle tail (phases \(s=w\), \(t=0\)) and whose outer is a ribbon.  The row-outer
subcase gives a proper legal chart of every specified mate, in the HH gauge directly and in
the VV gauge by antitransposition.  None of these charts uses the smaller-area package,
which enters only for the prescribed fiber.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The ordinary no-tail ribbon-outer source: a legal mark of positive width in case (a) or (b),
with no lower or upper middle tail, on an outer with empty occupied southeast interior. -/
def RibbonOrdinaryNoTail (χ : Chart) : Prop :=
  χ.ω.IsLegalNonempty ∧ (χ.ω.case = .a ∨ χ.ω.case = .b) ∧
    χ.ω.IsPhases χ.ω.widthZ 0 ∧ SkewRibbonPeriod.interior χ.D = ∅

/-- Row outer, HH gauge: the chart of the specified mate, from the original whole equality
alone. -/
theorem ribbon_hh_no_tail_row_chart {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalNonempty) (hcase : χ.ω.case = .a)
    (hphase : χ.ω.IsPhases χ.ω.widthZ 0) (hrow : IsRowDiagram χ.D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  have hpZ : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp₀ : 2 ≤ p := hχ.1.two_le_period
  have hp : (2 : ℤ) ≤ χ.ω.period := by rw [← hpZ]; exact_mod_cast hp₀
  have hwZ : (w : ℤ) = χ.ω.widthZ := rfl
  have hw : 0 < w := by
    have hc := hω.width_pos
    rw [← hwZ] at hc
    exact_mod_cast (show (0 : ℤ) < w by omega)
  have hpw : w < p := by
    exact_mod_cast (show (w : ℤ) < p by rw [hwZ, hpZ]; exact hω.width_lt_period)
  have hM : 2 ≤ M := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  have hI : SkewRibbonPeriod.interior χ.D = ∅ :=
    (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hχ.1.1.1).mpr
      (SkewRibbonPeriod.card_eq_span_of_line (Or.inl hrow))
  have hs : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    obtain ⟨v, hv⟩ := hχ.2.1
    rw [hv, cellSchur_translate] at hwhole
    exact hwhole
  obtain ⟨hspan, hc, hcut, hwrd⟩ := ordinary_no_tail_no_live_words hω hcase hp hphase
    hχ.1.1 hχ.1.2.1 hrow hI hH hs
  obtain ⟨ψ, hproper, hchart, _, _, _, hWspan, _⟩ :=
    ordinary_no_tails_chart_of_native_words hH hM hw hpw hspan hc hcut hwrd
  refine ⟨ψ, hproper, hchart, ?_⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h0 : span ψ.ω.W = 0 := by rw [hne]; simp [span, contents]
  omega

/-- Row outer, VV gauge: antitranspose to the HH gauge and return. -/
theorem ribbon_vv_no_tail_row_chart {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalNonempty) (hcase : χ.ω.case = .b)
    (hphase : χ.ω.IsPhases χ.ω.widthZ 0) (hrow : IsRowDiagram χ.D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) :
    ∃ η : Chart, η.IsProperLegal ∧ η.IsChartOf H := by
  obtain ⟨hmin, hD, _, _, hw, hHH, hleg, hPh⟩ :=
    ordinary_vv_source_frame hχ hcase hω.2 hphase
  have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
    (ordinary_antitranspose_whole_eq_iff F H).mpr hwhole
  have hphase' : χ.at.ω.IsPhases χ.at.ω.widthZ 0 := by rw [hw]; exact hPh
  obtain ⟨ψ, hproper, hChart, hW⟩ :=
    ribbon_hh_no_tail_row_chart hmin hleg hHH hphase' (by rw [hD]; exact hrow)
      (isConnectedSkew_antitranspose hH) hanti
  have hηH := FoldSupplied.at_chartOf hproper hChart
  rw [antitranspose_antitranspose] at hηH
  exact ⟨ψ.at, hproper.at hW, hηH⟩

end SkewRestorationBash
