/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonMixedCase

/-!
# Case (c) of the mixed exit from case (d) on the rotated mate

Whole rotation exchanges the cases `c` and `d`, preserves the Schur class, the width, the
span of the inner and the ribbon shape of the outer.  Hence a source-minimal chart of case `c`
rotates to a source-minimal chart of case `d` on the rotated parent, and a chart of the rotated
mate rotates back to a chart of the mate.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The score of a chart is unchanged by whole rotation. -/
theorem chart_score_rotate (χ : Chart) : χ.rotate.score = χ.score := by
  change toLex (χ.ω.rotate.width, span χ.ω.rotate.E) = toLex (χ.ω.width, span χ.ω.E)
  rw [width_rotate, MarkedInner.rotate_E, span_rotate]

/-- Source minimality is preserved by whole rotation. -/
theorem isSourceMinimal_rotate {χ : Chart} {F : Diagram} (hχ : χ.IsSourceMinimal F) :
    χ.rotate.IsSourceMinimal (rotate F) := by
  refine ⟨hχ.1.rotate, TwoRoots.chart_rotate hχ.1 hχ.2.1, fun χ' h' hc' => ?_⟩
  have h := hχ.2.2 χ'.rotate h'.rotate (by
    have := TwoRoots.chart_rotate h' hc'
    rwa [SkewGluing.rotate_rotate] at this)
  rw [chart_score_rotate χ'] at h
  rw [chart_score_rotate χ]
  exact h

/-- A ribbon outer stays a ribbon under whole rotation. -/
theorem interior_rotate_eq_empty {D : Diagram} (hD : IsConnectedSkew D)
    (h : SkewRibbonPeriod.interior D = ∅) : SkewRibbonPeriod.interior (rotate D) = ∅ := by
  have hc := (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp h
  exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span (isConnectedSkew_rotate hD).1).mpr
    (by rw [Chart.card_rotate, span_rotate]; exact hc)

/-- Case `c` of the mixed exit follows from case `d`. -/
theorem ribbon_mixed_exit_of_case_d
    (hd : ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .d → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H) :
    RibbonMixedChartExit := by
  intro F H χ hχ hH hs hI hmix
  obtain ⟨hW, hcase⟩ := hmix
  rcases hcase with hc | hdd
  · obtain ⟨ψ, hψ, hch⟩ := hd (rotate F) (rotate H) χ.rotate (isSourceMinimal_rotate hχ)
      (isConnectedSkew_rotate hH) (by rw [cellSchur_rotate, cellSchur_rotate]; exact hs)
      (interior_rotate_eq_empty hχ.1.1 hI) (rotate_W_nonempty hW) (rotate_case_d hc)
    refine ⟨ψ.rotate, hψ.rotate, ?_⟩
    have := TwoRoots.chart_rotate hψ hch
    rwa [SkewGluing.rotate_rotate] at this
  · exact hd F H χ hχ hH hs hI hW hdd

end SkewRestorationBash
