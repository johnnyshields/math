/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Ribbon.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.Cases
import SkewRestorationClock.Probes.Corner
import SkewRibbonRecognition.Reduction.DominoProbeProof

/-!
# `lem:probes`, empty `D⁻`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`): "It remains that `D⁻` is empty.  Then `C⁻` is empty by corner
transport, so both outers are ribbons of the same length `m = M`. ... The matched probe has the
same smaller area by homogeneity.  At `m = 2` we have the two original domino charts."

For ribbon outers of at least three cells, the two charts read one probe function on the first
two diagonals of the source outer (the two-selector computation); the probe is a domino on the
mate side with the original marks.
-/

namespace SkewRestorationClock

open SkewGluing SkewGluing.Plan SkewRibbonRecognition

/-- **`lem:probes`, empty `D⁻`.** -/
theorem lemProbesRibbon : LemProbesRibbon := by
  intro p χ χ' hpair hs hnd _ hint
  obtain ⟨hχ, hχ', hsch⟩ := hpair
  have hrib := isRibbon_of_interior_empty hχ.1.1 hint
  have hper : χ.period = χ'.period := by rw [hχ.2, hχ'.2]
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, translate_zero.symm⟩
  have hP : cellSchur χ.parent = cellSchur χ'.parent := hsch.symm
  obtain ⟨-, hspan, hint'⟩ := SkewRibbonPeriod.equal_width_ribbon hχ.1 hχ'.1 hch hch' hP hper hint
  have hrib' := isRibbon_of_interior_empty hχ'.1.1 hint'
  have h3 : 3 ≤ χ.D.card := by
    by_contra hlt
    have h2 : χ.D.card = 2 := by have := hχ.1.2.1; omega
    apply hnd
    refine ⟨⟨hχ.1.1, h2⟩, ⟨hχ'.1.1, ?_⟩⟩
    have := hrib.2
    have := hrib'.2
    omega
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hDom : IsDomino (probeDomino χ) := prefix_domino hrib (by omega)
  have hmix : χ.ω.case.IsMixed ↔ χ'.ω.case.IsMixed :=
    same_category hχ.1 hχ'.1 hch hch' hP hper
  have hmatch : ∃ DH : Diagram, IsDomino DH ∧
      cellSchur (χ.ω.compose (probeDomino χ)) = cellSchur (χ'.ω.compose DH) := by
    by_cases hm : χ.ω.case.IsMixed
    · exact mixed_probe_match hχ.1 hχ'.1 hm (hmix.mp hm) hper hP hrib hrib' h3
    · exact ordinary_probe_match hχ.1 hχ'.1 hm (fun h => hm (hmix.mpr h)) hper hP hrib h3
  obtain ⟨DH, hDH, he⟩ := hmatch
  have hsub : probeDomino χ ⊆ χ.D := Finset.filter_subset _ _
  have harea := area_compose_lt hω hχ.1.1 hDom.connected hsub (by rw [hDom.card]; omega)
  have hpl : (⟨probeDomino χ, χ.ω⟩ : Chart).IsProperLegal :=
    ⟨hDom.connected, by rw [hDom.card], hχ.1.2.2.1, hω⟩
  have hpl' : (⟨DH, χ'.ω⟩ : Chart).IsProperLegal :=
    ⟨hDH.connected, by rw [hDH.card], hχ'.1.2.2.1, hχ'.1.2.2.2⟩
  exact ⟨⟨probeDomino χ, χ.ω⟩, ⟨DH, χ'.ω⟩, ⟨⟨⟨hpl, hχ.2⟩, ⟨hpl', hχ'.2⟩, he.symm⟩, harea,
    InnerEquiv.refl _, InnerEquiv.refl _⟩, rfl, rfl⟩

end SkewRestorationClock
