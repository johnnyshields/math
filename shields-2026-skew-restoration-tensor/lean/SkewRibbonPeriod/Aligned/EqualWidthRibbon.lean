-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/EqualWidthRibbon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonPeriod/Aligned/EqualWidthRibbon.lean
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/EqualWidthRibbon.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/EqualWidthRibbon.lean (spanning ribbon head inclusions)
import SkewRibbonPeriod.Aligned.CornerBridge
import SkewRibbonPeriod.Aligned.EqualWidth

/-!
# Equal-period charts of a ribbon source have equal widths and a ribbon outer

Formalizes `shields-2026-skew-ribbon-period.tex`, "Completion of period rigidity" (`sec:fold`,
`cor:equal-width-ribbon`), with `eq:exact-corner-transport`.

Let `F = D ∘_ω E` and `H = C ∘_η U` be proper legal charts with `s_F = s_H` and a common period,
`D` a ribbon (its southeast interior is empty).  The span law gives equal overlap widths and equal
outer spans; the complete proper corners agree, the corner of the ribbon source has no factor of
span at least the period, and every interior component of `C` would contribute one, so the
interior of `C` is empty.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

open scoped Classical in
/-- **`cor:equal-width-ribbon`.**  Proper legal charts of Schur-equal diagrams with a common period
and a ribbon source outer have equal overlap widths, equal outer spans, and a ribbon second
outer. -/
theorem equal_width_ribbon {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hp : χ.period = χ'.period)
    (hrib : (χ.D.filter fun x => x + eCell ∈ χ.D) = ∅) :
    χ.ω.width = χ'.ω.width ∧ span χ.D = span χ'.D ∧
      (χ'.D.filter fun x => x + eCell ∈ χ'.D) = ∅ := by
  obtain ⟨hD, hDc, -, hω⟩ := hχ
  obtain ⟨hC, hCc, -, hη⟩ := hχ'
  have hFc : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hHc : IsConnectedSkew χ'.parent := hη.isConnectedSkew_compose hC
  obtain ⟨t, rfl⟩ := hF
  obtain ⟨t', rfl⟩ := hH
  rw [cellSchur_translate, cellSchur_translate] at hs
  have hspan := span_eq_of_cellSchur_eq hFc hHc hs
  have h1 := MarkedInner.span_compose hD hω
  have h2 := MarkedInner.span_compose hC hη
  have hw1 := hω.2.2.1
  have hw2 := hη.2.2.1
  have hper : 0 < χ.ω.period := hω.period_pos
  have hp' : χ'.ω.period = χ.ω.period := hp.symm
  have key : χ.ω.period.toNat * span χ.D + χ.ω.width =
      χ.ω.period.toNat * span χ'.D + χ'.ω.width := by
    have e1 : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = _ := h1
    have e2 : ((span (χ'.ω.compose χ'.D) : ℕ) : ℤ) = _ := h2
    have e3 : span χ.parent = span χ'.parent := hspan
    change span (χ.ω.compose χ.D) = span (χ'.ω.compose χ'.D) at e3
    rw [hp'] at e2
    have e4 : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = ((span (χ'.ω.compose χ'.D) : ℕ) : ℤ) := by
      rw [e3]
    rw [e1, e2] at e4
    have : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hper.le
    zify
    rw [this]
    linarith
  obtain ⟨hwu, hMM⟩ := equal_width_of_span_law (p := χ.ω.period.toNat)
    (by have := hw1.2; omega) (by have := hw2.2; rw [hp'] at this; omega) key
  refine ⟨hwu, hMM, ?_⟩
  -- corner transport
  have hcorner := interiorSchur_eq_of_cellSchur_eq hFc hHc hs
  set ωC := toCornerMark χ.ω with hωC
  set ηC := toCornerMark χ'.ω with hηC
  have hωl : ωC.IsLegal := toCornerMark_isLegal hω
  have hηl : ηC.IsLegal := toCornerMark_isLegal hη
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hxI : x ∈ CornerGluing.diagramInterior χ'.D := hx
  have hCcor : CornerGluing.IsConnectedSkew χ'.D := hC
  have hDcor : CornerGluing.IsConnectedSkew χ.D := hD
  have hT : (CornerGluing.diagramInterior χ'.D).filter
        (fun y => CornerGluing.DiagReach (CornerGluing.diagramInterior χ'.D) x y) ∈
      CornerGluing.edgeComponents (CornerGluing.diagramInterior χ'.D) :=
    Finset.mem_image.2 ⟨x, hxI, rfl⟩
  set T := (CornerGluing.diagramInterior χ'.D).filter
    (fun y => CornerGluing.DiagReach (CornerGluing.diagramInterior χ'.D) x y) with hTdef
  have hdvd := hηl.child_dvd_cofactor hCcor hCc hT
  have hirr := hηl.irreducible_child hCcor hT
  have hspan_ge := hηl.child_span_ge_period hCcor hT
  have hkH : CornerGluing.cellSchur (CornerGluing.diagramInterior (ηC.compose χ'.D))
      (CornerGluing.IsSkew.interior (hηl.connected_compose hCcor).1) =
      CornerGluing.cellSchur (CornerGluing.diagramInterior χ'.parent)
        (CornerGluing.IsSkew.interior hHc.1) :=
    CornerGluing.cellSchur_congr
      (congrArg CornerGluing.diagramInterior (toCornerMark_compose χ'.ω χ'.D)) _ _
  have hkF : CornerGluing.cellSchur (CornerGluing.diagramInterior (ωC.compose χ.D))
      (CornerGluing.IsSkew.interior (hωl.connected_compose hDcor).1) =
      CornerGluing.cellSchur (CornerGluing.diagramInterior χ.parent)
        (CornerGluing.IsSkew.interior hFc.1) :=
    CornerGluing.cellSchur_congr
      (congrArg CornerGluing.diagramInterior (toCornerMark_compose χ.ω χ.D)) _ _
  have hdvdF : CornerGluing.cellSchur (ηC.compose T)
      (hηl.connected_compose (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hCcor.1) hT)).1 ∣
      CornerGluing.cellSchur (CornerGluing.diagramInterior (ωC.compose χ.D))
        (CornerGluing.IsSkew.interior (hωl.connected_compose hDcor).1) := by
    rw [hkF, hcorner, ← hkH]
    exact hdvd
  have hs' : ωC.period ≤ (SkewCornerDescent.Matrix.polynomialSpan (CornerGluing.cellSchur (ηC.compose T)
      (hηl.connected_compose (CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hCcor.1) hT)).1) : ℤ) := by
    have : ωC.period = ηC.period := hp
    rw [this]
    exact hspan_ge
  obtain ⟨⟨Z, hZ⟩, -⟩ := (hωl.highSpan_factor_iff hDcor hDc hirr hs').1 hdvdF
  have hempty : CornerGluing.diagramInterior χ.D = ∅ := hrib
  rw [hempty] at hZ
  simp [CornerGluing.edgeComponents] at hZ

end SkewRibbonPeriod
