-- TODO-COPIED: skew-area-induction/lean/SkewCornerDescent/ChartCofactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewCornerDescent/ChartCofactor.lean
-- TODO-COPIED: skew-corner-descent/lean/SkewCornerDescent/ChartCofactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewCornerDescent/ChartCofactor.lean (dependency closure of the cell admission)
import SkewCornerDescent.LinePeriod

/-!
# Cofactor descent in the actual source-minimal chart API

Supports `shields-2026-skew-corner-descent.tex`, «Period comparison and polynomial
obstructions» (`sec:periods`, `thm:descent`, `prop:beta-reduction`).
Each statement transfers through proved cell-set and Schur-function bridges.

Sorry-free.
-/

namespace GluingCore
open SkewCornerDescent.Matrix

/-- Equal actual connected functions have equal corner cofactors in the total API. -/
theorem interior_cellSchur_eq_of_eq {D E : Diagram} (hD : IsConnectedSkew D)
    (hE : IsConnectedSkew E) (hs : cellSchur D = cellSchur E) :
    cellSchur (CornerGluing.diagramInterior D) = cellSchur (CornerGluing.diagramInterior E) := by
  have hs' : CornerGluing.cellSchur D hD.1 = CornerGluing.cellSchur E hE.1 := by
    rw [CornerGluing.cellSchur_eq_gluing D hD.1, CornerGluing.cellSchur_eq_gluing E hE.1]
    exact hs
  simpa only [CornerGluing.cellSchur_eq_gluing] using
    CornerGluing.interiorSchur_eq_of_cellSchur_eq hD hE hs'

/-- Rational associates of actual skew Schur functions are equal in the total API. -/
theorem cellSchur_eq_of_associated {D E : Diagram} (hD : IsSkew D) (hE : IsSkew E)
    (hs : Associated (cellSchur D) (cellSchur E)) : cellSchur D = cellSchur E := by
  have hs' : Associated (CornerGluing.cellSchur D hD) (CornerGluing.cellSchur E hE) := by
    rw [CornerGluing.cellSchur_eq_gluing D hD, CornerGluing.cellSchur_eq_gluing E hE]
    exact hs
  have he := CornerGluing.cellSchur_eq_of_associated hD hE hs'
  rw [CornerGluing.cellSchur_eq_gluing D hD, CornerGluing.cellSchur_eq_gluing E hE] at he
  exact he

/-- Every actual child is an irreducible divisor of the actual parent's cofactor. -/
theorem Chart.IsProperLegal.child_factor {χ : Chart} (hχ : χ.IsProperLegal) {C : Diagram}
    (hC : C ∈ edgeComponents (CornerGluing.diagramInterior χ.D)) :
    Irreducible (cellSchur (χ.ω.compose C)) ∧
      cellSchur (χ.ω.compose C) ∣ cellSchur (CornerGluing.diagramInterior χ.parent) := by
  have hi := hχ.2.2.2.toCorner.irreducible_child hχ.1 hC
  have hd := hχ.2.2.2.toCorner.child_dvd_cofactor hχ.1 hχ.2.1 hC
  rw [CornerGluing.cellSchur_eq_gluing] at hi hd
  rw [CornerGluing.cellSchur_eq_gluing] at hd
  rw [MarkedInner.toCorner_compose] at hi
  rw [MarkedInner.toCorner_compose, MarkedInner.toCorner_compose] at hd
  exact And.intro hi hd

/-- High-span irreducible divisors are actual child functions, with no scalar ambiguity. -/
theorem Chart.IsProperLegal.highSpan_child {χ : Chart} (hχ : χ.IsProperLegal)
    {G : Diagram} (hG : IsConnectedSkew G)
    (hs : χ.period ≤ (span G : ℤ))
    (hd : cellSchur G ∣ cellSchur (CornerGluing.diagramInterior χ.parent)) :
    ∃ C : Diagram, C ∈ edgeComponents (CornerGluing.diagramInterior χ.D) ∧
      cellSchur G = cellSchur (χ.ω.compose C) := by
  have hG' : CornerGluing.IsConnectedSkew G := hG
  have hD' : CornerGluing.IsConnectedSkew χ.D := hχ.1
  have hf : Irreducible (CornerGluing.cellSchur G hG'.1) := by
    simpa only [CornerGluing.map_integralCellSchur] using
      CornerGluing.irreducible_integralCellSchur (K := ℚ) hG'
  have hsp : χ.ω.toCorner.period ≤
      (polynomialSpan (CornerGluing.cellSchur G hG'.1) : ℤ) := by
    rw [CornerGluing.polynomialSpan_cellSchur hG']
    exact hs
  have hd' : CornerGluing.cellSchur G hG'.1 ∣
      CornerGluing.cellSchur (CornerGluing.diagramInterior (χ.ω.toCorner.compose χ.D))
        (hχ.2.2.2.toCorner.connected_compose hD').1.interior := by
    rw [CornerGluing.cellSchur_eq_gluing G hG'.1, CornerGluing.cellSchur_eq_gluing,
      MarkedInner.toCorner_compose]
    exact hd
  obtain ⟨C, he⟩ := hχ.2.2.2.toCorner.highSpan_factor_is_child hD' hχ.2.1 hf hsp hd'
  refine ⟨C.1, C.2, ?_⟩
  have hg := CornerGluing.cellSchur_eq_of_associated hG'.1
    (hχ.2.2.2.toCorner.connected_compose
      (CornerGluing.isConnectedSkew_component hD'.1.interior C.2)).1 he
  rw [CornerGluing.cellSchur_eq_gluing G hG'.1, CornerGluing.cellSchur_eq_gluing,
    MarkedInner.toCorner_compose] at hg
  exact hg

/-- The actual child span loses at least two full periods. -/
theorem Chart.IsProperLegal.child_span_descent {χ : Chart} (hχ : χ.IsProperLegal) {C : Diagram}
    (hC : C ∈ edgeComponents (CornerGluing.diagramInterior χ.D)) :
    (span (χ.ω.compose C) : ℤ) ≤ (span χ.parent : ℤ) - 2 * χ.period := by
  have he := hχ.2.2.2.toCorner.child_span_descent hχ.1 hχ.2.1 hC
  rw [MarkedInner.toCorner_compose, MarkedInner.toCorner_compose] at he
  exact he

end GluingCore
