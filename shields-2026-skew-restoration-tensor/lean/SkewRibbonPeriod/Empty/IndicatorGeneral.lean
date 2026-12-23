-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/IndicatorGeneral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/IndicatorGeneral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/IndicatorGeneral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.ClassTopSeam

/-!
# Equal class indicators of two Schur-equal diagrams, outside any frame

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant" and `lem:one-coincident-entry`):
"The two parents have the same" `W_L(x; q)` "... Exactly the cut sets contained in the class-`f`
positions survive.  The result is the entire canonical polynomial of their actual indicator
ribbon.  Equal canonical functions have the same positive Schur associate."

`classCuts_ribQ_of_top`: two Schur-equal diagrams with `𝒫(g, u)`, span `L g + u` and one span-`u`
component on every internal band have class positions with one canonical ribbon polynomial, for
every class.  The analytic input is the seam form of one diagram, `TopSeamForm`; no chart, no outer
and no frame of the reader is assumed, so the statement applies before the coincident-side outer is
known to be a line.  `classSeamPorts_of_top` and `classSeamEquality_of_ports` are its instances on
the coincident source and its counterpart.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial Finset

/-- **Equal class indicators of two Schur-equal diagrams** from the seam form of one diagram. -/
theorem classCuts_ribQ_of_top (hTop : TopSeamForm) {S T : Diagram} {g u L : ℕ}
    (hs : cellSchur S = cellSchur T) (hS : HasPHeights S g u) (hT : HasPHeights T g u)
    (hu : 2 ≤ u) (hL : 0 < L) (hspS : span S = L * g + u)
    (h1 : ∀ i, 0 < i → i < L → ∃ C, bandComponents S g u i = {C} ∧ span C = u)
    (h1' : ∀ i, 0 < i → i < L → ∃ C, bandComponents T g u i = {C} ∧ span C = u) (φ : Lambda) :
    ribQ (classCuts S g u L φ) L = ribQ (classCuts T g u L φ) L := by
  have hspT : span T = L * g + u := by rw [← span_eq_of_cellSchur_eq hS.1 hT.1 hs, hspS]
  obtain ⟨Φ, q, hΦ, hq, hE⟩ := hTop S g u L hS hu hL hspS h1
  obtain ⟨Φ', q', -, hq', hE'⟩ := hTop T g u L hT hu hL hspT h1'
  have heq := seamSum_eq_of_forms (Φ' := Φ') hΦ (by rw [← hE, ← hE', hs])
  exact ribQ_classCuts_eq_of_ports hS.1.1 hT.1.1 hu h1 h1' q q' hq hq' heq φ

end SkewRibbonPeriod
