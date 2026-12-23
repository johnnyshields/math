-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/AlignedAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/AlignedAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/AlignedAssembly.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.DistinctRealization
import SkewRibbonPeriod.Aligned.CellOnlyRealization
import SkewRibbonPeriod.Aligned.CellCurrents
import SkewRibbonPeriod.Aligned.DistinctLeadingProof
import SkewRibbonPeriod.Aligned.NoncellComposite
import SkewRibbonPeriod.Aligned.Conormal.LastBand
import SkewRibbonPeriod.Aligned.Conormal.WholeCap
import SkewRibbonPeriod.Aligned.Conormal.CapBridge
import SkewRibbonPeriod.Aligned.CappedCore

/-!
# Assembly of the aligned reconstruction

Formalizes `prop:aligned-reconstruction` in `shields-2026-skew-ribbon-period.tex`
(`sec:reduction`, `app:aligned`, `app:cell-cut`) from `prop:noncell-realization`
(`NoncellRealization`, its fine composite `NoncellComposite`, or the core lift
`NoncellCoreLift` of `eq:capped-core-quotient`).  `lem:distinct-leading` is
`distinct_leading`, the current identities are `cellOnly_currents`, and `thm:cell-cut` is
`thm_cell_cut_full_int`.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **`prop:aligned-reconstruction`**, from the open inputs. -/
theorem aligned_reconstruction_of (hDL : DistinctLeading) (hN : NoncellRealization)
    (hcur : CellOnlyCurrents) :
    AlignedReconstruction :=
  aligned_reconstruction (distinct_realization_of_leading hDL) hN
    (cellOnly_realization_of hcur)

/-- **`prop:aligned-reconstruction`**, with `lem:distinct-leading` and the current identities
discharged. -/
theorem aligned_reconstruction_of' (hN : NoncellRealization) :
    AlignedReconstruction :=
  aligned_reconstruction_of distinct_leading hN cellOnly_currents

/-- **`prop:aligned-reconstruction`**, with the noncell branch reduced to its fine composite. -/
theorem aligned_reconstruction_of_composite (hNC : NoncellComposite) :
    AlignedReconstruction :=
  aligned_reconstruction_of' (noncell_realization_of_composite hNC)

/-- **`prop:aligned-reconstruction`**, with `eq:capped-core-quotient` discharged: the one open input
is the core lift of the noncell branch. -/
theorem aligned_reconstruction_of_lift (h : NoncellCoreLift) : AlignedReconstruction :=
  aligned_reconstruction_of_composite (noncell_composite_of_lift h)

end SkewRibbonPeriod
