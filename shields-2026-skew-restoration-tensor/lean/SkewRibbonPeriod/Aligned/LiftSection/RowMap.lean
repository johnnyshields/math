-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/RowMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/RowMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/RowMap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.Reduction
import SkewRibbonPeriod.Faithful.Faithful

/-!
# The fine row map at an empty mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:phi`).

For a mark with `W = ∅` the window normalizer `A = s_W` is `1`, so the fine row map `Φ_η` sends
the generator `h_j` to the Schur function of the row probe `Row_j ∘_η U`, the composite of the
one-row outer of `j` cells.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The window normalizer of an empty window is one. -/
theorem normalizerRow_of_empty {η : MarkedInner} (hW : η.W = ∅) : normalizerRow η = 1 := by
  unfold normalizerRow
  rw [hW]
  exact cellSchur_empty

/-- **`eq:phi` at an empty mark.**  `Φ_η(h_j) = s_{Row_j ∘_η U}`. -/
theorem compositionMap_X_of_empty {η : MarkedInner} (hW : η.W = ∅) (j : ℕ+) :
    compositionMap η (X j) = cellSchur (η.compose (rowCells 0 ((j : ℕ) : ℤ))) := by
  rw [compositionMap_X, modifiedGen, normalizerRow_of_empty hW, one_pow, one_mul,
    rowComposite_eq_rowCells]

end SkewRibbonPeriod
