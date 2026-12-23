-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/CompositionBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/CompositionBridge.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/CompositionBridge.lean (dependency closure of the cell admission)
import CornerGluing.ModifiedGenerators
import SkewMarkedFactor.ModifiedMap
import SkewRibbonPeriod.Aligned.NormalBridge

/-!
# Composition-map bridge

The modified composition map is unchanged when a legal mark is read in the corner library.

Supports `shields-2026-skew-period-comparison.tex` (`eq:modified-map`).

Sorry-free.
-/

namespace SkewPeriodComparison

open SkewRibbonPeriod (toCornerMark toCornerMark_isLegal toCornerMark_compose
  normalizerRow_eq skewCellSchur_eq_corner)

private theorem skewOf_single_eq_horizontalRow (j : ℕ) :
    SkewGluing.skewOf [j] [] = CornerGluing.horizontalRow j := by
  simp [SkewGluing.skewOf, CornerGluing.horizontalRow, Finset.range_one]

/-- Both modified composition maps give the same images of the complete homogeneous generators. -/
theorem compositionMap_eq_modified {η : SkewGluing.MarkedInner} (hη : η.IsLegal) :
    SkewMarkedFactor.compositionMap η =
      (toCornerMark η).modifiedCompositionMap (toCornerMark_isLegal hη) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [SkewMarkedFactor.compositionMap_X, CornerGluing.MarkedInner.modifiedCompositionMap,
    MvPolynomial.bind₁_X_right, SkewMarkedFactor.modifiedGen,
    CornerGluing.MarkedInner.modifiedGenerator, normalizerRow_eq hη, SkewMarkedFactor.rowComposite,
    skewOf_single_eq_horizontalRow, ← toCornerMark_compose, CornerGluing.MarkedInner.rowSchur]
  exact congrArg (_ * ·) (skewCellSchur_eq_corner
    ((toCornerMark_isLegal hη).isConnectedSkew_compose_horizontalRow_all j.pos).1)

end SkewPeriodComparison
