-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/NormalBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/NormalBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/NormalBridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CornerBridge
import SkewRibbonPeriod.Aligned.FreshPrimitive
import CornerGluing.NormalizationBridge

/-!
# The three normalizers in the two libraries

Supports `app:aligned` in `shields-2026-skew-ribbon-period.tex`, "Application to the original
aligned comparison" (`app:cell-cut`): the mark, hatted-mark and hatted-middle factors `A, B, C` of
a legal mark are the same functions whether read from the covariance library (`normalizerRow`,
`normalizerColumn`, `normalizerDiagonal`, whose product is `±ξ`) or from the corner-transport
library (`normalA`, `normalB`, `normalC`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

theorem hatMarkFin_toGluing (η : MarkedInner) :
    GluingCore.Plan.hatMarkFin (toCornerMark η).toGluing = SkewGluing.Plan.hatMarkFin η := rfl

theorem hatMiddleFin_toGluing (η : MarkedInner) :
    GluingCore.Plan.hatMiddleFin (toCornerMark η).toGluing = SkewGluing.Plan.hatMiddleFin η := rfl

theorem gluingCellSchur_eq {D : Diagram} (hD : IsSkew D) :
    GluingCore.cellSchur D = SkewGluing.cellSchur D := by
  rw [skewCellSchur_eq_corner hD]
  exact (CornerGluing.cellSchur_eq_gluing D hD).symm

theorem normalizerColumn_eq {η : MarkedInner} (hη : η.IsLegal) :
    normalizerColumn η = (toCornerMark η).normalB (toCornerMark_isLegal hη) := by
  rw [(toCornerMark_isLegal hη).normalB_eq_gluing, hatMarkFin_toGluing, normalizerColumn]
  by_cases hW : η.W.Nonempty
  · have hs := (toCornerMark_isLegal hη).isSkew_hatMarkWindow hW
    rw [← (toCornerMark_isLegal hη).hatMarkFin_eq, hatMarkFin_toGluing] at hs
    exact (gluingCellSchur_eq hs).symm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hW
    have : SkewGluing.Plan.hatMarkFin η = ∅ := by
      simp [SkewGluing.Plan.hatMarkFin, he]
    rw [this]
    simp [GluingCore.cellSchur, SkewGluing.cellSchur, edgeComponents, GluingCore.edgeComponents]

theorem normalizerDiagonal_eq {η : MarkedInner} (hη : η.IsLegal) :
    normalizerDiagonal η = (toCornerMark η).normalC (toCornerMark_isLegal hη) := by
  rw [(toCornerMark_isLegal hη).normalC_eq_gluing, hatMiddleFin_toGluing, normalizerDiagonal]
  have hs : IsSkew (SkewGluing.Plan.hatMiddleFin η) := by
    rw [← hatMiddleFin_toGluing, CornerGluing.MarkedInner.hatMiddleFin_eq]
    by_cases hW : η.W.Nonempty
    · exact ((toCornerMark_isLegal hη).middle_connected hW).1.interior
    · have he := Finset.not_nonempty_iff_eq_empty.mp hW
      have hm : (toCornerMark η).middle = η.E := by
        simp [CornerGluing.MarkedInner.middle, CornerGluing.MarkedInner.upper,
          CornerGluing.translate, toCornerMark, he]
      rw [hm]; exact CornerGluing.IsSkew.interior hη.1.1.1
  exact (gluingCellSchur_eq hs).symm

theorem normalizerRow_eq {η : MarkedInner} (hη : η.IsLegal) :
    normalizerRow η = (toCornerMark η).normalA (toCornerMark_isLegal hη) := by
  rw [(toCornerMark_isLegal hη).normalA_eq_gluing, normalizerRow]
  exact (gluingCellSchur_eq hη.isSkew_W).symm

end SkewRibbonPeriod
