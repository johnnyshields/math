-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplRowValueMin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplRowValueMin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplRowValueMin.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplGpos
import SkewRibbonRecognition.Comparison.SplRowValueInputs

/-!
# The reduced row-value inputs

`RowValueInputsMin L` keeps only the fields of `RowValueInputs L` not derived from the landing:
the cutoff equations `hCut`, the pin-dependent `PurePGCutoffInput` field `hPG`, the nonvanishing
`hJ2` of the cutoff-two current, and the baseline identity `hBase`.  The adjacent prefix
identity `hAdj` and `J_1 = 0` come from the duplicate relations (`landing_adjacentPrefix`,
`landing_jacobi_one`) and the position condition `hGpos` from the span bound (`landing_hGpos`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSRVM {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- The row-value inputs not derived from the landing. -/
structure RowValueInputsMin (L : LandingData) : Prop where
  hCut : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
    CutoffEq L L.μ.width 0 L.μ.period.toNat (natRows L) (natCols L 0) L.w 0 a o
  hPG : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
    PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
      (fun o => fineMap L (partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ)))))
      (fun o => fineMap L (partialField (inFine L o)
        (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o
  hJ2 : jacobiForm (landingArray L L.μ.width)
    (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M 2 ≠ 0
  hBase : BaselineJ (landingArray L L.μ.width) (landingR L)
    (landingRecord L L.μ.width 0 L.μ.period.toNat (natRows L) (natCols L 0) L.w) L.M 0

/-- **`RowValueInputs` from the reduced inputs.** -/
def RowValueInputsMin.toInputs {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) (I : RowValueInputsMin L) :
    RowValueInputs L where
  hGpos := landing_hGpos hc hW hph hwv
  hCut := I.hCut
  hPG := I.hPG
  hAdj := fun a ha1 haM => landing_adjacentPrefix L.μ.width a ha1 (by
    have : 3 ≤ L.M := L.span_ge
    omega)
  hJ1 := landing_jacobi_one L.μ.width
  hJ2 := I.hJ2
  hBase := I.hBase

end SkewRibbonRecognition
