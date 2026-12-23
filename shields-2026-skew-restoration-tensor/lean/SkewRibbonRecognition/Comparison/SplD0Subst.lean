-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplD0Subst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplD0Subst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplD0Subst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplHalfTurnInputs

/-!
# `hPG` with `d_0 = 0`

`landing_d0_zero` makes the vector `d_0` of `PurePGCutoffInput` zero.  `PurePGCutoffInput1` is
`PurePGCutoffInput` at `d_0 = 0` and `d_1 = fineMap ∂G'_{r+δ}`, and `purePG_of_one` gives the
original field from it, so `hPG` involves only the `d_1` part (the intercept pin).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSD0S {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- `PurePGCutoffInput` with `d_0 = 0`. -/
def PurePGCutoffInput1 (L : LandingData) (o : OutIn L) (a : ℕ) : Prop :=
  PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
    (fun _ => 0)
    (fun o => fineMap L (partialField (inFine L o)
      (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o

/-- **`hPG` from the `d_1` part alone.** -/
theorem purePG_of_one (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (o : OutIn L) (a : ℕ)
    (h : PurePGCutoffInput1 L o a) :
    PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
      (fun o => fineMap L (partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ)))))
      (fun o => fineMap L (partialField (inFine L o)
        (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o := by
  have e : (fun o : OutIn L => fineMap L (partialField (inFine L o)
      (fineGz L 0 (L.δ + (0 : ℕ))))) = fun _ => 0 := by
    funext o
    rw [landing_d0_zero hc hW hph o, map_zero]
  rw [e]
  exact h

end SkewRibbonRecognition
