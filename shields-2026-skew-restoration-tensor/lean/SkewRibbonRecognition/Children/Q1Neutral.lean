-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/Q1Neutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/Q1Neutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/Q1Neutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplArrNuGeneral
import SkewRibbonRecognition.Cofaces.SqSpecialize

/-!
# The moved coefficients of the neutral letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the entry sequences of the
specialization to the neutral letters of the enlarged chart field are the moved coefficients
`[z^n] bigTwist x` (`n < M`).

* `nuMap_repPoly`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

variable {L : LandingData} (s : ℕ)

/-- **`ν(repPoly x n) = [z^n] bigTwist x` below the top letter.** -/
theorem nuMap_repPoly (t : CoordField (BigCoords L)) (x : CoordField (FineCoords L)) (n : ℕ)
    (hn : n < L.M) :
    nuMap s t (repPoly L s x n) = PowerSeries.coeff n (bigTwist L s x) := by
  obtain ⟨P, hP, hPe, hνP⟩ := coeff_bigTwist_eq_spec s x (nuMap s t) (nuMap_C s t) n hn.le
    (fun ℓ hℓ => by
      rw [nuMap_X, Function.update_of_ne (by omega), hL_pos s ℓ ℓ.pos (by omega)]
      )
  obtain ⟨hP', hPe'⟩ := repPoly_spec s x n
  have : repPoly L s x n = P := returnedLetters_independent (hPe'.trans hPe.symm)
  rw [this]; exact hνP

end SkewRibbonRecognition
