-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet
import SkewRibbonRecognition.Completion.BranchInputs

/-!
# The landing-to-chart bridge for the returned row value

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:row-value`, as a statement about the actual chart of a landing.

The chart of a landing `L` at the phases `(s, t)` is `landingBaseP`, `landingBaseG` over the rational
coordinate field `CoordField (LandingCoords L)`, with the returned coordinates `R_m` present in the
numerator and the waves at zero; its alphabet is `landingBaseAlphabet`.  The native lists are
`B₀ = landingRows` and `C₀ = landingColsOrd t`, listed increasingly by `listOf`, and `G'` is the
coefficient function of `landingBaseG`.  `landingRowValue` is `RowValue` on exactly these objects.

* `landingRowValue`: `ph:row-value` at a landing.
* `LandingRowValue`: `ph:row-value` at every landing of the narrow domain, in the positive ordinary
  principal range with the pinches `s > w`, `t < δ`.
* `landingRowValue_zero`: the `n = 0` coefficient, the returned low equation
  `L_β(0) = -G'_{δ+t-τ r}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:row-value` at a landing.**  The row record `T = L_β` of the actual chart at the native
row `β = s - δ + τ r`, `τ = [s < δ]`, has `T_n = -G'_{(n - τ) r + δ + t}` for
`0 ≤ n ≤ M - 1 + τ`, with `B₀`, `C₀`, `G'` the native lists and the denominator of the landing
chart. -/
def landingRowValue (L : LandingData) (s t : ℕ) : Prop :=
  RowValue (landingBaseAlphabet L s t) L.μ.period.toNat L.M s t L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsOrd L t) (landingRows L).card)
    (fun n => (landingBaseG L s t).coeff n)

/-- **`ph:row-value` at every landing** of the narrow domain, positive ordinary case (a) with the
phases `(s, t)`, `δ > 0` and the pinches `s > w`, `t < δ`. -/
def LandingRowValue : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℕ),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases (s : ℤ) (t : ℤ) → 0 < L.δ → (L.w : ℤ) < s → (t : ℤ) < L.δ →
    landingRowValue L s t

/-- The `n = 0` coefficient of `ph:row-value`. -/
theorem landingRowValue_zero {L : LandingData} {s t : ℕ} (h : landingRowValue L s t) :
    PowerSeries.coeff 0 (rowRecordAt (landingBaseAlphabet L s t) L.μ.period.toNat s
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card)
        ((s : ℤ) - L.δ + (if (s : ℤ) < L.δ then 1 else 0) * L.μ.period.toNat)) =
      -(if 0 ≤ (((0 : ℕ) : ℤ) - (if (s : ℤ) < L.δ then 1 else 0)) * L.μ.period.toNat + L.δ + t then
        (landingBaseG L s t).coeff
          (Int.toNat ((((0 : ℕ) : ℤ) - (if (s : ℤ) < L.δ then 1 else 0)) * L.μ.period.toNat
            + L.δ + t)) else 0) := by
  have := h 0 (Nat.zero_le _)
  simpa using this

end SkewRibbonRecognition
