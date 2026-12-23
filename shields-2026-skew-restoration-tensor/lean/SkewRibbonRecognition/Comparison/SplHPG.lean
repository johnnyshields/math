-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplHPG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplHPG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplHPG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplD0Subst
import SkewRibbonRecognition.Cofaces.OrdPinWire2

/-!
# `hPG` wired into the row-value inputs

`purePGCutoffInput1_of_landing` (the constants of the whole response at the orders `n ≥ 2` are
`d_1 R_{n-1}` termwise) gives `PurePGCutoffInput1`, hence the `hPG` field
(`purePG_of_one`).  In the half-turn branch, `RowValueInputsMin` is then fully discharged from the
branch context, the first grade, the wave currents, the pure `PG` blocks (`rowValueInputsMin_of_landing_halfTurn`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

/-- **`RowValueInputsMin` in the half-turn branch**, with `hPG` from the constants of the whole
response. -/
theorem rowValueInputsMin_of_landing_halfTurn (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) (hHT : HalfTurnPair L)
    (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L L.μ.width 0 μ)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA 0 L.μ.period.toNat L.μ.width L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L 0) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA 0 L.μ.period.toNat L.μ.width L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L 0) (landingRows L).card) (.inr g) (.inr g') = 0) :
    RowValueInputsMin L := by
  have hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ) := Or.inr ⟨hW, hph⟩
  exact rowValueInputsMin_of_halfTurn hb hcurE hc hW hph hwv hHT fun o a _ _ =>
    purePG_of_one hc hW hph o a
      (purePGCutoffInput1_of_landing (originalMark_of_branch hb) hc hph' hwv μ hμ hfirst hcur
        hPP hGG o a)

end SkewRibbonRecognition
