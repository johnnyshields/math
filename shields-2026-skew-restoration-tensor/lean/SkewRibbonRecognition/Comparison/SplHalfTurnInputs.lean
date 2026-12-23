-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplHalfTurnInputs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplHalfTurnInputs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplHalfTurnInputs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueMin
import SkewRibbonRecognition.Comparison.SplD0
import SkewRibbonRecognition.Completion.LandingBranchFromFailure
import SkewRibbonRecognition.Completion.LineDeckHalfCut
import SkewRibbonRecognition.Comparison.LandingStageC4Final
import SkewRibbonRecognition.Comparison.LandingStageC5Half
import SkewRibbonRecognition.Comparison.LandingStageC6Assembly
import SkewRibbonRecognition.Comparison.ClippedWaveWiring

/-!
# The row-value inputs in the half-turn branch

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  In a branch context where
the prescribed fiber fails (`currentEq_of_branch`) and the landing is a half-turn pair, three of
the four remaining fields of `RowValueInputsMin` are derived: the cutoff equations `hCut`
(`landing_cutoff_numerator_halfTurn`, `landing_cutoff_denominator_halfTurn`), the baseline
identity `hBase` (`landing_baseline_J_of_halfTurn`) and `J_2 ≠ 0` (`landingFirstSplice_of_halfTurn`
with `landing_J2_ne_zero_of_firstSplice`), all at the produced `baselineHyp_of_branch` with
`β = baseBeta`, `τ = baseTau`, which at the contacts `(v, 0)` are `w` and `0`.  Only `hPG`
remains (`rowValueInputsMin_of_halfTurn`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSHT {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}

theorem baseTau_endpoint (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) :
    baseTau L L.μ.width = 0 := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  unfold baseTau
  rw [if_neg]
  unfold LandingData.δ; omega

theorem baseBeta_endpoint (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .a) :
    baseBeta L L.μ.width = L.w := by
  unfold baseBeta
  rw [baseTau_endpoint hph hW hc]
  unfold LandingData.δ
  simp

set_option maxHeartbeats 1600000 in
/-- **`RowValueInputsMin` in the half-turn branch**: only `hPG` remains. -/
theorem rowValueInputsMin_of_halfTurn (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width) (hHT : HalfTurnPair L)
    (hPG : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
        (fun o => fineMap L (partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ)))))
        (fun o => fineMap L (partialField (inFine L o)
          (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o) :
    RowValueInputsMin L := by
  classical
  have hph' : L.μ.HasPhases ((L.μ.width : ℕ) : ℤ) (((0 : ℕ)) : ℤ) := Or.inr ⟨hW, hph⟩
  have hδ : 0 < L.δ := by unfold LandingData.δ; omega
  have Hb := baselineHyp_of_current hb hcurE hc hph' hδ
  have hτ := baseTau_le_one L L.μ.width
  have ht := baseTau_endpoint hph hW hc
  have hbe := baseBeta_endpoint hph hW hc
  refine ⟨?_, hPG, ?_, ?_⟩
  · intro o a ha1 haM
    have key : ∀ o : OutIn L, a ≤ L.M → 1 ≤ a →
        CutoffEq L L.μ.width 0 L.μ.period.toNat (natRows L) (natCols L 0) (baseBeta L L.μ.width)
          (baseTau L L.μ.width) a o := by
      intro o haM ha1
      rcases o with p | g
      · exact landing_cutoff_numerator_halfTurn Hb hHT hτ p a ha1 haM
      · exact landing_cutoff_denominator_halfTurn Hb hHT hτ g a haM
    have := key o (by omega) ha1
    rwa [ht, hbe] at this
  · obtain ⟨μ, hμ⟩ := landingFirstSplice_of_halfTurn L hHT
    exact landing_J2_ne_zero_of_firstSplice L.μ.width μ hμ
  · have := landing_baseline_J_of_halfTurn Hb hHT hτ
    rwa [ht, hbe] at this

set_option maxHeartbeats 1600000 in
/-- **`RowValueInputsMin` in the other branch**, from the rotation data of the recognition chain:
`RotSameData` and `WaveTransportsRot` at the produced baseline data, and the non-half cell
splice `LandingNonHalfSplice`.  `hCut` is `cutoffEquations_of_baselineJ_rot`, `hBase` is
`landing_baseline_J_of_rotSame`, and `J_2 ≠ 0` is `landing_J2_ne_zero_of_firstSplice` at
`landingFirstSplice_general`. -/
theorem rowValueInputsMin_of_rot (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) {Q : ℕ}
    (D : RotSameData L L.μ.width 0 L.μ.period.toNat L.μ.width (natRows L) (natCols L 0) Q
      L.w 0)
    (T : WaveTransportsRot L L.μ.width 0 L.μ.period.toNat L.μ.width (natRows L) (natCols L 0) Q L.w)
    (hP : LandingNonHalfSplice)
    (hPG : ∀ o : OutIn L, ∀ a, 1 ≤ a → a ≤ L.M - 1 →
      PurePGCutoffInput L L.μ.width 0 (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ))
        (fun o => fineMap L (partialField (inFine L o) (fineGz L 0 (L.δ + (0 : ℕ)))))
        (fun o => fineMap L (partialField (inFine L o)
          (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o) :
    RowValueInputsMin L := by
  refine ⟨fun o a ha1 haM => cutoffEquations_of_baselineJ_rot L D (by norm_num) T a ha1
    (by omega) o, hPG, ?_, landing_baseline_J_of_rotSame L D (by norm_num)⟩
  obtain ⟨μ, hμ⟩ := landingFirstSplice_general hP L
  exact landing_J2_ne_zero_of_firstSplice L.μ.width μ hμ

end SkewRibbonRecognition
