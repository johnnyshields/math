-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplRecognitionMatched.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplRecognitionMatched.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplRecognitionMatched.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRecognitionResiduals
import SkewRibbonRecognition.Children.SplMixedMatrixPowersAtlas

/-!
# The headline with the mixed matrix-powers step discharged

`MixedPrivateChildrenA` is `MixedPrivateChildrenHT` together with `MixedMatrixPowersPrivate`
(`mixedPrivateChildrenA_of_halfTurn_private`), and the latter is proved once the landing carries
the matched upper pair (`mixedMatrixPowersPrivateM`).  `recognition_combined_curLM` therefore
replaces the hypothesis `hMCA` of `recognition_combined_curL` by `MixedPrivateChildrenHT` and the
statement `MatchedBranch` that every branch landing carries `MatchedUpper L`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **Warning: false for landings whose outers are translated apart (`not_matchedUpper_of_sw_ne`);
superseded by `MatchedBranchN` (`Children/SplMatchedNormalized.lean`).**  Every landing of a branch
context carries the matched upper pair of `rt:preprocessing`. -/
def MatchedBranch : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : Comparison.LandingData), BranchCtx n F H χ ψ L →
    MatchedUpper L

theorem mixedPrivateChildrenA_of_matched (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranch) :
    MixedPrivateChildrenA :=
  mixedPrivateChildrenA_of_halfTurn_private hHT
    (fun n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv =>
      mixedMatrixPowersPrivateM n F H χ ψ L s t j k hb (hMU n F H χ ψ L hb) hc hw hact hph hjk
        hAct hpriv)

/-- **Warning: its hypothesis `MatchedBranch` is false for translated landings; superseded by
`recognition_combined_curLN`.** -/
theorem recognition_combined_curLM (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (R : RecognitionResiduals)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranch) :
    Recognition :=
  recognition_combined_curL hΨ hAW hTP hH R hM hPS hMFA (mixedPrivateChildrenA_of_matched hHT hMU)

end SkewRibbonRecognition
