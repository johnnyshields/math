-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RecognitionLtFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RecognitionLtFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RecognitionLtFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RecognitionLt
import SkewRibbonRecognition.Cofaces.OrdinaryLinkLtProved

/-!
# `thm:recognition` without the ordinary link

The ordinary link of `OrdinaryLinkLt` is proved (`ordinaryLinkLt_proved`), so the response
identities at a landing reduce to the three shapes and the empty link.

* `LandingFirstResponseIdentitiesLt'`, `recognition_of_remaining_Lt''`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The response identities at a landing, without the ordinary link. -/
structure LandingFirstResponseIdentitiesLt' : Prop where
  ordinaryShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, OrdinaryShape L s.toNat t.toNat σ
  emptyShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ → ∀ σ, OrdinaryShape L 0 0 σ
  mixedShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ
  emptyLink : EmptyLink

/-- The response identities with the ordinary link supplied. -/
theorem LandingFirstResponseIdentitiesLt'.toLt (h : LandingFirstResponseIdentitiesLt') :
    LandingFirstResponseIdentitiesLt :=
  ⟨h.ordinaryShape, h.emptyShape, h.mixedShape, ordinaryLinkLt_proved, h.emptyLink⟩

/-- **`thm:recognition`** from the three shapes, the empty link and ten further inputs. -/
theorem recognition_of_remaining_Lt'' (hI : LandingFirstResponseIdentitiesLt')
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_remaining_Lt' hI.toLt hOF hS hM hO hEF hEA hSA hPS hSR hMF hMC

end SkewRibbonRecognition
