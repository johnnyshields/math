-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedColumnLinkFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedColumnLinkRewire
import SkewRibbonRecognition.Cofaces.CofaceDecompProof
import SkewRibbonRecognition.Cofaces.CohMixedPointMarkOnlyProof
import SkewRibbonRecognition.Completion.AssemblyProved

/-!
# The response identities without the column hypothesis

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`: the mixed column link is
no longer a field of the response identities.  `LandingFirstResponseIdentities'` is
`LandingFirstResponseIdentities` without `mixedColumn`; the link follows from `CofaceDecomp`,
proved in `cofaceDecomp`, and `CohMixedPointMarkOnly`.

* `mixedColumnLink_of_markOnly`: `MixedColumnLink` from `CohMixedPointMarkOnly`.
* `LandingFirstResponseIdentities'`, `LandingFirstResponseIdentities'.toFull`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- **`ph:zero-matrix`: the mixed column link, proved.** -/
theorem mixedColumnLink_proved : MixedColumnLink :=
  mixedColumnLink_of_interfaces cofaceDecomp cohMixedPointMarkOnly

/-- **The mixed column link from the mark-only coherent point.** -/
theorem mixedColumnLink_of_markOnly (hMO : CohMixedPointMarkOnly) : MixedColumnLink :=
  mixedColumnLink_of_interfaces cofaceDecomp hMO

/-- The response identities at a landing, without the mixed column link. -/
structure LandingFirstResponseIdentities' : Prop where
  ordinaryShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, OrdinaryShape L s.toNat t.toNat σ
  emptyShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ → ∀ σ, OrdinaryShape L 0 0 σ
  mixedShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ
  ordinaryLink : OrdinaryLink
  emptyLink : EmptyLink

/-- The full identities, from the reduced ones and the mark-only coherent point. -/
def LandingFirstResponseIdentities'.toFull (h : LandingFirstResponseIdentities')
    (hMO : CohMixedPointMarkOnly) : LandingFirstResponseIdentities :=
  { ordinaryShape := h.ordinaryShape
    emptyShape := h.emptyShape
    mixedShape := h.mixedShape
    mixedColumn := mixedColumnLink_of_markOnly hMO
    ordinaryLink := h.ordinaryLink
    emptyLink := h.emptyLink }

/-- The full identities from the reduced ones, with the column link proved. -/
def LandingFirstResponseIdentities'.full (h : LandingFirstResponseIdentities') :
    LandingFirstResponseIdentities :=
  { h.toFull cohMixedPointMarkOnly with }

theorem ordinaryZeroReadersCore_of' (h : LandingFirstResponseIdentities') :
    OrdinaryZeroReadersCore := ordinaryZeroReadersCore_of h.full

theorem emptyZeroReadersCore_of' (h : LandingFirstResponseIdentities') :
    EmptyZeroReadersCore := emptyZeroReadersCore_of h.full

/-- **`ph:mixed-native`, `ph:zero-matrix`**, with no column hypothesis. -/
theorem mixedZeroReadersCore_of_proved (h : LandingFirstResponseIdentities') :
    MixedZeroReadersCore := mixedZeroReadersCore_of h.full

/-- **`thm:recognition`**, from the response identities without the column link. -/
theorem recognition_of_identities' (hI : LandingFirstResponseIdentities')
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_identities hI.full hOF hS hM hO hEF hEA hSA hPS hSR hMF hMC

end SkewRibbonRecognition
