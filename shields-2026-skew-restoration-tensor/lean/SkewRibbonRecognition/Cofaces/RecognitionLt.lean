-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RecognitionLt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RecognitionLt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RecognitionLt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLinkLt
import SkewRibbonRecognition.Cofaces.MixedColumnLinkFinal

/-!
# The recognition from the minimal response identities

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`: the three zero readers
from `LandingFirstResponseIdentitiesLt`, the response identities without the mixed column link
(`mixedColumnLink_of_interfaces`, from the proved `cofaceDecomp` and `cohMixedPointMarkOnly`) and
with the ordinary link at targets below `r`.

* `emptyZeroReadersCoreLt_of`, `mixedZeroReadersCoreLt_of`, `recognition_of_remaining_Lt'`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem emptyZeroReadersCoreLt_of (h : LandingFirstResponseIdentitiesLt) :
    EmptyZeroReadersCore := by
  intro n F H χ ψ L hc hW hact
  have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
  have hph' : L.μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  refine h.emptyLink n F H χ ψ L hc hW ?_
  intro σ i
  refine outsideConstant_of_zero_ordinary (h.emptyShape n F H χ ψ L hc hW σ) ?_ i
  intro j k
  by_contra hne
  apply hact
  refine ⟨0, 0, hph', ?_⟩
  rw [if_neg (not_isMixed_of_case_a_lt hca)]
  exact ⟨σ, j, k, hne⟩


theorem mixedZeroReadersCoreLt_of (h : LandingFirstResponseIdentitiesLt) :
    MixedZeroReadersCore := by
  intro n F H χ ψ L hc hcd hw hact
  have hWne : L.μ.W.Nonempty := by
    by_contra hne
    have hW : L.μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    rw [hcd] at h1; exact absurd h1 (by decide)
  obtain ⟨s, t, hph⟩ := (show L.μ.IsLegalNonempty from ⟨L.legal, hWne⟩).exists_phases
  have hph' : L.μ.HasPhases s t := Or.inr ⟨hWne, hph⟩
  obtain ⟨σ, hσ⟩ := exists_contact_column hcd hph'
  have hsh := h.mixedShape n F H χ ψ L hc hcd hw s t hph σ hσ
  have hz : ∀ j k : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr j) (.inr k)
        = 0 := by
    intro j k
    by_contra hne
    apply hact
    refine ⟨s, t, hph', ?_⟩
    rw [if_pos (show L.μ.case.IsMixed from Or.inr hcd)]
    exact ⟨σ, hσ, j, k, hne⟩
  refine ⟨s, t, hph, ⟨CoordField (LandingCoords L), inferInstance,
    ellResp (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ,
    landing_base_hsupp_lists hcd hph' hσ, hsh.1⟩, ?_⟩
  intro i hi hv h1 h2
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hiN : i < (span L.μ.E : ℤ) := by omega
  have hmem : i ∈ availableCols L.μ.E L.μ.width := by
    unfold availableCols
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hv, hiN⟩, hi⟩
  exact (mixedColumnLink_of_interfaces cofaceDecomp cohMixedPointMarkOnly) n F H χ ψ L hc hcd hw s t hph σ hσ ⟨i, hmem⟩ h1 h2
    (outsideConstant_of_zero_mixedG hsh hz ⟨i, hmem⟩)


/-- **`thm:recognition`** from the minimal response identities and eleven further inputs. -/
theorem recognition_of_remaining_Lt' (hI : LandingFirstResponseIdentitiesLt)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_remaining_Lt (ordinaryZeroReadersCoreLt_of hI) (emptyZeroReadersCoreLt_of hI) hOF
    hS hM hO hEF hEA hSA hPS hSR (mixedZeroReadersCoreLt_of hI) hMF hMC

end SkewRibbonRecognition
