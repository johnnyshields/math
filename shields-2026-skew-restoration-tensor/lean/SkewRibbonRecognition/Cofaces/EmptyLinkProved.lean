-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/EmptyLinkProved.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/EmptyLinkProved.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/EmptyLinkProved.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RecognitionLtFinal
import SkewRibbonRecognition.Cofaces.OrdinaryPrivateColH
import SkewRibbonRecognition.Cofaces.EmptyLandingRows

/-!
# The empty link

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:empty-chart`: at an
empty finer (`v = s = t = 0`, `N_J = r`) every target of the readers lies in `(0, r)`, so both
readers are the private-row and private-column readers at the mark-only clock point
(`ordinary_private_row_absentH`, `ordinary_private_col_presentH`).  When the finer has no native
rows there is no index `σ` and the readers are vacuous: `r` is then the only row and `0` the only
column below `r`.

* `emptyLink_proved`, `LandingFirstResponseIdentitiesLt''`, `recognition_of_remaining_Lt'''`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The empty link.** -/
theorem emptyLink_proved : EmptyLink := by
  classical
  intro n F H χ ψ L hctx hW hOC
  have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hph : L.μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
  have hv0 : (L.μ.width : ℤ) = 0 := by
    have := emptyWidth hW
    rw [this]; rfl
  have hspan := emptySpan hca hW
  obtain ⟨hBi, hCi, hBB, hCC⟩ := landing_listingsE hca hW
  have hclk := ordClockPointH hca hph
  refine ⟨fun i hvi hiN hd1 hd2 hiX hbX => ?_, fun j hjY hvj hjN hjne hd0 hdr => ?_⟩
  · obtain ⟨β, -, -⟩ := Finset.mem_image.mp ((hBB _).2 ⟨hbX, hd1, by omega⟩)
    have hmem : i ∈ availableRows L.μ.E L.μ.width :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hvi, hiN⟩, hiX⟩
    exact ordinary_private_row_absentH hca hph hclk β ⟨i, hmem⟩ (by show (L.μ.width : ℤ) < i - L.δ; omega)
      (by show i - L.δ < L.μ.period; omega)
      (hOC β (.inl ⟨i, hmem⟩)) hbX
  · by_cases hz : j - L.δ = 0
    · rw [hz]; exact zero_mem_betaY _
    have hmem : j ∈ availableCols L.μ.E L.μ.width :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hvj, hjN⟩, hjY⟩
    by_cases hcard : (landingRows L).card = 0
    · exfalso
      have := (hCC j).2 ⟨hjY, by omega, by omega, by omega⟩
      obtain ⟨k, -, -⟩ := Finset.mem_image.mp this
      exact absurd k.isLt (by omega)
    · exact ordinary_private_col_presentH hca hph hclk ⟨0, Nat.pos_of_ne_zero hcard⟩ ⟨j, hmem⟩
        (by show (L.μ.width : ℤ) < j - L.δ; omega) (by show j - L.δ < L.μ.period; omega)
        (hOC _ (.inr ⟨j, hmem⟩))

/-- The response identities at a landing, without the ordinary and the empty link. -/
structure LandingFirstResponseIdentitiesLt'' : Prop where
  ordinaryShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, OrdinaryShape L s.toNat t.toNat σ
  emptyShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ → ∀ σ, OrdinaryShape L 0 0 σ
  mixedShape : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → ∀ s t : ℤ, L.μ.IsPhases s t →
      ∀ σ, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s →
        MixedShape L s.toNat t.toNat σ

/-- The response identities with both ordinary links supplied. -/
theorem LandingFirstResponseIdentitiesLt''.toLt' (h : LandingFirstResponseIdentitiesLt'') :
    LandingFirstResponseIdentitiesLt' :=
  ⟨h.ordinaryShape, h.emptyShape, h.mixedShape, emptyLink_proved⟩

/-- **`thm:recognition`** from the three shapes and ten further inputs. -/
theorem recognition_of_remaining_Lt''' (hI : LandingFirstResponseIdentitiesLt'')
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_remaining_Lt'' hI.toLt' hOF hS hM hO hEF hEA hSA hPS hSR hMF hMC

end SkewRibbonRecognition
