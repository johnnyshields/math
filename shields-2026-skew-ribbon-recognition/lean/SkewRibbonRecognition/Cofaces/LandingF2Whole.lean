/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.LandingF2
import SkewRibbonRecognition.Comparison.LandingMixed5Whole

/-!
# The order-`n` response of a mixed landing is the order-`n` coefficient of the whole response

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`, `ph:two-copy-equation`, at a
mixed landing: `landingFn L n` is the coefficient of `u^n` of the whole mixed response at the
outside input, the order-`n` analog of `landingF₁_eq_mixedResp`.

* `landingFn_eq_mixedResp`, `landingF₂_eq_mixedResp`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

theorem landingFn_eq_mixedResp {L : LandingData} (hmix : L.μ.case.IsMixed) (n s t : ℕ)
    (σ : Fin (landingRows L).card) (o : OutIn L) :
    landingFn L n s t σ o = coeffZ (n : ℤ) (mixedKindF (inKind L o) (landingBaseAlphabet L s t)
      L.μ.period.toNat (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ (inPos L o)) := by
  unfold landingFn
  rw [if_pos hmix]
  rcases o with p | g
  · have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have : ((inPos L (.inl p) : ℕ) : ℤ) = p.val := by
      simp only [inPos, Sum.elim_inl]; omega
    simp only [nthResponse, Sum.elim_inl, mixedKindF, inKind, ite_true, outsidePosP, this,
      coeffZ]
    simp
  · have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have : ((inPos L (.inr g) : ℕ) : ℤ) = g.val := by
      simp only [inPos, Sum.elim_inr]; omega
    simp only [nthResponse, Sum.elim_inr, mixedKindF, inKind, Bool.false_eq_true, ite_false,
      outsidePosG, this, coeffZ]
    simp

theorem landingF₂_eq_mixedResp {L : LandingData} (hmix : L.μ.case.IsMixed) (s t : ℕ)
    (σ : Fin (landingRows L).card) (o : OutIn L) :
    landingF₂ L s t σ o = coeffZ 2 (mixedKindF (inKind L o) (landingBaseAlphabet L s t)
      L.μ.period.toNat (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ (inPos L o)) :=
  landingFn_eq_mixedResp hmix 2 s t σ o

end SkewRibbonRecognition.Comparison
