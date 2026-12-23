-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed6Hp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed6Hp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed6Hp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed6Fine
import SkewRibbonRecognition.Comparison.LandingMixed6Twist

/-!
# The numerator entries of the first response of a mixed landing vanish

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`,
`F_{n,P} = 0`), on the actual chart of a mixed landing.

An entry `landingF₁ (.inl p)` is `[u^1] ψ(F_0) + F_1` of the fine response.  Its variation along an
outside numerator coordinate is the image of the fine `PP` entry of the first matrix, which
vanishes (`fineMixed_PP_vanish`).  Its variation along a low numerator coordinate is the image of
`∂_low F_0 + ∂_low F_1`, and the mate alias turns these into `∂_high F_1` and `∂_high F_2`, both
zero.  The coherent degree `-1` of the wave-free chart (`landingF₁_inl_eq_zero_of_stationary`) then
gives `F_{1,P} = 0`.

* `landingF₁_inl_eq_zero_mixed`: `∀ p, landingF₁ L s t σ (.inl p) = 0` at a mixed landing, from the
  hypotheses of `finiteBlock_mixed_landing`.
* `mixedShape_of_landing''`: `MixedShape` from the hypotheses of `finiteBlock_mixed_landing` alone.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgM6H {ι : Type*} :
    Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {s t : ℕ}

/-- **`F_{1,P} = 0` at a mixed landing.** -/
theorem landingF₁_inl_eq_zero_mixed (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingMixedWaveCurrents L s t μ σ) (p : OutsideP L.μ.E L.μ.width) :
    landingF₁ L s t σ (.inl p) = 0 := by
  classical
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have nl := mixedListFacts hc hph
  obtain ⟨hDu₀, hD₀⟩ := mixed_landing_units hc hph
  obtain ⟨-, hstat, -, hsec, -⟩ :=
    finiteBlock_mixed_landing hM hc hph σ hσ μ hμ hfirst hDu₀ hD₀ hcur
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [hB, hC] at hstat hsec
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsMix L s t) (landingRows L).card with hC₀
  set r := L.μ.period.toNat with hrdef
  have hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det := by
    refine isUnit_fine_fixedBlock_mixed t r B₀ C₀ ?_
    rw [← hB, ← hC]
    exact hDu₀
  have hl : MixedWholeLists L B₀ C₀ := mixedWholeLists_landing hc hph
  have hin : ∀ o : OutIn L, inKind L o = false → 0 ≤ ((inPos L o : ℕ) : ℤ) - L.δ := by
    intro o hk
    rcases o with p | g
    · simp [inKind] at hk
    · have hg := g.2
      simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
      have hg0 : (0 : ℤ) ≤ g.val := by omega
      simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg hg0]
      have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
      have : (0 : ℤ) ≤ L.w := by positivity
      omega
  have hlo : ∀ b, B₀ b ≤ (L.μ.width : ℤ) ↔ C₀ b ≤ (L.μ.width : ℤ) := fun b => by
    have e1 : B₀ b = ((natRows L b : ℕ) : ℤ) := (nl.hB b).symm
    have e2 : C₀ b = ((natColsMix L s t b : ℕ) : ℤ) := (nl.hC b).symm
    rw [e1, e2]; exact_mod_cast nl.hlo b
  have hσB : B₀ σ ≤ (L.μ.width : ℤ) := (hlo σ).mpr (by rw [hσ]; exact_mod_cast hsv)
  have h0 : ∀ o j, partialField (inFine L j) (fineMixedF L t r L.δ B₀ C₀ σ 0 o) = 0 :=
    fun o j => fineMixedF_zero_outside t r L.δ B₀ C₀ σ hlo hl.hC hD hσB hin o j
  have hmate := mixed_lowP_mate hc hph
  have hF2 : ∀ o j, partialField (inFine L j) (fineMixedF L t r L.δ B₀ C₀ σ 2 o) = 0 := by
    intro o j
    exact hstat 2 le_rfl (by have := L.span_ge; unfold LandingData.M; omega) o j
  have hPP := fineMixed_PP_vanish hl hD hin hmate σ hF2 hsec
  have hF1 := landingF₁_mixed_eq hc hph σ
  refine landingF₁_inl_eq_zero_of_stationary hmix s t σ (mixed_landing_hD hc hph) p ?_
  intro c hcE
  unfold mixedEulerSet at hcE
  rcases Finset.mem_union.mp hcE with hc' | hc'
  · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hc'
    have hemb : (.inr (.inr (.inl (.inl k₀))) : LandingCoords L) = fineEmb L (lowPC k₀) := rfl
    have hne : (lowPC k₀ : FineCoords L) ≠ clockG L s := by simp [lowPC, clockG]
    have hmap : ∀ x : CoordField (FineCoords L),
        partialField (fineEmb L (lowPC k₀)) (fineMap L x) = fineMap L (partialField (lowPC k₀) x) :=
      fun x => partialField_coordMap _ _ _ x
    rw [hF1 (.inl p), hemb, map_add, der_coeff_mixedTwistMap_fine s _ hne, hmap]
    obtain ⟨pm0, h0'⟩ := partialField_lowP_fineMixedF hl hD hin hmate hk₀ σ 0 (.inl p)
    obtain ⟨pm1, h1'⟩ := partialField_lowP_fineMixedF hl hD hin hmate hk₀ σ 1 (.inl p)
    rw [h0', h1', show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hF2,
      hPP p pm0, map_zero, map_zero, map_zero, add_zero]
  · obtain ⟨p', -, rfl⟩ := Finset.mem_image.mp hc'
    have hL : partialField (landingPC L p') (landingF₁ L s t σ (.inl p))
        = fineMap L (partialField (inFine L (.inl p'))
          (fineMixedF L t r L.δ B₀ C₀ σ 1 (.inl p))) := by
      have h1 := der_coeff_mixedTwistMap (L := L) s (.inl p')
        (fineMixedF L t r L.δ B₀ C₀ σ 0 (.inl p)) 1
      have h2 := partialField_inCoord_fineMap (L := L) (.inl p')
        (fineMixedF L t r L.δ B₀ C₀ σ 1 (.inl p))
      change partialField (inCoord L (.inl p')) _ = _ at h1 h2
      rw [hF1 (.inl p)]
      change partialField (inCoord L (.inl p')) _ = _
      rw [map_add, h1, h0, map_zero, map_zero, zero_add, h2]
    rw [hL, hPP p p', map_zero]

/-- **`MixedShape` at a mixed landing from the hypotheses of the finite block alone.** -/
theorem mixedShape_of_landing'' (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingMixedWaveCurrents L s t μ σ) :
    SkewRibbonRecognition.MixedShape L s t σ :=
  mixedShape_of_fine hM hc hph σ hσ μ hμ hfirst hcur
    (landingF₁_inl_eq_zero_mixed hM hc hph σ hσ μ hμ hfirst hcur)

end SkewRibbonRecognition.Comparison
