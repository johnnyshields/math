-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedSkewProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedSkewProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedSkewProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed5Block
import SkewRibbonRecognition.Cofaces.MixedFiniteBlockBranch
import SkewRibbonRecognition.Children.MixedPrivateGate

/-!
# The first matrix of a mixed landing is the fine first matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:killing`: the entry
`A_{ij}` of the first matrix of the actual mixed chart is the image of `∂_j F_{1,i}` of the fine
first response, so the skew symmetry of `A` given by `mixedFiniteBlock_of_current` is the skew
symmetry of the first matrix.

* `firstMatrix_mixed_fine`, `mixedSkewGG_of_current`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgMSK {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {s t : ℕ}

theorem firstMatrix_mixed_fine (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    ∀ i j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j
      = fineMap L (partialField (inFine L j) (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 i)) := by
  classical
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have nl := mixedListFacts hc hph
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsMix L s t) (landingRows L).card with hC₀
  set r := L.μ.period.toNat with hrdef
  have hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det := by
    refine isUnit_fine_fixedBlock_mixed t r B₀ C₀ ?_
    have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = B₀ := funext nl.hB
    have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) = C₀ := funext nl.hC
    rw [← hB, ← hC]
    exact (mixed_landing_units hc hph).1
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
  have hC0 : ∀ c, 0 ≤ C₀ c := (mixedWholeLists_landing hc hph).hC
  have hσB : B₀ σ ≤ (L.μ.width : ℤ) := (hlo σ).mpr (by rw [hσ]; exact_mod_cast hsv)
  have h0 : ∀ o j, partialField (inFine L j) (fineMixedF L t r L.δ B₀ C₀ σ 0 o) = 0 :=
    fun o j => fineMixedF_zero_outside t r L.δ B₀ C₀ σ hlo hC0 hD hσB hin o j
  have hF1 := landingF₁_mixed_eq hc hph σ
  have hL : ∀ i j, partialField (inCoord L j) (landingF₁ L s t σ i)
      = fineMap L (partialField (inFine L j) (fineMixedF L t r L.δ B₀ C₀ σ 1 i)) := by
    intro i j
    rw [hF1 i, map_add, der_coeff_mixedTwistMap, h0 i j, map_zero, map_zero, zero_add,
      partialField_inCoord_fineMap]
  have hA : ∀ i j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) i j
      = fineMap L (partialField (inFine L j) (fineMixedF L t r L.δ B₀ C₀ σ 1 i)) := by
    intro i j; unfold firstMatrix; rw [outsideDer_eq, hL]
  exact hA

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem mixedSkewGG_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d) {s t : ℤ}
    (hph0 : L.μ.IsPhases s t) : MixedSkewGG L s t := by
  intro σ hσ g g'
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  obtain ⟨h1, -, h3, -, -, -⟩ := id hph0
  have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
  have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
    rw [hs, ht]; exact Or.inr ⟨hW, hph0⟩
  have hσ' : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = (s.toNat : ℤ) := by
    rw [hσ, hs]
  have hA := firstMatrix_mixed_fine hc hph' σ hσ'
  obtain ⟨-, -, hskew, -, -⟩ := mixedFiniteBlock_of_current hb hcur hc hph' σ hσ'
  have nl := mixedListFacts hc hph'
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s.toNat t.toNat c : ℕ) : ℤ)) =
      listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card := funext nl.hC
  rw [hB, hC] at hskew
  rw [hA, hA, hskew (.inr g) (.inr g'), map_neg]

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The `δ < 0` half of `MixedFirstResponseA`** with the skew premise discharged. -/
theorem mixedFirstResponse_neg' (hLine : MixedActiveOnLine) (hBig : MixedGateBig)
    (hSh : LandingShapesCur) :
    ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      CurrentEq L → L.μ.case = .d → 0 < L.w → landingAct L → L.δ < 0 →
      ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
        ActiveGGAt L s t j k ∧ PrivateMixed L.μ L.δ j k :=
  mixedFirstResponse_neg hLine hBig hSh fun _ _ _ _ _ _ hb hcur hc _ _ hph =>
    mixedSkewGG_of_current hb hcur hc hph

end SkewRibbonRecognition
