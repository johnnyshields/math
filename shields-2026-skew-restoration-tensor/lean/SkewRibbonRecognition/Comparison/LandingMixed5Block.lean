-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed5Block.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed5Block.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed5Block.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed5Whole
import SkewRibbonRecognition.Comparison.LandingMixed5Zero
import SkewRibbonRecognition.Comparison.LandingMixed4Block
import SkewRibbonRecognition.Comparison.LandingFirstRespShape

/-!
# The finite block of the actual mixed chart from the grade-zero fine chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`), on the
actual chart: the first response of the actual mixed chart is the first order of the substituted
fine response, `F^{act}_1 = [u^1] ψ(F_0) + F_1`, `ψ = mixedTwistMap`; the neutral order `F_0` is
independent of every outside coordinate (`fineMixedF_zero_outside`), so the first matrix of the
actual chart is the image of the fine first matrix (`firstMatrix_mixed_eq_fineMap`) and the
remainder `F^{act}_1 - A x` is the image of the fine remainder plus an outside-constant term.

* `landingF₁_mixed_eq`: the first-order decomposition of an entry of `landingF₁`.
* `firstMatrix_mixed_eq_fineMap`: the first matrix of the actual mixed chart.
* `mixedGOutsideConstant_of_fine`: `MixedGOutsideConstant` from the killing conclusions of the fine
  chart, the vanishing of the numerator entries of `landingF₁`, and the units of the grade-zero
  chart.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgM5 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

section First

variable {L : LandingData} {s t : ℕ}

/-- The lists of a mixed landing satisfy the hypotheses of the substitution. -/
theorem mixedWholeLists_landing (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    MixedWholeLists L (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) := by
  have nl := mixedListFacts hc hph
  obtain ⟨hr1, -⟩ := period_span L.legal
  refine ⟨fun b => ?_, fun c => ?_⟩
  · have := (Finset.mem_filter.mp ((nl.hρ _).mpr ⟨b, rfl⟩)).2
    rw [← nl.hB b, Int.toNat_of_nonneg (by omega)]; exact this
  · rw [← nl.hC c]; positivity

theorem mem_lowGPositions_clock (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    s ∈ lowGPositions L t := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hYs := (mixed_slots L.legal hc hph).1
  unfold lowGPositions
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, by omega, (mem_betaY_iff_Yw hJ _).mpr ⟨by omega, by omega, hYs⟩⟩

/-- **The first-order decomposition of the actual first response.**  An entry of `landingF₁` at a
mixed landing is `[u^1] ψ(F_0) + F_1` of the fine response. -/
theorem landingF₁_mixed_eq (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (o : OutIn L) :
    landingF₁ L s t σ o =
      PowerSeries.coeff 1 (mixedTwistMap L s (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 0 o))
        + fineMap L (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o) := by
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hr0 : L.μ.period.toNat ≠ 0 := by omega
  have hD := isUnit_fine_fixedBlock_mixed t L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) (by
      have nl := mixedListFacts hc hph
      have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
        funext nl.hB
      have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
          listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
      rw [← hB, ← hC]
      exact (mixed_landing_units hc hph).1)
  rw [landingF₁_eq_mixedResp hmix s t σ o]
  have hi : inKind L o = false → 0 ≤ ((inPos L o : ℕ) : ℤ) - L.δ := by
    intro hk
    rcases o with p | g
    · simp [inKind] at hk
    · have hg := g.2
      simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
      have hg0 : (0 : ℤ) ≤ g.val := by omega
      simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg hg0]
      have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
      have : (0 : ℤ) ≤ L.w := by positivity
      omega
  have := mixedF_eq_twist (L := L) s t hmix (mem_lowGPositions_clock hc hph) hr0 L.δ
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) (mixedWholeLists_landing hc hph) hD σ
    (inKind L o) (inPos L o) hi 1
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, this, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_mixedTwistMap]
  rfl

/-- **`MixedGOutsideConstant` from the fine killing conclusions.**  At a mixed landing, with the
first conclusions of `ph:killing` on the grade-zero fine chart at the native lists (skew first
matrix, outside constant remainder), the vanishing of the numerator entries of the actual first
response, and the units of the grade-zero chart, the `G` entries of the actual first response are
affine in the outside denominator coordinates with outside constant remainder.  The order-zero
response is outside independent (`fineMixedF_zero_outside`), so the substitution of the clock
leaves the outside variations unchanged. -/
theorem mixedGOutsideConstant_of_fine (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hskew : ∀ i j, partialField (inFine L j) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 i)
      = -partialField (inFine L i) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 j))
    (hrem : ∀ i k, partialField (inFine L k)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 i -
        ∑ j, partialField (inFine L j) (fineMixedF L t L.μ.period.toNat L.δ
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 i) * coordElt (inFine L j)) = 0)
    (hP : ∀ p, landingF₁ L s t σ (.inl p) = 0) :
    MixedGOutsideConstant L s t σ := by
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
  have hApG : ∀ (g : OutsideG L.μ.E L.μ.width) (p : OutsideP L.μ.E L.μ.width),
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inl p) = 0 := by
    intro g p
    rw [hA, hskew, map_neg, ← hL, hP p, map_zero, neg_zero]
  intro g k
  have hx : ∀ j, outsideCoord (landingPC L) (landingGC L) j
      = fineMap L (coordElt (inFine L j)) := fun j => by
    rw [fineMap_coordElt, fineEmb_inFine, ← coordElt_inCoord]
  have hsplit : ∑ j : OutIn L, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
        (.inr g) j * outsideCoord (landingPC L) (landingGC L) j
      = ∑ g' : OutsideG L.μ.E L.μ.width, firstMatrix (landingPC L) (landingGC L)
        (landingF₁ L s t σ) (.inr g) (.inr g') *
          outsideCoord (landingPC L) (landingGC L) (.inr g') := by
    rw [Fintype.sum_sum_type]
    simp only [hApG, zero_mul, Finset.sum_const_zero, zero_add]
  have key : landingF₁ L s t σ (.inr g) - ∑ g' : OutsideG L.μ.E L.μ.width,
        firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') *
          outsideCoord (landingPC L) (landingGC L) (.inr g')
      = PowerSeries.coeff 1 (mixedTwistMap L s (fineMixedF L t r L.δ B₀ C₀ σ 0 (.inr g))) +
        fineMap L (fineMixedF L t r L.δ B₀ C₀ σ 1 (.inr g) - ∑ j : OutIn L,
          partialField (inFine L j) (fineMixedF L t r L.δ B₀ C₀ σ 1 (.inr g)) *
            coordElt (inFine L j)) := by
    rw [← hsplit, hF1 (.inr g)]
    simp only [hA, hx, map_sub, map_sum, map_mul]
    ring
  rw [key, outsideDer_eq, map_add, der_coeff_mixedTwistMap, h0, map_zero, map_zero,
    partialField_inCoord_fineMap, hrem, map_zero, add_zero]

/-- **`MixedShape` at a mixed landing from the finite block and the numerator vanishing.**  The
fine killing conclusions at the native lists (`finiteBlock_mixed_landing`) give the `G` constancy
of the actual first response; with the vanishing of its numerator entries this is
`MixedFiniteBlock`, and the mates give `MixedShape`. -/
theorem mixedShape_of_fine (hM : Mates L.E L.w L.Q) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingMixedWaveCurrents L s t μ σ)
    (hP : ∀ p, landingF₁ L s t σ (.inl p) = 0) :
    SkewRibbonRecognition.MixedShape L s t σ := by
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have nl := mixedListFacts hc hph
  obtain ⟨hDu₀, hD₀⟩ := mixed_landing_units hc hph
  obtain ⟨-, -, hskew, -, hrem⟩ :=
    finiteBlock_mixed_landing hM hc hph σ hσ μ hμ hfirst hDu₀ hD₀ hcur
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [hB, hC] at hskew hrem
  exact mixedShape_of_block hM hmix
    ⟨hP, mixedGOutsideConstant_of_fine hc hph σ hσ hskew hrem hP⟩

end First

end SkewRibbonRecognition.Comparison
