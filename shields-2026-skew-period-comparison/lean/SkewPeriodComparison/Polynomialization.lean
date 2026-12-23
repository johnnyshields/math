/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.EmptyParentBands
import SkewCornerDescent.Matrix.PolynomialLowerField
import SkewRibbonPeriod.Aligned.WeightFactor

/-!
# Polynomialization for an empty candidate

Formalizes `lem:polynomialization` in `shields-2026-skew-period-comparison.tex`.
The normalized fraction is cleared by weight projection. A specialization
of the actual triangular row map then forces the low numerator to divide
the connected Schur polynomial, and also removes the image denominator.
-/

namespace SkewPeriodComparison.Polynomialization

open CornerGluing CornerGluing.MarkedInner MvPolynomial SkewCornerDescent.Matrix
open SquareCapRoot EmptyParentBands

private abbrev weight := GluingCore.degWeight

noncomputable local instance : Algebra ℚ (FractionRing Lambda) := OreLocalization.instAlgebra

private noncomputable abbrev β {n : ℕ} (U : Profile n) : ℕ+ → Lambda :=
  (emptyMarkH U.cells).rowSchur (emptyMarkH_isLegal U.isConnectedSkew_cells)

private noncomputable abbrev κ (D : Diagram) (hD : IsSkew D) : Lambda :=
  cellSchur (diagramInterior D) hD.interior

private theorem cell_weight {D : Diagram} (hD : IsSkew D) :
    (cellSchur D hD).IsWeightedHomogeneous weight D.card := by
  rw [cellSchur_eq_gluing]
  exact GluingCore.isWeightedHomogeneous_cellSchur hD

private theorem fraction_of_mem_image {F : Type*} [Field F] (Ψ : Lambda →+* F) {x : F}
    (hx : x ∈ Subfield.closure (Set.range Ψ)) :
    ∃ A B : Lambda, Ψ B ≠ 0 ∧ x = Ψ A / Ψ B := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨A, rfl⟩ := hx
    exact ⟨A, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  | one =>
    exact ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  | @add x y _ _ ihx ihy =>
    obtain ⟨A, B, hB, rfl⟩ := ihx
    obtain ⟨C, D, hD, rfl⟩ := ihy
    refine ⟨A * D + C * B, B * D, by rw [map_mul]; exact mul_ne_zero hB hD, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp [hB, hD]
  | @neg x _ ih =>
    obtain ⟨A, B, hB, rfl⟩ := ih
    exact ⟨-A, B, hB, by rw [map_neg, neg_div]⟩
  | @inv x _ ih =>
    obtain ⟨A, B, hB, rfl⟩ := ih
    by_cases hA : Ψ A = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero,
        by rw [hA, map_zero, zero_div, inv_zero, zero_div]⟩
    · exact ⟨B, A, hA, inv_div _ _⟩
  | @mul x y _ _ ihx ihy =>
    obtain ⟨A, B, hB, rfl⟩ := ihx
    obtain ⟨C, D, hD, rfl⟩ := ihy
    exact ⟨A * C, B * D, by rw [map_mul]; exact mul_ne_zero hB hD,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩

private theorem originalMap_ne {P : Lambda} (hP : P ≠ 0) : originalMap P ≠ 0 :=
  fun h => hP (originalMap_injective (h.trans (map_zero originalMap).symm))

set_option maxHeartbeats 1500000 in
/-- Polynomialization in cleared form. A supplied reduced low numerator
necessarily is a nonzero scalar; neither of the reduced factors is assumed
homogeneous. -/
theorem polynomialization_of_reduced {n J : ℕ} (U : Profile n)
    {D : Diagram} (hD : IsConnectedSkew D) (hspan : span D = span U.cells * J)
    (N T F G : Lambda) (hN : N ≠ 0) (hT : T ≠ 0) (hG : G ≠ 0)
    (hNspan : polynomialSpan N < span U.cells) (hrel : IsRelPrime N T)
    (hCorner : κ D hD.1 * T = κ U.cells U.isSkew_cells ^ J * N)
    (hCross : let Ψ := normalizedRowEval (β U) (κ U.cells U.isSkew_cells)
      Ψ G * originalMap (cellSchur D hD.1) = originalMap (κ D hD.1) * Ψ F) :
    (∃ P : Lambda, P.IsWeightedHomogeneous weight J ∧
      MvPolynomial.aeval (β U) P * N = cellSchur D hD.1 * T) ∧
      ∃ r : ℚ, r ≠ 0 ∧ N = C r := by
  let K := κ U.cells U.isSkew_cells
  let H := κ D hD.1
  let S := cellSchur D hD.1
  let Φ : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval (β U)
  let Ψ := normalizedRowEval (β U) K
  let e := (diagramInterior U.cells).card
  let c := U.cells.card
  let q := span U.cells
  have hq : 0 < q := Finset.card_pos.mpr (U.isConnectedSkew_cells.2.1.image _)
  have hUD : c = q + e := card_eq_span_add_interior U.isSkew_cells
  have hDD : D.card = q * J + (diagramInterior D).card := by
    rw [card_eq_span_add_interior hD.1, hspan]
  have hK₀ : K ≠ 0 := cellSchur_ne_zero _ _
  have hH₀ : H ≠ 0 := cellSchur_ne_zero _ _
  have hS₀ : S ≠ 0 := cellSchur_ne_zero _ _
  have hK : K.IsWeightedHomogeneous weight e := cell_weight U.isSkew_cells.interior
  have hH : H.IsWeightedHomogeneous weight (diagramInterior D).card := cell_weight hD.1.interior
  change H * T = K ^ J * N at hCorner
  have hdivN : N ∣ H := hrel.dvd_of_dvd_mul_right (by rw [hCorner]; exact dvd_mul_left _ _)
  have hdivT : T ∣ K ^ J := hrel.symm.dvd_of_dvd_mul_right (by rw [← hCorner]; exact dvd_mul_left _ _)
  obtain ⟨V, hV⟩ := hdivN
  obtain ⟨W, hW⟩ := hdivT
  have hV₀ : V ≠ 0 := fun h => hH₀ (by rw [hV, h, mul_zero])
  have hW₀ : W ≠ 0 := fun h => pow_ne_zero J hK₀ (by rw [hW, h, mul_zero])
  have hHV := hH
  rw [hV] at hHV
  have hKW := hK.pow J
  rw [hW] at hKW
  obtain ⟨a, ha⟩ := SkewRibbonPeriod.exists_isWeightedHomogeneous_of_mul hT hW₀ hKW
  obtain ⟨b, hb⟩ := SkewRibbonPeriod.exists_isWeightedHomogeneous_of_mul hN hV₀ hHV
  have heq : (diagramInterior D).card + a = J * e + b := by
    have h := (hK.pow J).mul hb
    rw [← hCorner] at h
    exact IsWeightedHomogeneous.inj_right (mul_ne_zero hH₀ hT) (hH.mul ha) h
  have hw : D.card + a = c * J + b := by
    rw [hDD, hUD, Nat.add_mul, Nat.mul_comm e J]
    omega
  change Ψ G * originalMap S = originalMap H * Ψ F at hCross
  have hCross' : Ψ G * originalMap (S * T) = originalMap (K ^ J * N) * Ψ F := by
    rw [← hCorner, map_mul originalMap S T, map_mul originalMap H T, ← mul_assoc, hCross]
    ring
  obtain ⟨A, B, hB, hRaw⟩ := raw_fraction_of_multiplier_cross (β U) K S T N F G
    (by omega : e < c) hK₀ hG (empty_row_weight U) hK (cell_weight hD.1) ha hb hw hCross'
  change Φ B * (S * T) = Φ A * N at hRaw
  obtain ⟨ε, r, hr, hεN, hε⟩ := actual_specialization_low U N hN hNspan
  have hNST := low_numerator_dvd_of_cross Φ ε hε S T N A B hB r hr hεN hRaw
  have hNS : N ∣ S := hrel.dvd_of_dvd_mul_right hNST
  have hNunit : IsUnit N := by
    obtain ⟨L, hL⟩ := hNS
    rcases (irreducible_cellSchur hD).isUnit_or_isUnit hL with h | h
    · exact h
    · have hSN : S ∣ N := by
        apply h.dvd_mul_right.mp
        rw [← hL]
      have hle := polynomialSpan_le_of_dvd hN hSN
      change polynomialSpan (cellSchur D hD.1) ≤ _ at hle
      rw [polynomialSpan_cellSchur hD, hspan] at hle
      have hpos : 0 < span D := Finset.card_pos.mpr (hD.2.1.image _)
      have hJ : 0 < J := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hspan
        omega
      exact False.elim ((not_lt_of_ge ((Nat.le_mul_of_pos_right _ hJ).trans hle)) hNspan)
  obtain ⟨r₀, hr₀, hrN⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hNunit
  obtain ⟨Y, hY⟩ := hNST
  have hY₀ : Y ≠ 0 := fun h => mul_ne_zero hS₀ hT (by rw [hY, h, mul_zero])
  have hYN : (Y * N).IsWeightedHomogeneous weight (c * J + b) := by
    rw [mul_comm, ← hY, ← hw]
    exact (cell_weight hD.1).mul ha
  obtain ⟨u, hu⟩ := SkewRibbonPeriod.exists_isWeightedHomogeneous_of_mul hY₀ hN hYN
  have hu' := IsWeightedHomogeneous.inj_right (mul_ne_zero hY₀ hN) (hu.mul hb) hYN
  have hYw : Y.IsWeightedHomogeneous weight (c * J) := Nat.add_right_cancel hu' ▸ hu
  have hYfrac : Φ B * Y = Φ A := by
    apply mul_right_cancel₀ hN
    calc
      _ = Φ B * (S * T) := by rw [hY]; ring
      _ = _ := hRaw
  have hYimage := polynomial_preimage_of_cleared_fraction Φ ε hε Y A B hB hYfrac
  let P := weightedHomogeneousComponent weight J (ε Y)
  have hPY : Φ P = Y := by
    have h := image_weight_projection (β U) c J (by omega) (empty_row_weight U) (ε Y)
    change weightedHomogeneousComponent weight (c * J) (Φ (ε Y)) = Φ P at h
    rw [hYimage, hYw.weightedHomogeneousComponent_same] at h
    exact h.symm
  refine ⟨⟨P, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩,
    r₀, hr₀.ne_zero, hrN⟩
  change Φ P * N = S * T
  rw [hPY, mul_comm Y N]
  exact hY.symm

set_option maxHeartbeats 1000000 in
/-- `lem:polynomialization` for the actual empty row map. The conclusion
includes the constant-numerator conclusion for every reduced presentation of
the low rational function. -/
theorem polynomialization {n J : ℕ} (U : Profile n) {D : Diagram} (hD : IsConnectedSkew D)
    (hspan : span D = span U.cells * J) {η : actualField} (hη : η ≠ 0)
    (hLow : η ∈ lowerGeneratorField U.topVar)
    (hCorner : originalMap (κ D hD.1) = originalMap (κ U.cells U.isSkew_cells) ^ J * η)
    (hImage : let Ψ := normalizedRowEval (β U) (κ U.cells U.isSkew_cells)
      originalMap (cellSchur D hD.1) / originalMap (κ D hD.1) ∈
        Subfield.closure (Set.range Ψ)) :
    (∃ P : Lambda, P.IsWeightedHomogeneous weight J ∧
      originalMap (MvPolynomial.aeval (β U) P) = originalMap (cellSchur D hD.1) / η) ∧
    ∀ N T : Lambda, T ≠ 0 → IsRelPrime N T → η = originalMap N / originalMap T →
      ∃ r : ℚ, r ≠ 0 ∧ N = C r := by
  let Ψ := normalizedRowEval (β U) (κ U.cells U.isSkew_cells)
  obtain ⟨A, hA, B, _, hB₀, hηeq⟩ := lowerGeneratorField_fraction hLow
  have hA₀ : A ≠ 0 := fun h => hη (by rw [hηeq, h, map_zero, zero_div])
  obtain ⟨N, T, C₀, hrel, hCA, hCB⟩ := UniqueFactorizationMonoid.exists_reduced_factors A hA₀ B
  have hN : N ≠ 0 := fun h => hA₀ (by rw [← hCA, h, mul_zero])
  have hT : T ≠ 0 := fun h => hB₀ (by rw [← hCB, h, mul_zero])
  have hC₀ : C₀ ≠ 0 := fun h => hA₀ (by rw [← hCA, h, zero_mul])
  have hNspan : polynomialSpan N < span U.cells := by
    rw [U.span_cells_eq_topVar]
    exact (polynomialSpan_le_of_dvd hA₀ ⟨C₀, by rw [← hCA, mul_comm]⟩).trans_lt
      (polynomialSpan_lt_of_supported hA)
  have hηred : η = originalMap N / originalMap T := by
    rw [hηeq, ← hCA, ← hCB, map_mul, map_mul,
      mul_div_mul_left _ _ (originalMap_ne hC₀)]
  have hCorner' : κ D hD.1 * T = κ U.cells U.isSkew_cells ^ J * N := by
    apply originalMap_injective
    rw [map_mul, map_mul, map_pow, hCorner, hηred]
    rw [mul_assoc, div_mul_cancel₀ _ (originalMap_ne hT)]
  obtain ⟨F, G, hG, hFrac⟩ := fraction_of_mem_image Ψ.toRingHom hImage
  have hG₀ : G ≠ 0 := fun h => hG (by rw [h, map_zero])
  have hH : originalMap (κ D hD.1) ≠ 0 := originalMap_ne (cellSchur_ne_zero _ _)
  have hCross : Ψ G * originalMap (cellSchur D hD.1) = originalMap (κ D hD.1) * Ψ F := by
    have h := (div_eq_div_iff hH hG).mp hFrac
    rw [mul_comm (Ψ G), mul_comm (originalMap (κ D hD.1)) (Ψ F)]
    exact h
  obtain ⟨⟨P, hP, hEq⟩, r, hr, hrN⟩ :=
    polynomialization_of_reduced U hD hspan N T F G hN hT hG₀ hNspan hrel hCorner' hCross
  constructor
  · refine ⟨P, hP, (eq_div_iff hη).mpr ?_⟩
    rw [hηred, ← mul_div_assoc, ← map_mul, hEq, map_mul,
      mul_div_cancel_right₀ _ (originalMap_ne hT)]
  · intro N' T' hT' hrel' hη'
    have hScalar : η = originalMap (C r) / originalMap T := hrN ▸ hηred
    have hEqual : N' * T = C r * T' := by
      apply originalMap_injective
      simp only [map_mul]
      exact (div_eq_div_iff (originalMap_ne hT') (originalMap_ne hT)).mp (hη'.symm.trans hScalar)
    have hd : N' ∣ C r := hrel'.dvd_of_dvd_mul_right (by rw [← hEqual]; exact dvd_mul_right _ _)
    have hu : IsUnit (C r : Lambda) :=
      MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr ⟨r, hr.isUnit, rfl⟩
    obtain ⟨s, hs, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_dvd_unit hd hu)
    exact ⟨s, hs.ne_zero, he⟩

end SkewPeriodComparison.Polynomialization
