/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailLiveSiteWindows
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHXBuild

/-!
# The live-site correction is the pole tensor of a polynomial row

The product of the two cap gauges of a pair of actual caps has coefficients that are the values at
the fresh raw of polynomials over the lower field, since each cap gauge is affine in the raw.  The
coframe row of the product is therefore the image of a polynomial row, and the live-site correction
`χ⁻¹ • e ⊗ ρ` is the pole tensor `poleTensor α r` of that row.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Pole

variable {w : ℕ}

/-- The coefficient polynomial of the cap gauge over the lower field. -/
noncomputable def capGaugePoly (D : Diagram) (α : markedCapLowerField w) (n : ℕ) :
    (markedCapLowerField w)[X] :=
  C ((directedMarkedCapCenter D w α).coeff n) +
    (X - C α) * C ((directedMarkedCapSlope D w).coeff n)

theorem capGaugePoly_eval (D : Diagram) (α : markedCapLowerField w) (n : ℕ) :
    markedCapRawEval w (capGaugePoly D α n) = (directedMarkedCap D w).coeff n := by
  have h := congrArg (PowerSeries.coeff n) (ordinary_actual_cap_affine_series D w α)
  rw [map_add, PowerSeries.coeff_C_mul] at h
  simp only [Polynomial.coeff_coe, ordinaryMappedCapCenter, ordinaryMappedCapSlope,
    Polynomial.coeff_map] at h
  rw [h]
  have hα : markedCapRawEval w (C α) = algebraMap (markedCapLowerField w) PhysicalCoframeField α :=
    Polynomial.aeval_C (physicalCoframeLetters w) α
  have hX : markedCapRawEval w X = physicalCoframeLetters w := Polynomial.aeval_X _
  have hC (a : markedCapLowerField w) :
      markedCapRawEval w (C a) = algebraMap (markedCapLowerField w) PhysicalCoframeField a :=
    Polynomial.aeval_C (physicalCoframeLetters w) a
  unfold capGaugePoly
  rw [map_add, map_mul, map_sub, hα, hX, hC, hC]

theorem capGaugePoly_eval_alpha (D : Diagram) (α : markedCapLowerField w) (n : ℕ) :
    (capGaugePoly D α n).eval α = (directedMarkedCapCenter D w α).coeff n := by
  unfold capGaugePoly
  simp

/-- **The coframe row of the product of two cap gauges is the image of a polynomial row.** -/
theorem exists_pole_row (D D' : Diagram) (α : markedCapLowerField w) :
    ∃ r : Fin (w + 1) → (markedCapLowerField w)[X],
      (∀ i, noTailTopEval w (r i) =
        coframeRow w (PowerSeries.map positiveRawEmbedding
            (directedMarkedCap D w : PowerSeries PhysicalCoframeField) *
          PowerSeries.map positiveRawEmbedding
            (directedMarkedCap D' w : PowerSeries PhysicalCoframeField)) i) ∧
      (r (Fin.last w)).eval α =
        (directedMarkedCapCenter D w α).coeff 0 * (directedMarkedCapCenter D' w α).coeff 0 := by
  refine ⟨fun i => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (w - i.val),
    capGaugePoly D α x.1 * capGaugePoly D' α x.2, ?_, ?_⟩
  · intro i
    have hrev : (i.rev : ℕ) = w - i.val := by rw [Fin.val_rev]; omega
    change positiveRawEmbedding (markedCapRawEval w _) =
      PowerSeries.coeff i.rev.val _
    rw [hrev, PowerSeries.coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul, capGaugePoly_eval, capGaugePoly_eval,
      PowerSeries.coeff_map, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe]
  · simp only [Fin.val_last, Nat.sub_self, Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.sum_singleton]
    rw [Polynomial.eval_mul, capGaugePoly_eval_alpha, capGaugePoly_eval_alpha]


/-- **The live-site correction of a pair of readings is a pole tensor with polynomial row.** -/
theorem liveSiteCorrection_eq_poleTensor {D D' : Diagram} {α : markedCapLowerField w}
    (cD : HasPhysicalSquareCutBefore D (w + 1)) (cD' : HasPhysicalSquareCutBefore D' (w + 1))
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hga : Ra.gauge = ordinaryMarkedCapUnit D w cD) (hgb : Rb.gauge = ordinaryMarkedCapUnit D' w cD')
    (hca : Ra.center = ordinaryMappedCapCenter D w α)
    (hcb : Rb.center = ordinaryMappedCapCenter D' w α) :
    ∃ r : Fin (w + 1) → (markedCapLowerField w)[X],
      noTailTopEval w (r (Fin.last w)) = 1 ∧ (r (Fin.last w)).eval α = 1 ∧
      liveSiteCorrection Ra Rb = poleTensor α r := by
  obtain ⟨r, hr, hr₀⟩ := exists_pole_row D D' α
  have hg : ((mappedReading Ra).gauge : PowerSeries CohField) =
      PowerSeries.map positiveRawEmbedding
        (directedMarkedCap D w : PowerSeries PhysicalCoframeField) := by
    change PowerSeries.map positiveRawEmbedding (Ra.gauge : PowerSeries PhysicalCoframeField) = _
    rw [hga]
    rfl
  have hg' : ((mappedReading Rb).gauge : PowerSeries CohField) =
      PowerSeries.map positiveRawEmbedding
        (directedMarkedCap D' w : PowerSeries PhysicalCoframeField) := by
    change PowerSeries.map positiveRawEmbedding (Rb.gauge : PowerSeries PhysicalCoframeField) = _
    rw [hgb]
    rfl
  have hrow : (fun i => noTailTopEval w (r i)) =
      coframeRow w (((mappedReading Ra).gauge : PowerSeries CohField) *
        ((mappedReading Rb).gauge : PowerSeries CohField)) := by
    funext i
    rw [hg, hg']
    exact hr i
  have hlast : noTailTopEval w (r (Fin.last w)) = 1 := by
    have h := congrFun hrow (Fin.last w)
    rw [h]
    change PowerSeries.coeff (Fin.last w).rev.val
      (((mappedReading Ra).gauge : PowerSeries CohField) *
        ((mappedReading Rb).gauge : PowerSeries CohField)) = 1
    rw [Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, (mappedReading Ra).unit_gauge, (mappedReading Rb).unit_gauge, one_mul]
  have hc0 : ∀ (E : Diagram) (R : OrdinaryBalancedReading (rawBeforePole w)
      (ordinaryBalancedRaw w α)), R.center = ordinaryMappedCapCenter E w α →
      (directedMarkedCapCenter E w α).coeff 0 = 1 := by
    intro E R hc
    have h := R.unit_center
    rw [hc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    unfold ordinaryMappedCapCenter at h
    rw [Polynomial.coeff_coe, Polynomial.coeff_map] at h
    exact (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
      (h.trans (map_one _).symm)
  refine ⟨r, hlast, ?_, ?_⟩
  · rw [hr₀, hc0 D Ra hca, hc0 D' Rb hcb, one_mul]
  · unfold liveSiteCorrection poleTensor
    have hχ : noTailTopEval w (X - C α) = positiveRawEmbedding (ordinaryBalancedRaw w α) := by
      change positiveRawEmbedding (markedCapRawEval w (X - C α)) = _
      have hα' : markedCapRawEval w (C α) =
          algebraMap (markedCapLowerField w) PhysicalCoframeField α :=
        Polynomial.aeval_C (physicalCoframeLetters w) α
      have hX : markedCapRawEval w X = physicalCoframeLetters w := Polynomial.aeval_X _
      rw [map_sub, hα', hX]
      rfl
    rw [hχ, hrow]

end Pole

end SkewRestorationBash
