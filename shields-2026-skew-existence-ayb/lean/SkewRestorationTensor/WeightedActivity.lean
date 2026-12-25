/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/WeightedActivity.lean (cited tensor)
import SkewMarkedFactor.DiscreteEulerSign
import SkewMarkedFactor.WeightedScalarExtension

/-!
# Weighted activity for discrete interiors

Both real mixed-operator activity signals hold for every connected discrete
interior of area at least two, including an empty interior.
-/

namespace SkewRestorationTensor

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The actual negatively specialized Euler polynomial has the prescribed
strict sign, including for an empty interior. -/
theorem discrete_euler_positive_real_area_two {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < (-1 : ℝ) ^ (numRows D + (southeastInterior D).card) *
      specAlgReal (-x) (Edd (cellSchur D)) :=
  discrete_negative_euler_area_two_posOver hD hI harea hx0 hx1

/-- The actual negatively specialized Euler polynomial does not vanish, even
when the discrete interior is empty. -/
theorem discrete_euler_nonzero_real_area_two {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    specAlgReal (-x) (Edd (cellSchur D)) ≠ 0 :=
  discrete_negative_euler_area_two_ne_zeroOver hD hI harea hx0 hx1

/-- Both mixed mode-one activity signals for an actual connected skew diagram
of area at least two and arbitrary discrete interior. -/
theorem discrete_weighted_activity_real_area_two {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {p ρ : ℝ} (hρ : 0 < ρ) (hρp : ρ < p) :
    (mixedOneOver p ρ)^[D.card] (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D)) ≠ 0 ∧
      ∃ a b : ℝ, a ≠ 0 ∧
        (mixedOneOver p ρ)^[D.card - 2]
            (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D)) =
          C a * X 2 + C b * X 1 ^ 2 := by
  have hp : 0 < p := hρ.trans hρp
  have hx0 : 0 < ρ / p := div_pos hρ hp
  have hx1 : ρ / p < 1 := (div_lt_one hp).mpr hρp
  have hDt : IsConnectedSkew (transpose D) := isConnectedSkew_transpose hD
  have hIt : DiscreteInterior (transpose D) := (discreteInterior_transpose D).mpr hI
  have hcard : (transpose D).card = D.card := Finset.card_image_of_injective _
    (fun _ _ he => by simpa only [Prod.swap_swap] using congrArg Prod.swap he)
  have hareaT : 2 ≤ (transpose D).card := by rw [hcard]; exact harea
  have hSchur : specAlgReal (-(ρ / p)) (cellSchur (transpose D)) ≠ 0 :=
    discrete_negative_specialization_ne_zero_real hDt hIt hx0 hx1
  have hEuler : specAlgReal (-(ρ / p)) (Edd (cellSchur (transpose D))) ≠ 0 :=
    discrete_euler_nonzero_real_area_two hDt hIt hareaT hx0 hx1
  have hω : schurInvolution (cellSchur (transpose D)) = cellSchur D := by
    rw [cellSchur_transpose, schurInvolution_involutive]
  have hn : D.card - 2 + 2 = D.card := Nat.sub_add_cancel harea
  have ht : IsWeightedHomogeneous degWeight (cellSchur (transpose D)) (D.card - 2 + 2) := by
    simpa only [hn, hcard] using isWeightedHomogeneous_cellSchur hDt.1
  have htω : IsWeightedHomogeneous degWeight (schurInvolution (cellSchur (transpose D)))
      (D.card - 2 + 2) := by
    rw [hω, hn]
    exact isWeightedHomogeneous_cellSchur hD.1
  simpa only [hω, hn] using
    real_mixed_activity_from_negative (n := D.card - 2) hp.ne' ht htω hSchur hEuler

/-- The two activity signals, with the second stated as the literal `h₂`
monomial coefficient. -/
theorem discrete_weighted_activity_real_coeff {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {p ρ : ℝ} (hρ : 0 < ρ) (hρp : ρ < p) :
    (mixedOneOver p ρ)^[D.card] (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D)) ≠ 0 ∧
      ((mixedOneOver p ρ)^[D.card - 2]
        (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D))).coeff
          (Finsupp.single (2 : ℕ+) 1) ≠ 0 := by
  obtain ⟨ht, a, b, ha, he⟩ :=
    discrete_weighted_activity_real_area_two hD hI harea hρ hρp
  refine ⟨ht, ?_⟩
  have hc : ((mixedOneOver p ρ)^[D.card - 2]
      (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D))).coeff (Finsupp.single 2 1) = a := by
    simpa [MvPolynomial.coeff_single_X_pow] using
      congrArg (fun F : MvPolynomial ℕ+ ℝ => F.coeff (Finsupp.single 2 1)) he
  rw [hc]
  exact ha

/-- The rational activity data used by the mixed selectors, also for an empty discrete interior. -/
theorem discrete_weighted_selector_activity {D : Diagram}
    (hD : IsConnectedSkew D) (hI : DiscreteInterior D) (harea : 2 ≤ D.card)
    {p a : ℚ} (hp : 0 < p) (ha : 0 < a) (hap : a < p) :
    powerSumSpecialize (a / p) (cellSchur D) ≠ 0 ∧
      ∃ u v : ℚ, u ≠ 0 ∧
        (mixedOp p a 1)^[D.card - 2] (cellSchur D) = C u * hPos 2 + C v * hPos 1 ^ 2 := by
  have hx0 : 0 < a / p := div_pos ha hp
  have hx1 : a / p < 1 := (div_lt_one hp).mpr hap
  have hDt := isConnectedSkew_transpose hD
  have hIt := (discreteInterior_transpose D).mpr hI
  have hcard : (transpose D).card = D.card := Finset.card_image_of_injective _
    (fun _ _ e => by simpa only [Prod.swap_swap] using congrArg Prod.swap e)
  have hA := discrete_negative_specialization_ne_zero hDt hIt hx0 hx1
  have hB := discrete_negative_euler_area_two_ne_zeroOver hDt hIt (hcard.symm ▸ harea) hx0 hx1
  rw [specAlg_apply, ← neg_div] at hA
  have hB' : powerSumSpecialize (-a / p) (Edd (cellSchur (transpose D))) ≠ 0 := by
    rw [neg_div, ← specAlg_apply]
    exact hB
  exact cellSchur_activity_of_negative hD harea p a hp.ne' hA hB'

end SkewRestorationTensor
