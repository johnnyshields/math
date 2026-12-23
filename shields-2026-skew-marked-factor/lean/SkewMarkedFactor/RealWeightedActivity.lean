/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.DiscreteEulerSign
import SkewMarkedFactor.WeightedScalarExtension

/-!
# Real weighted activity of a discrete interior

«Discrete interiors at a common period» (`sec:discrete`, `prop:weighted-activity`).
-/

namespace SkewMarkedFactor
open Gluing MvPolynomial

/-- Both activity conclusions on the real scalar extension of the actual skew Schur function. -/
theorem discrete_weighted_activity_real {D : Diagram} (hD : IsConnectedSkew D)
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty) {p ρ : ℝ}
    (hρ : 0 < ρ) (hρp : ρ < p) :
    (mixedOneOver p ρ)^[D.card] (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D)) ≠ 0 ∧
      ∃ a b : ℝ, a ≠ 0 ∧
        (mixedOneOver p ρ)^[D.card - 2] (MvPolynomial.map (algebraMap ℚ ℝ) (cellSchur D)) =
          C a * X 2 + C b * X 1 ^ 2 := by
  have hp := hρ.trans hρp
  have hx₀ : 0 < ρ / p := div_pos hρ hp
  have hx₁ : ρ / p < 1 := (div_lt_one hp).mpr hρp
  have hD' := isConnectedSkew_transpose hD
  have hI' := (discreteInterior_transpose D).mpr hI
  have hN' : (southeastInterior (transpose D)).Nonempty := by
    rw [southeastInterior_transpose]
    exact hN.image _
  have h₁ : specAlgReal (-(ρ / p)) (cellSchur (transpose D)) ≠ 0 :=
    discrete_negative_specialization_ne_zero_real hD' hI' hx₀ hx₁
  have h₂ : specAlgReal (-(ρ / p)) (Edd (cellSchur (transpose D))) ≠ 0 :=
    discrete_negative_euler_ne_zero_real hD' hI' hN' hx₀ hx₁
  have hcard : (transpose D).card = D.card := Finset.card_image_of_injective _
    (fun _ _ he => by simpa only [Prod.swap_swap] using congrArg Prod.swap he)
  have hω : schurInvolution (cellSchur (transpose D)) = cellSchur D := by
    rw [cellSchur_transpose, schurInvolution_involutive]
  have hn : D.card - 2 + 2 = D.card := Nat.sub_add_cancel
    ((by decide : 2 ≤ 4).trans (four_le_card_of_interior hD.1 hN))
  have hqt : IsWeightedHomogeneous degWeight (cellSchur (transpose D)) (D.card - 2 + 2) := by
    simpa only [hn, hcard] using isWeightedHomogeneous_cellSchur hD'.1
  have hqω : IsWeightedHomogeneous degWeight (schurInvolution (cellSchur (transpose D)))
      (D.card - 2 + 2) := by
    rw [hω, hn]
    exact isWeightedHomogeneous_cellSchur hD.1
  simpa only [hω, hn] using
    real_mixed_activity_from_negative (n := D.card - 2) hp.ne' hqt hqω h₁ h₂

end SkewMarkedFactor
