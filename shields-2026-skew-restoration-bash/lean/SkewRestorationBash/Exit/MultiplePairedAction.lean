/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.InverseDerivative

/-!
# The paired normalized action of two readings is the log derivative of the product coframe

For one reading with moving gauge `G`, the normalized inverse applied to the derivative column
`(∂H) e` is the connection `G⁻¹ ∂G` applied to `e`
(`normalized_creation_column_derivative`).  The connection of a product of commuting gauges is the
sum of the connections.  So the paired action `(Q₁ + Q₂) v` of two readings depends only on the
product `G₁ G₂` of their gauges, and two pairs of readings whose gauge products differ by a unit
fixed by the spectator derivation have the same paired action.  This is the algebra of
`eq:packed-intervals-P`: the individual coframes need not be coarse-only, only the product of the
two.
-/

open scoped Matrix

namespace SkewRestorationBash

section Paired

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι K

/-- The connection `G⁻¹ ∂G` of a moving gauge. -/
def gaugeConnection (d : Derivation R K K) (G : Matˣ) : Mat :=
  (↑G⁻¹ : Mat) * matrixDerivative d (↑G : Mat)

theorem gauge_connection_mul (d : Derivation R K K) (A B : Matˣ)
    (h : Commute (B : Mat) (gaugeConnection d A)) :
    gaugeConnection d (A * B) = gaugeConnection d A + gaugeConnection d B := by
  have hB : (↑B⁻¹ : Mat) * (gaugeConnection d A * (B : Mat)) = gaugeConnection d A := by
    rw [← h.eq, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hA : (↑A⁻¹ : Mat) * ((A : Mat) * matrixDerivative d (B : Mat)) =
      matrixDerivative d (B : Mat) := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  unfold gaugeConnection at hB ⊢
  rw [Units.val_mul, mul_inv_rev, matrix_derivative_mul, Units.val_mul]
  calc _ = (↑B⁻¹ : Mat) * (((↑A⁻¹ : Mat) * matrixDerivative d (↑A : Mat)) * (B : Mat)) +
        (↑B⁻¹ : Mat) * ((↑A⁻¹ : Mat) * ((A : Mat) * matrixDerivative d (↑B : Mat))) := by
          simp only [Units.val_inv_eq_inv_val, Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by rw [hB, hA]

theorem gauge_connection_mul_fixed (d : Derivation R K K) (G U : Matˣ)
    (hU : matrixDerivative d (U : Mat) = 0) (h : Commute (U : Mat) (gaugeConnection d G)) :
    gaugeConnection d (G * U) = gaugeConnection d G := by
  have hc : (↑U⁻¹ : Mat) * (gaugeConnection d G * (U : Mat)) = gaugeConnection d G := by
    rw [← h.eq, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  unfold gaugeConnection at hc ⊢
  rw [Units.val_mul, mul_inv_rev, matrix_derivative_mul, hU, Matrix.mul_zero, add_zero,
    Units.val_mul]
  rw [← hc]
  simp only [Units.val_inv_eq_inv_val, Matrix.mul_assoc]

/-- One reading: the normalized action on the derivative column is the connection on `e`. -/
theorem normalized_action_eq_connection (d : Derivation R K K) (G : Matˣ) (P H : Mat)
    (e : ι → K) (he : columnDerivative d e = 0)
    (hP : matrixDerivative d P = P * matrixDerivative d H * P)
    (hG : (↑G : Mat) *ᵥ e = creationColumn P H e)
    (hComm : Commute (G : Mat) (matrixDerivative d H)) :
    normalizedInverse G P *ᵥ (matrixDerivative d H *ᵥ e) = gaugeConnection d G *ᵥ e := by
  rw [← normalized_creation_column_derivative d G P H e he hP hG hComm, ← hG,
    column_derivative_mulVec, he, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]
  rfl

/-- **Paired reference action.**  Two readings and two reference readings whose gauge products
differ by a unit fixed by the derivation have the same paired normalized action on the derivative
column. -/
theorem normalized_pair_direction_eq_of_fixed_product_quotient (d : Derivation R K K)
    (G₁ G₂ G₁' G₂' U : Matˣ) (P₁ P₂ P₁' P₂' H : Mat) (e : ι → K)
    (hprod : G₁ * G₂ = G₁' * G₂' * U) (hU : matrixDerivative d (U : Mat) = 0)
    (he : columnDerivative d e = 0)
    (hP₁ : matrixDerivative d P₁ = P₁ * matrixDerivative d H * P₁)
    (hP₂ : matrixDerivative d P₂ = P₂ * matrixDerivative d H * P₂)
    (hP₁' : matrixDerivative d P₁' = P₁' * matrixDerivative d H * P₁')
    (hP₂' : matrixDerivative d P₂' = P₂' * matrixDerivative d H * P₂')
    (hR₁ : (↑G₁ : Mat) *ᵥ e = creationColumn P₁ H e)
    (hR₂ : (↑G₂ : Mat) *ᵥ e = creationColumn P₂ H e)
    (hR₁' : (↑G₁' : Mat) *ᵥ e = creationColumn P₁' H e)
    (hR₂' : (↑G₂' : Mat) *ᵥ e = creationColumn P₂' H e)
    (hH₁ : Commute (G₁ : Mat) (matrixDerivative d H))
    (hH₂ : Commute (G₂ : Mat) (matrixDerivative d H))
    (hH₁' : Commute (G₁' : Mat) (matrixDerivative d H))
    (hH₂' : Commute (G₂' : Mat) (matrixDerivative d H))
    (hc : Commute (G₂ : Mat) (gaugeConnection d G₁))
    (hc' : Commute (G₂' : Mat) (gaugeConnection d G₁'))
    (hcU : Commute (U : Mat) (gaugeConnection d (G₁' * G₂'))) :
    (normalizedInverse G₁ P₁ + normalizedInverse G₂ P₂) *ᵥ (matrixDerivative d H *ᵥ e) =
      (normalizedInverse G₁' P₁' + normalizedInverse G₂' P₂') *ᵥ (matrixDerivative d H *ᵥ e) := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec,
    normalized_action_eq_connection d G₁ P₁ H e he hP₁ hR₁ hH₁,
    normalized_action_eq_connection d G₂ P₂ H e he hP₂ hR₂ hH₂,
    normalized_action_eq_connection d G₁' P₁' H e he hP₁' hR₁' hH₁',
    normalized_action_eq_connection d G₂' P₂' H e he hP₂' hR₂' hH₂',
    ← Matrix.add_mulVec, ← Matrix.add_mulVec, ← gauge_connection_mul d G₁ G₂ hc,
    ← gauge_connection_mul d G₁' G₂' hc', ← gauge_connection_mul_fixed d (G₁' * G₂') U hU hcU,
    hprod]

end Paired

end SkewRestorationBash
