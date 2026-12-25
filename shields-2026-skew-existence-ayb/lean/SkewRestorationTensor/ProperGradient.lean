/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ProperGradient.lean (cited tensor)
import SkewRestorationTensor.NeutralContinuation

/-!
# The gradient of the actual terminal monic

Formalizes both identities of `eq:gradient` in `subsec:proper`, coefficientwise through the
physical degree. Hall directions are constructed on the complete-letter field.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries
open NeutralContinuation

/-- The top coefficient of the actual paired weight is the proper terminal monic. -/
theorem proper_weight_top {n : ℕ} (P : Profile n) :
    coeff (Prof.span P) (properWeight (Prof.properPaddedInverse P) jtSeries) =
      coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  unfold properWeight wOf
  rw [mul_comm (unitU _ (Prof.properPaddedInverse P) jtSeries)]
  exact coeff_W_eq_chi (Prof.isPaddedInverse_properPaddedInverse P)
    (Prof.properPadded_last_notMem P)

/-- The other coefficients of the paired weight are the positive Hall derivatives of the
terminal monic, in reverse order. -/
theorem proper_weight_hall_coeff {n : ℕ} (P : Profile n) {j : ℕ}
    (hj : 0 < j) (hjm : j ≤ Prof.span P) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let D := extendDer (variationDer j (m + 1))
    coeff (m - j) (properWeight L jtSeries) =
      D (coeff m (valueV m L jtSeries)) := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let D := extendDer (variationDer j (m + 1))
  let f := (PowerSeries.X : LambdaField⟦X⟧) ^ j
  let G := gOf m jtSeries L
  have hD := isVariation_variationDer j (m + 1) hj
  change coeff (m - j) (properWeight L jtSeries) = D (coeff m (valueV m L jtSeries))
  rw [derivation_chi_toeplitz D (Prof.isPaddedInverse_properPaddedInverse P)]
  change coeff (m - j) (properWeight L jtSeries) = coeff m (G * serD D jtSeries)
  rw [coeff_mul_congr_right (a := G) (b' := jtSeries * f) (fun k hk => hD k (by omega)) le_rfl,
    ← mul_assoc, show G * jtSeries = properWeight L jtSeries by
      simp only [G, gOf, properWeight, wOf]; ring,
    coeff_mul_X_pow', ite_eq_left hjm]

/-- The paired response is the input minus the log derivative of the paired weight. The result
is coefficientwise on the actual board and applies to every positive-order input. -/
theorem proper_paired_gradient_readout {n : ℕ} (P : Profile n) (f : LambdaField⟦X⟧)
    (hf : coeff 0 f = 0) :
    let m := Prof.span P
    let L := Prof.properPaddedInverse P
    let D := properDirection (m + 1) f
    let W := properWeight L jtSeries
    Through m (W⁻¹ * serD D W) (f - properPairedResponse L jtSeries f) := by
  let m := Prof.span P
  let L := Prof.properPaddedInverse P
  let D := properDirection (m + 1) f
  let W := properWeight L jtSeries
  have hD := properDirection_isVariation (m + 1) hf
  have hHall : Through m (serD D jtSeries) (jtSeries * f) := fun k hk => hD k (by omega)
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have h0 := Prof.properPadded_zero_notMem P
  have hlast := Prof.properPadded_last_notMem P
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have he := proper_paired_hall_derivative D hL h0 hlast hH hHall
  have hL' := hL.antiT
  rw [antiT_mulMat] at hL'
  have h0' : (0 : Fin (m + 1)) ∉
      (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]
    simpa using hlast
  have hW : constantCoeff W ≠ 0 := constantCoeff_wOf hH
    (by rw [constantCoeff_unitU _ _ (hL.row_eq_zero _ h0)]; exact one_ne_zero)
    (by rw [constantCoeff_unitU _ _ (hL'.row_eq_zero _ h0')]; exact one_ne_zero)
  exact ((Through.refl W⁻¹).mul he).trans (Through.of_eq (by
    change W⁻¹ * (W * (f - properPairedResponse L jtSeries f)) = _
    rw [← mul_assoc, PowerSeries.inv_mul_cancel W hW, one_mul]))

end SkewRestorationTensor
