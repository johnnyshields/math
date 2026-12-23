/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymRow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOutgoing
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTransfer

/-!
# The common outgoing row of the two paired readings, in the original field

The two readings have the same outgoing matrix at the tensor row, and the tensor row is the image
of a polynomial row.  Both statements are carried to the original field.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewAreaInduction (PhysicalCoframeField)
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)

theorem paired_outgoing_exists {H : Diagram} (hw : 0 < w) (α : Low)
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w : Matrix Seat Seat PhysicalCoframeField)
      (ordinaryBalancedRaw w α))
    (hL : Ra.left = Rb.center) (hL' : Rb.left = Ra.center)
    (htL : ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse)
    (htZ : ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse)
    (htL' : ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse)
    (htZ' : ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0)
    (hquad' : ∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0)
    (hcA : Ra.center = ordinaryMappedCapCenter H w α) (hsA : Ra.slope = ordinaryMappedCapSlope H w)
    (hcB : Rb.center = ordinaryMappedCapCenter (rotate H) w α)
    (hsB : Rb.slope = ordinaryMappedCapSlope (rotate H) w) :
    ∃ (r : Seat → Low[X]) (R : Matrix Seat Seat CohField),
      (fun i => noTailTopEval w (r i)) (Fin.last w) = 1 ∧ (r (Fin.last w)).eval α = 1 ∧
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : CohField)) (fun i => noTailTopEval w (r i)) *
          ordinaryStrideShift CohField (w + 1) w *
          (Ra.normalized Ra.zero.physicalInverse).map positiveRawEmbedding +
        Matrix.vecMulVec (Pi.single (0 : Seat) (1 : CohField)) (fun i => noTailTopEval w (r i)) *
          Shields.toeplitzLower (columnCoefficients
            ((Ra.normalized Ra.zero.physicalInverse).map positiveRawEmbedding *ᵥ
              (Pi.single (Fin.last w) (1 : CohField) : Seat → CohField))) (w + 1) = R ∧
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : CohField)) (fun i => noTailTopEval w (r i)) *
          ordinaryStrideShift CohField (w + 1) w *
          (Rb.normalized Rb.zero.physicalInverse).map positiveRawEmbedding +
        Matrix.vecMulVec (Pi.single (0 : Seat) (1 : CohField)) (fun i => noTailTopEval w (r i)) *
          Shields.toeplitzLower (columnCoefficients
            ((Rb.normalized Rb.zero.physicalInverse).map positiveRawEmbedding *ᵥ
              (Pi.single (Fin.last w) (1 : CohField) : Seat → CohField))) (w + 1) = R := by
  obtain ⟨r, hr, hr₀⟩ := tensor_row_exists α Ra Rb hcA hsA hcB hsB
  have hχ : ordinaryBalancedRaw w α ≠ 0 := by
    have : ordinaryBalancedRaw w α = markedCapRawEval w (X - C α) := by
      simp [markedCapRawEval, ordinaryBalancedRaw]
    rw [this]
    exact (map_ne_zero_iff _ (marked_cap_raw_eval_injective hw)).mpr (Polynomial.X_sub_C_ne_zero α)
  have hcommon := frame_common_outgoing Ra Rb hχ hL hL' htL htZ htL' htZ' hquad hquad'
  dsimp only at hcommon
  let ρ : Seat → PhysicalCoframeField := coframeRow w ((Ra.gauge : PowerSeries PhysicalCoframeField) *
    (Rb.gauge : PowerSeries PhysicalCoframeField))
  have hρ : (fun i => noTailTopEval w (r i)) = fun i => positiveRawEmbedding (ρ i) := by
    funext i
    exact congrArg positiveRawEmbedding (hr i)
  have hρ1 : ρ (Fin.last w) = 1 := by
    have h : PowerSeries.coeff 0 ((Ra.gauge : PowerSeries PhysicalCoframeField) *
        (Rb.gauge : PowerSeries PhysicalCoframeField)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Ra.unit_gauge, Rb.unit_gauge,
        one_mul]
    simpa [ρ, coframeRow, coframeColumn, Fin.rev_last] using h
  obtain ⟨LA, hLA⟩ : ∃ LA : Matrix Seat Seat PhysicalCoframeField,
      Matrix.vecMulVec (Pi.single (0 : Seat) (1 : PhysicalCoframeField)) ρ *
          ordinaryStrideShift PhysicalCoframeField (w + 1) w *
          Ra.normalized Ra.zero.physicalInverse +
        Matrix.vecMulVec (Pi.single (0 : Seat) (1 : PhysicalCoframeField)) ρ *
          Shields.toeplitzLower (columnCoefficients
            (Ra.normalized Ra.zero.physicalInverse *ᵥ
              (Pi.single (Fin.last w) (1 : PhysicalCoframeField) : Seat → PhysicalCoframeField)))
            (w + 1) = LA := ⟨_, rfl⟩
  have hA := frame_outgoing_map positiveRawEmbedding ρ (Ra.normalized Ra.zero.physicalInverse)
    LA hLA
  have hB := frame_outgoing_map positiveRawEmbedding ρ (Rb.normalized Rb.zero.physicalInverse)
    LA (hcommon.symm.trans hLA)
  refine ⟨r, LA.map positiveRawEmbedding, ?_, hr₀, ?_, ?_⟩
  · rw [hρ]; simp only [hρ1, map_one]
  · rw [hρ]; exact hA
  · rw [hρ]; exact hB

end SkewRestorationBash
