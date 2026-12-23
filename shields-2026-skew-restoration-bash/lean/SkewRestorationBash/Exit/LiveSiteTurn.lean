/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteLastTurned
import SkewRestorationBash.Exit.ReadingTurn
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPairSumChain

/-!
# The ends of the four paths of the two-cap energy

For the readings of the two actual caps of an ordinary original, mapped to the coherent field, the
first window of the padded whole is the normalized cap inverse `I`, the last window is `Z - C`, the
cap inverse is the zero reference minus the initial correction `A`, and the terminal correction is
the frame turn of the initial correction of the opposite reading.  The window `H 0 = I R`,
`H M = Z R - C R` of the consumer follow, for the forward whole and for its half-turn.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Turn

variable {w : ℕ}

theorem ordinaryCapTurn_map {K K' : Type*} [Field K] [Field K'] (f : K →+* K')
    (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapTurn (M.map f) = (ordinaryCapTurn M).map f := by
  ext i j
  simp [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply]

/-- **The turn identities of a pair of readings survive the image in the coherent field.** -/
theorem mapped_reading_turn_correction (hw : 0 < w) {α : markedCapLowerField w}
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
    (hLeft : Ra.left = Rb.center) (hLeftOpp : Rb.left = Ra.center)
    (hL : ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse)
    (hZ : ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse)
    (hL' : ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse)
    (hZ' : ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0)
    (hquad' : ∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) :
    let R := Ra.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let R' := Rb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)
    let ρ := coframeRow w ((R.gauge : PowerSeries CohField) * (R'.gauge : PowerSeries CohField))
    let ZR := R.normalized R.zero.physicalInverse
    let ZR' := R'.normalized R'.zero.physicalInverse
    let ψ := ordinaryCapFrameTurn R.gauge R'.gauge
    R.normalized R.cap.physicalInverse =
        ZR - Matrix.vecMulVec (Pi.single 0 1) ((Pi.single 0 1) ᵥ* ZR) ∧
      R'.normalized R'.cap.physicalInverse =
        ZR' - Matrix.vecMulVec (Pi.single 0 1) ((Pi.single 0 1) ᵥ* ZR') ∧
      Matrix.vecMulVec (ZR *ᵥ (Pi.single (Fin.last w) 1)) ρ =
        ψ (Matrix.vecMulVec (Pi.single 0 1) ((Pi.single 0 1) ᵥ* ZR')) ∧
      Matrix.vecMulVec (ZR' *ᵥ (Pi.single (Fin.last w) 1)) ρ =
        ψ (Matrix.vecMulVec (Pi.single 0 1) ((Pi.single 0 1) ᵥ* ZR)) ∧
      ψ ZR' = ZR ∧ ψ ZR = ZR' := by
  intro R R' ρ ZR ZR' ψ
  have hχ : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0 := balancedRaw_embed_ne_zero hw α
  have hmapt (B C : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
      (h : ordinaryCapTurn C.live.physicalInverse = B.live.physicalInverse) :
      ordinaryCapTurn ((C.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).live.physicalInverse) =
        (B.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).live.physicalInverse := by
    change ordinaryCapTurn ((C.live.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (B.live.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [OrdinaryGapBoard.mapBy_physicalInverse, OrdinaryGapBoard.mapBy_physicalInverse,
      ordinaryCapTurn_map, h]
  have hmapz (B C : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
      (h : ordinaryCapTurn C.zero.physicalInverse = B.zero.physicalInverse) :
      ordinaryCapTurn ((C.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).zero.physicalInverse) =
        (B.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
          (one_tail_raw_before_pole_map w)).zero.physicalInverse := by
    change ordinaryCapTurn ((C.zero.mapBy positiveRawEmbedding
        (one_tail_raw_before_pole_map w)).physicalInverse) =
      (B.zero.mapBy positiveRawEmbedding (one_tail_raw_before_pole_map w)).physicalInverse
    rw [OrdinaryGapBoard.mapBy_physicalInverse, OrdinaryGapBoard.mapBy_physicalInverse,
      ordinaryCapTurn_map, h]
  have hq (a b : PowerSeries PhysicalCoframeField)
      (h : ∀ n ≤ w, PowerSeries.coeff n (a * b) = 0) :
      ∀ n ≤ w, PowerSeries.coeff n (PowerSeries.map positiveRawEmbedding a *
        PowerSeries.map positiveRawEmbedding b) = 0 := by
    intro n hn
    rw [← map_mul, PowerSeries.coeff_map, h n hn, map_zero]
  have hRR := hmapz Ra Rb hZ
  have hRR' := hmapz Rb Ra hZ'
  have hLm := hmapt Ra Rb hL
  have hLm' := hmapt Rb Ra hL'
  have hqm := hq _ _ hquad
  have hqm' := hq _ _ hquad'
  have hLe := congrArg (PowerSeries.map (positiveRawEmbedding : PhysicalCoframeField →+* CohField))
    hLeft
  have hLeo := congrArg (PowerSeries.map (positiveRawEmbedding : PhysicalCoframeField →+* CohField))
    hLeftOpp
  have h1 := reading_turn_correction R R' hχ hLe hLeo hLm hRR hLm' hRR' hqm hqm'
  have h2 := reading_turn_correction R' R hχ hLeo hLe hLm' hRR' hLm hRR hqm' hqm
  have hρ : coframeRow w ((R'.gauge : PowerSeries CohField) * (R.gauge : PowerSeries CohField)) =
      ρ := by
    rw [mul_comm]
  have hZ1 : ψ ZR' = ZR := reading_zero_frame_turn R R' hRR
  refine ⟨h1.1, h2.1, h1.2, ?_, hZ1, ?_⟩
  · have := h2.2
    rw [hρ, frame_turn_comm R'.gauge R.gauge] at this
    exact this
  · rw [← hZ1]
    exact frame_turn_frame_turn R.gauge R'.gauge ZR'

end Turn

end SkewRestorationBash
