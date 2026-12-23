/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedCalibration

/-!
# Reflection of the normalized inverses of a pair of readings

The frame turn by the two cap gauges of a pair of readings carries the normalized inverse of a raw
inverse in the opposite reading to the normalized turn of that raw inverse in the own reading.
Together with the turn identities of the paired live and zero references, it identifies the frame
turn of each reading's zero and live reference with the other reading's.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

/-- The frame turn of the opposite reading's normalization is the own normalization of the turn. -/
theorem reading_frame_turn_normalized {H H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ χ' : K}
    (R : OrdinaryBalancedReading H χ) (R' : OrdinaryBalancedReading H' χ')
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapFrameTurn R.gauge R'.gauge (R'.normalized P) = R.normalized (ordinaryCapTurn P) := by
  unfold OrdinaryBalancedReading.normalized
  exact ordinary_cap_frame_turn_normalized R.gauge R'.gauge P

/-- The frame turn of the opposite zero reference is the own zero reference. -/
theorem reading_zero_frame_turn {H H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ χ' : K}
    (R : OrdinaryBalancedReading H χ) (R' : OrdinaryBalancedReading H' χ')
    (h : ordinaryCapTurn R'.zero.physicalInverse = R.zero.physicalInverse) :
    ordinaryCapFrameTurn R.gauge R'.gauge (R'.normalized R'.zero.physicalInverse) =
      R.normalized R.zero.physicalInverse := by
  rw [reading_frame_turn_normalized, h]

/-- The frame turn of the opposite live reference is the own live reference. -/
theorem reading_live_frame_turn {H H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ χ' : K}
    (R : OrdinaryBalancedReading H χ) (R' : OrdinaryBalancedReading H' χ')
    (h : ordinaryCapTurn R'.live.physicalInverse = R.live.physicalInverse) :
    ordinaryCapFrameTurn R.gauge R'.gauge (R'.normalized R'.live.physicalInverse) =
      R.normalized R.live.physicalInverse := by
  rw [reading_frame_turn_normalized, h]

theorem reading_frame_turn_sub {K : Type*} [Field K] {w : ℕ} (g h : (PowerSeries K)ˣ)
    (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    ordinaryCapFrameTurn g h (A - B) = ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
  unfold ordinaryCapFrameTurn
  have : ordinaryCapTurn (A - B) = ordinaryCapTurn A - ordinaryCapTurn B := rfl
  rw [this, Matrix.mul_sub, Matrix.sub_mul]

/-- **The reflection of the initial correction is the terminal correction.**  For a pair of readings
satisfying the hypotheses of `ordinary_balanced_reference_EBC` in both directions, the initial
correction `e₀ ⊗ (e₀ Z)` of the opposite reading turns by the frame turn into the terminal
correction `(Z e_w) ⊗ ρ` of the own reading, and the own cap is the zero minus that correction. -/
theorem reading_turn_correction {H H' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading H' χ) (hχ : χ ≠ 0)
    (hLeft : A.left = B.center) (hLeftOpp : B.left = A.center)
    (hL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (hZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hL' : ordinaryCapTurn A.live.physicalInverse = B.live.physicalInverse)
    (hZ' : ordinaryCapTurn A.zero.physicalInverse = B.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0)
    (hquad' : ∀ n ≤ w, PowerSeries.coeff n (B.slope * A.slope) = 0) :
    let ρ := coframeRow w ((A.gauge : PowerSeries K) * (B.gauge : PowerSeries K))
    let ZA := A.normalized A.zero.physicalInverse
    let ZB := B.normalized B.zero.physicalInverse
    A.normalized A.cap.physicalInverse = ZA - Matrix.vecMulVec (Pi.single 0 1) ((Pi.single 0 1) ᵥ* ZA) ∧
    Matrix.vecMulVec (ZA *ᵥ (Pi.single (Fin.last w) 1)) ρ =
      ordinaryCapFrameTurn A.gauge B.gauge
        (Matrix.vecMulVec (Pi.single 0 1) ((Pi.single 0 1) ᵥ* ZB)) := by
  intro ρ ZA ZB
  obtain ⟨hIA, hJ, -, -⟩ := ordinary_balanced_reference_EBC A B hχ hLeft hLeftOpp hL hZ hquad
  obtain ⟨hIB, -, -, -⟩ := ordinary_balanced_reference_EBC B A hχ hLeftOpp hLeft hL' hZ' hquad'
  refine ⟨hIA, ?_⟩
  have h1 : ordinaryCapFrameTurn A.gauge B.gauge (B.normalized B.cap.physicalInverse) =
      A.normalized (ordinaryCapTurn B.cap.physicalInverse) := reading_frame_turn_normalized A B _
  have h2 : ordinaryCapFrameTurn A.gauge B.gauge ZB = ZA := reading_zero_frame_turn A B hZ
  rw [hIB, reading_frame_turn_sub, h2] at h1
  exact ((sub_right_inj).mp (h1.trans hJ)).symm

end SkewRestorationBash
