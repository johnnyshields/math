/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteComp
import SkewRestorationBash.Exit.LiveSiteTurn

/-!
# The composition identities of a pair of mapped readings

For the pair of readings of a pair of actual caps, mapped to the coherent field, the cap-product
row of the gauges times the marked multiplier of the terminal column of one zero reference is the
initial row of the zero reference of the other.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section CompReadings

variable {w : ℕ}

/-- **The composition identities of the pair.** -/
theorem mapped_reading_comp (hw : 0 < w) {α : markedCapLowerField w}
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
    ρ ᵥ* balancedMarkedMultiplier (ZR *ᵥ Pi.single (Fin.last w) 1) =
        (Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* ZR' ∧
      ρ ᵥ* balancedMarkedMultiplier (ZR' *ᵥ Pi.single (Fin.last w) 1) =
        (Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* ZR := by
  intro R R' ρ ZR ZR'
  obtain ⟨-, -, -, -, hψ, hψ'⟩ := mapped_reading_turn_correction hw Ra Rb hLeft hLeftOpp hL hZ hL'
    hZ' hquad hquad'
  have hg : PowerSeries.constantCoeff (R.gauge : PowerSeries CohField) = 1 := R.unit_gauge
  have hh : PowerSeries.constantCoeff (R'.gauge : PowerSeries CohField) = 1 := R'.unit_gauge
  refine ⟨frame_turn_comp R.gauge R'.gauge hg hh ZR' ZR hψ, ?_⟩
  have := frame_turn_comp R'.gauge R.gauge hh hg ZR ZR' (by rw [frame_turn_comm]; exact hψ')
  rwa [mul_comm] at this

end CompReadings

end SkewRestorationBash
