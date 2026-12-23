/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryConnectedHeadResidues

/-!
# The flags of a connected board from its physical coframe

For a connected board with the last column label zero, the interior column positions are the
positions of the nonzero coefficients of the physical coframe, and an interior row position is a
position at which the product of the physical letter series and the coframe has a zero coefficient.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframeLetters
  physicalEmbed physicalCoframe_map physicalEmbed_letter)

variable {r : ℕ}

/-- **The column positions of a connected board are the support of its physical coframe.** -/
theorem tts_colSet_of_physicalCoframe {D : BetaDiagram (r + 1)} (hD : D.Connected) {s : ℕ}
    (hs : 0 < s) : s ∈ colSet D ↔ (physicalCoframe D).coeff s ≠ 0 := by
  rw [← coframe_coeff_ne_zero_iff hD hs, ← physicalCoframe_map D, Polynomial.coeff_map]
  exact map_ne_zero_iff _ physicalEmbed.injective

/-- **The interior row positions of a connected board are the zeros of the numerator.** -/
theorem tts_rowSet_of_physicalCoframe {D : BetaDiagram (r + 1)} (hD : D.Connected) {i : ℕ}
    (h0 : 0 < i) (hM : i < span D) :
    i ∈ rowSet D ↔ PowerSeries.coeff i (seriesOf physicalCoframeLetters *
      (physicalCoframe D : PowerSeries PhysicalCoframeField)) = 0 := by
  rw [← numerator_coeff_eq_zero_iff hD h0 hM]
  have hmap : (PowerSeries.map physicalEmbed) (seriesOf physicalCoframeLetters *
      (physicalCoframe D : PowerSeries PhysicalCoframeField)) =
      (cohLetters 0)⁻¹ • (letterSeries *
        (coframe D : PowerSeries CohField)) := by
    rw [map_mul, ← physicalCoframe_map D]
    have hl : PowerSeries.map physicalEmbed (seriesOf physicalCoframeLetters) =
        (cohLetters 0)⁻¹ • letterSeries := by
      ext k
      simp only [PowerSeries.coeff_map, seriesOf, PowerSeries.coeff_mk, physicalEmbed_letter,
        SkewCoframeRigidity.UnitCase.normLetters_eq, letterSeries, map_smul, smul_eq_mul]
    rw [hl, smul_mul_assoc]
    congr 1
    ext k
    simp [Polynomial.coeff_coe, PowerSeries.coeff_map]
  have hc : (numerator D).coeff i = PowerSeries.coeff i (letterSeries *
      (coframe D : PowerSeries CohField)) := by
    unfold numerator numeratorOf
    rw [PowerSeries.coeff_trunc, if_pos hM]
    rfl
  rw [hc]
  have h2 := congrArg (PowerSeries.coeff i) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul] at h2
  have hne : (cohLetters 0)⁻¹ ≠ 0 := inv_ne_zero SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero
  constructor
  · intro h
    have : physicalEmbed (PowerSeries.coeff i (seriesOf physicalCoframeLetters *
        (physicalCoframe D : PowerSeries PhysicalCoframeField))) = 0 := by rw [h2, h, mul_zero]
    exact physicalEmbed.injective (by rw [this, map_zero])
  · intro h
    rw [h, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hne

end SkewRestorationBash
