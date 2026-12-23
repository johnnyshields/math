/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The paired live-to-zero gaps with an arbitrary zero corner

`ordinary_paired_cleared_zero_gaps` uses the nonspanning hypothesis on the zero boards only to set
their northeast corner to zero.  Here the corner \(z\) of the zero board is a parameter, equal on
the two half-turned boards.  The live-to-zero gap is then
\((-\chi^{-1}-z)\) times the first-row tensor of the pair product, in both directions.  For a
nonspanning zero board \(z=0\) recovers the cleared form.  (`rs:terminal-high-blocks`: "The same
conclusion holds at the zero/zero pair if \(N_0\) is itself connected of full span \(w\)."  For a
spanning zero table \(z=-\chi_0^{-1}\), the negative reciprocal of its monic, so the gap constant
is \(-\chi^{-1}+\chi_0^{-1}\), which vanishes exactly when the two monics coincide.)

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Corner

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single 0 1 : Seat → K)

private theorem gap_series_row_last' (p : PS) :
    coframeRow w p (Fin.last w) = PowerSeries.constantCoeff p := by
  simp only [coframeRow, coframeColumn, Fin.rev_last, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Applying the two actual retained cap solves and whole reflection determines both live-to-zero
gaps. The raw live corner is the monic connected Schur corner; the raw zero corner is the given
value `z`, on both half-turned zero boards. -/
theorem ordinary_paired_zero_gaps_corner {H Hopp : Mat}
    (cap live zero : OrdinaryGapBoard H) (capOpp liveOpp zeroOpp : OrdinaryGapBoard Hopp)
    (g h : PSˣ) (χ : K)
    (hg0 : PowerSeries.constantCoeff (g : PS) = 1)
    (hh0 : PowerSeries.constantCoeff (h : PS) = 1)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀)
    (hh : (capSeriesGauge w h : Mat) *ᵥ e₀ = creationColumn capOpp.physicalInverse Hopp e₀)
    (hc0 : 0 ∉ cap.cols) (hco0 : 0 ∉ capOpp.cols)
    (hrL : cap.rows ⊆ live.rows) (hrZ : cap.rows ⊆ zero.rows)
    (hroL : capOpp.rows ⊆ liveOpp.rows) (hroZ : capOpp.rows ⊆ zeroOpp.rows)
    (hcL : live.cols ⊆ insert 0 cap.cols) (hcZ : zero.cols ⊆ insert 0 cap.cols)
    (hcoL : liveOpp.cols ⊆ insert 0 capOpp.cols) (hcoZ : zeroOpp.cols ⊆ insert 0 capOpp.cols)
    (hturnL : ordinaryCapTurn liveOpp.physicalInverse = live.physicalInverse)
    (hturnZ : ordinaryCapTurn zeroOpp.physicalInverse = zero.physicalInverse)
    (hturnLo : ordinaryCapTurn live.physicalInverse = liveOpp.physicalInverse)
    (hturnZo : ordinaryCapTurn zero.physicalInverse = zeroOpp.physicalInverse)
    (z : K) (hzc : zero.physicalInverse 0 (Fin.last w) = z)
    (hzoc : zeroOpp.physicalInverse 0 (Fin.last w) = z)
    (hl : live.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : liveOpp.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    let V := normalizedInverse (capSeriesGauge w g) live.physicalInverse
    let Z := normalizedInverse (capSeriesGauge w g) zero.physicalInverse
    let Vo := normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse
    let Zo := normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse
    V - Z = (-χ⁻¹ - z) • Matrix.vecMulVec e₀ (coframeRow w ((h : PS) * (g : PS))) ∧
      Vo - Zo = (-χ⁻¹ - z) • Matrix.vecMulVec e₀ (coframeRow w ((g : PS) * (h : PS))) := by
  intro V Z Vo Zo
  obtain ⟨r, hr⟩ := ordinary_normalized_gap_first_row cap live zero g hg hc0 hrL hrZ hcL hcZ
  obtain ⟨ro, hro⟩ := ordinary_normalized_gap_first_row capOpp liveOpp zeroOpp h hh hco0
    hroL hroZ hcoL hcoZ
  change V - Z = Matrix.vecMulVec e₀ r at hr
  change Vo - Zo = Matrix.vecMulVec e₀ ro at hro
  have hrew := congrArg (ordinaryCapFrameTurn g h) hro
  change ordinaryCapFrameTurn g h
    (normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse -
      normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse) = _ at hrew
  rw [gap_frame_turn_sub, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hturnL, hturnZ, gap_frame_turn_first_row] at hrew
  change V - Z = _ at hrew
  have hrewO := congrArg (ordinaryCapFrameTurn h g) hr
  change ordinaryCapFrameTurn h g
    (normalizedInverse (capSeriesGauge w g) live.physicalInverse -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse) = _ at hrewO
  rw [gap_frame_turn_sub, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hturnLo, hturnZo, gap_frame_turn_first_row] at hrewO
  change Vo - Zo = _ at hrewO
  have hρ : coframeRow w ((h : PS) * (g : PS)) (Fin.last w) = 1 := by
    rw [gap_series_row_last', map_mul, hh0, hg0, mul_one]
  have hρo : coframeRow w ((g : PS) * (h : PS)) (Fin.last w) = 1 := by
    rw [gap_series_row_last', map_mul, hg0, hh0, mul_one]
  have hscalar := gap_first_row_scalar r _ _ (hr.symm.trans hrew) hρ
  have hscalarO := gap_first_row_scalar ro _ _ (hro.symm.trans hrewO) hρo
  have hrw : r (Fin.last w) = -χ⁻¹ - z := by
    have he := congrFun (congrFun hr (0 : Seat)) (Fin.last w)
    change normalizedInverse (capSeriesGauge w g) live.physicalInverse 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse 0 (Fin.last w) =
      e₀ 0 * r (Fin.last w) at he
    rw [gap_normalized_corner g hg0, gap_normalized_corner g hg0, hl,
      hzc, Pi.single_eq_same, one_mul] at he
    exact he.symm
  have hrow : ro (Fin.last w) = -χ⁻¹ - z := by
    have he := congrFun (congrFun hro (0 : Seat)) (Fin.last w)
    change normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse 0 (Fin.last w) =
      e₀ 0 * ro (Fin.last w) at he
    rw [gap_normalized_corner h hh0, gap_normalized_corner h hh0, hlo,
      hzoc, Pi.single_eq_same, one_mul] at he
    exact he.symm
  constructor
  · rw [hr, hscalar, hrw]
  · rw [hro, hscalarO, hrow]


end Corner

end SkewRestorationBash
