/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The paired live-to-zero gaps with a prescribed zero corner

TODO-COPIED from `ordinary_paired_cleared_zero_gaps` (`OrdinaryZeroGap`).  The original takes the
zero board's extreme corner to be zero (a genuine cut or a missing endpoint).  When the native
zero board of the mark is connected and spans, that corner is the pole of the zero board instead,
so the corner enters as the scalars `zc`, `zco`, and the live-minus-zero gap scalar is
\(-\chi^{-1}-z_c\) in place of \(-\chi^{-1}\) (`rs:terminal-high-blocks`, the gap
\(\lambda_F e_0\rho\)).
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section SpZeroGap

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single 0 1 : Seat → K)

private theorem sp_gap_series_row_last (p : PS) :
    coframeRow w p (Fin.last w) = PowerSeries.constantCoeff p := by
  simp only [coframeRow, coframeColumn, Fin.rev_last, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Paired cleared gaps with prescribed zero corners: the live-to-zero gap is
\((-\chi^{-1}-z_c)\,e_0\rho\), cleared by \(\chi\) as \((1+\chi z_c)\) times the tensor. -/
theorem tts_paired_cleared_zero_gaps {H Hopp : Mat}
    (cap live zero : OrdinaryGapBoard H) (capOpp liveOpp zeroOpp : OrdinaryGapBoard Hopp)
    (g h : PSˣ) (χ zc zco : K) (hχ : χ ≠ 0)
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
    (hz : zero.physicalInverse 0 (Fin.last w) = zc)
    (hzo : zeroOpp.physicalInverse 0 (Fin.last w) = zco)
    (hl : live.physicalInverse 0 (Fin.last w) = -χ⁻¹)
    (hlo : liveOpp.physicalInverse 0 (Fin.last w) = -χ⁻¹) :
    let V := normalizedInverse (capSeriesGauge w g) live.physicalInverse
    let Z := normalizedInverse (capSeriesGauge w g) zero.physicalInverse
    let Vo := normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse
    let Zo := normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse
    χ • Z = χ • V + (1 + χ * zc) • coframeTensor w 1 ((g : PS) * (h : PS)) ∧
      χ • Zo = χ • Vo + (1 + χ * zco) • coframeTensor w 1 ((h : PS) * (g : PS)) := by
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
    rw [sp_gap_series_row_last, map_mul, hh0, hg0, mul_one]
  have hρo : coframeRow w ((g : PS) * (h : PS)) (Fin.last w) = 1 := by
    rw [sp_gap_series_row_last, map_mul, hg0, hh0, mul_one]
  have hscalar := gap_first_row_scalar r _ _ (hr.symm.trans hrew) hρ
  have hscalarO := gap_first_row_scalar ro _ _ (hro.symm.trans hrewO) hρo
  have hrw : r (Fin.last w) = -χ⁻¹ - zc := by
    have he := congrFun (congrFun hr (0 : Seat)) (Fin.last w)
    change normalizedInverse (capSeriesGauge w g) live.physicalInverse 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse 0 (Fin.last w) =
      e₀ 0 * r (Fin.last w) at he
    rw [gap_normalized_corner g hg0, gap_normalized_corner g hg0, hl, hz,
      Pi.single_eq_same, one_mul] at he
    exact he.symm
  have hrow : ro (Fin.last w) = -χ⁻¹ - zco := by
    have he := congrFun (congrFun hro (0 : Seat)) (Fin.last w)
    change normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse 0 (Fin.last w) =
      e₀ 0 * ro (Fin.last w) at he
    rw [gap_normalized_corner h hh0, gap_normalized_corner h hh0, hlo, hzo,
      Pi.single_eq_same, one_mul] at he
    exact he.symm
  have hc : coframeColumn w (1 : PS) = e₀ := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [coframeColumn]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [coframeColumn, PowerSeries.coeff_one, hi, hn]
  have hcleared (V Z : Mat) (p : PS) (z : K)
      (he : V - Z = (-χ⁻¹ - z) • Matrix.vecMulVec e₀ (coframeRow w p)) :
      χ • Z = χ • V + (1 + χ * z) • coframeTensor w 1 p := by
    have hh := congrArg (fun A : Mat => χ • A) he
    simp only [smul_sub, smul_smul] at hh
    have e1 : χ * (-χ⁻¹ - z) = -(1 + χ * z) := by field_simp; ring
    rw [e1, neg_smul] at hh
    rw [coframeTensor, hc]
    rw [sub_eq_iff_eq_add] at hh
    rw [hh]
    abel
  constructor
  · apply hcleared _ _ _ zc
    rw [hr, hscalar, hrw, mul_comm (g : PS)]
  · apply hcleared _ _ _ zco
    rw [hro, hscalarO, hrow, mul_comm (h : PS)]

end SpZeroGap

end SkewRestorationBash
