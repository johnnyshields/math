/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryZeroGap

/-!
# The two ordinary native gap lines

The two literal cap solves give the common gap direction in
`rs:terminal-high-blocks`. Its scalar is the actual live-minus-zero corner
difference, so the result applies equally to a spanning or split zero board.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single (0 : Seat) (1 : K) : Seat → K)

private theorem literal_first_row {H : Mat} {cap live zero : OrdinaryGapBoard H}
    {s t : Seat} (h : cap.IsLiteralOrdinaryCap live zero s t) (g : PSˣ)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀) :
    ∃ r : Seat → K, normalizedInverse (capSeriesGauge w g) live.physicalInverse -
      normalizedInverse (capSeriesGauge w g) zero.physicalInverse = Matrix.vecMulVec e₀ r := by
  have hc : 0 ∉ cap.cols := by rw [h.cap_cols]; exact Finset.notMem_erase _ _
  have hr : cap.rows ⊆ live.rows := by rw [h.cap_rows]; exact Finset.erase_subset _ _
  have hz : cap.rows ⊆ zero.rows := by rw [h.cap_rows, h.zero_rows]
  have hl : live.cols ⊆ insert 0 cap.cols := by
    intro i hi
    by_cases he : i = 0
    · simp [he]
    · rw [h.cap_cols]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hi⟩)
  have hz' : zero.cols ⊆ insert 0 cap.cols := by
    rw [h.zero_cols]
    exact (Finset.erase_subset _ _).trans hl
  exact ordinary_normalized_gap_first_row cap live zero g hg hc hr hz hl hz'

private theorem first_row_from_opposite (V Z Vo Zo : Mat) (g h : PSˣ)
    (hg : PowerSeries.constantCoeff (g : PS) = 1)
    (hh : PowerSeries.constantCoeff (h : PS) = 1)
    (r ro : Seat → K)
    (hr : normalizedInverse (capSeriesGauge w g) V - normalizedInverse (capSeriesGauge w g) Z =
      Matrix.vecMulVec e₀ r)
    (ho : normalizedInverse (capSeriesGauge w h) Vo - normalizedInverse (capSeriesGauge w h) Zo =
      Matrix.vecMulVec e₀ ro)
    (hV : ordinaryCapTurn Vo = V) (hZ : ordinaryCapTurn Zo = Z) :
    normalizedInverse (capSeriesGauge w g) V - normalizedInverse (capSeriesGauge w g) Z =
      (V 0 (Fin.last w) - Z 0 (Fin.last w)) • coframeTensor w 1 ((g : PS) * (h : PS)) := by
  have ht := congrArg (ordinaryCapFrameTurn g h) ho
  rw [gap_frame_turn_sub, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hV, hZ, gap_frame_turn_first_row] at ht
  have hρ : coframeRow w ((h : PS) * (g : PS)) (Fin.last w) = 1 := by
    simp only [coframeRow, Fin.rev_last, coframeColumn, Fin.val_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [map_mul, hh, hg, mul_one]
  have hs := gap_first_row_scalar r _ _ (hr.symm.trans ht) hρ
  have hw : r (Fin.last w) = V 0 (Fin.last w) - Z 0 (Fin.last w) := by
    have he := congrArg (fun A : Mat => A 0 (Fin.last w)) hr
    change normalizedInverse (capSeriesGauge w g) V 0 (Fin.last w) -
      normalizedInverse (capSeriesGauge w g) Z 0 (Fin.last w) = e₀ 0 * r (Fin.last w) at he
    rw [gap_normalized_corner g hg, gap_normalized_corner g hg, Pi.single_eq_same, one_mul] at he
    exact he.symm
  have hUnit : coframeColumn w (1 : PS) = e₀ := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [coframeColumn]
    · have hn : i.val ≠ 0 := fun h' => hi (Fin.ext h')
      simp [coframeColumn, PowerSeries.coeff_one, hi, hn]
  rw [hr, hs, hw, coframeTensor, hUnit, mul_comm (g : PS) (h : PS)]

/-- In both true cap gauges the actual live-minus-zero gap is the same
rank-one line with the same actual scalar. The scalar is the difference of
the two actual corners, not the live corner alone. In particular the zero
head is not assumed nonspanning, regular at the live pole, or supplied by
an already allocated mate. -/
theorem ordinary_literal_paired_gap_of_actual_corners {H Hopp : Mat}
    {cap live zero : OrdinaryGapBoard H} {capOpp liveOpp zeroOpp : OrdinaryGapBoard Hopp}
    {s t so tOpp : Seat}
    (d : cap.IsLiteralOrdinaryCap live zero s t)
    (do' : capOpp.IsLiteralOrdinaryCap liveOpp zeroOpp so tOpp)
    (g h : PSˣ)
    (hg0 : PowerSeries.constantCoeff (g : PS) = 1)
    (hh0 : PowerSeries.constantCoeff (h : PS) = 1)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ = creationColumn cap.physicalInverse H e₀)
    (hh : (capSeriesGauge w h : Mat) *ᵥ e₀ = creationColumn capOpp.physicalInverse Hopp e₀)
    (hV : ordinaryCapTurn liveOpp.physicalInverse = live.physicalInverse)
    (hZ : ordinaryCapTurn zeroOpp.physicalInverse = zero.physicalInverse) :
    let δ := live.physicalInverse 0 (Fin.last w) - zero.physicalInverse 0 (Fin.last w)
    let δOpp := liveOpp.physicalInverse 0 (Fin.last w) - zeroOpp.physicalInverse 0 (Fin.last w)
    let T := coframeTensor w 1 ((g : PS) * (h : PS))
    δOpp = δ ∧
      normalizedInverse (capSeriesGauge w g) live.physicalInverse -
        normalizedInverse (capSeriesGauge w g) zero.physicalInverse = δ • T ∧
      normalizedInverse (capSeriesGauge w h) liveOpp.physicalInverse -
        normalizedInverse (capSeriesGauge w h) zeroOpp.physicalInverse = δ • T := by
  intro δ δOpp T
  obtain ⟨r, hr⟩ := literal_first_row d g hg
  obtain ⟨ro, hro⟩ := literal_first_row do' h hh
  have turn_twice (P : Mat) : ordinaryCapTurn (ordinaryCapTurn P) = P := by
    apply Matrix.ext
    intro i j
    change P i.rev.rev j.rev.rev = P i j
    rw [Fin.rev_rev, Fin.rev_rev]
  have hVo : ordinaryCapTurn live.physicalInverse = liveOpp.physicalInverse := by
    rw [← hV, turn_twice]
  have hZo : ordinaryCapTurn zero.physicalInverse = zeroOpp.physicalInverse := by
    rw [← hZ, turn_twice]
  have hCorner (P : Mat) : ordinaryCapTurn P 0 (Fin.last w) = P 0 (Fin.last w) := by
    change P (Fin.last w).rev (0 : Seat).rev = _
    rw [Fin.rev_last, Fin.rev_zero]
  have hδ : δOpp = δ := by
    change liveOpp.physicalInverse 0 (Fin.last w) - zeroOpp.physicalInverse 0 (Fin.last w) =
      live.physicalInverse 0 (Fin.last w) - zero.physicalInverse 0 (Fin.last w)
    rw [← hV, ← hZ, hCorner, hCorner]
  refine ⟨hδ, first_row_from_opposite _ _ _ _ g h hg0 hh0 r ro hr hro hV hZ, ?_⟩
  have ho := first_row_from_opposite _ _ _ _ h g hh0 hg0 ro r hro hr hVo hZo
  change _ = δOpp • coframeTensor w 1 ((h : PS) * (g : PS)) at ho
  rw [hδ, mul_comm (h : PS)] at ho
  exact ho

end SkewRestorationBash
