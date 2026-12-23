/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredColsLow.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.CoveredFromTrial
import SkewRestorationClock.Probes.CoveredResidual
import SkewRestorationClock.Probes.MateStrip
import SkewRestorationClock.Probes.PairedLayout

/-!
# The compensated columns of a covered private window from the calibrated gauge

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Both these inputs and their images start no earlier than `I_i`; the
images are compensated columns."

`CoveredColsLow` is `CoveredCols` with the gauge `R_2` of the compensated columns gridded below the
length `l p` of the interval only (the private windows inside the interval see no degree beyond it):
`CoveredColsLow.cols` is `CoveredCols.cols` with that range.

`colsOK_covered_of_trial`: for a whole large interval `[a p, (a + l) p + w]` of a reading with board `LH`
against a trial board `LT`, the compensated columns `ColsOK (projOp LH) (compN LH)` of every private
window `I_i`, `a ≤ i < a + l`, from the block formula `𝒦_H = M_{1/R} 𝒦_T M_{1/R'}` and the private-column
bound of the trial.  `colsOK_covered_turned_of_trial` is the turned reading on the reflected interval.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- The data of one whole large interval for the compensated columns `K = P M_n`, with the gauge of
the right multiplier gridded below the length of the interval. -/
structure CoveredColsLow (P KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n S R2 : K⟦X⟧)
    (p a0 l w Mt : ℕ) : Prop where
  hp : 0 < p
  hw : w + 1 ≤ p
  hbs : a0 * p + (l * p + w + 1) ≤ m + 1
  hprojK : blk (P * mulMat m n) (a0 * p) (a0 * p) (l * p + w + 1) =
    mulMat (l * p + w) S * blk KT (a0 * p) (a0 * p) (l * p + w + 1) * mulMat (l * p + w) R2
  hKT : StripColsPriv KT p w Mt
  hmT : m = Mt * p + w
  hMtp : 0 < Mt * p
  cutK1 : ∀ k j, k < a0 * p → a0 * p ≤ j → ext (P * mulMat m n) k j = 0
  gR2 : ∀ d, d < l * p → ¬ p ∣ d → coeff d R2 = 0

namespace CoveredColsLow

variable {P KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n S R2 : K⟦X⟧} {p a0 l w Mt : ℕ}

/-- **The compensated columns of a covered private window vanish before its start**: the head rows of
the window included. -/
theorem cols (hK : CoveredColsLow P KT n S R2 p a0 l w Mt) {i : ℕ} (hai : a0 ≤ i) (hil : i < a0 + l)
    {k j : ℕ} (hj1 : i * p + (w + 1) ≤ j) (hj2 : j < i * p + (w + 1) + (p - (w + 1)))
    (hk : k < i * p + (w + 1)) : ext (P * mulMat m n) k j = 0 := by
  have hp := hK.hp
  have hw := hK.hw
  have hmul : a0 * p ≤ i * p := Nat.mul_le_mul_right p hai
  by_cases hkb : k < a0 * p
  · exact hK.cutK1 k j hkb (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, i = a0 + c := ⟨i - a0, by omega⟩
  obtain ⟨x, rfl⟩ : ∃ x, k = a0 * p + x := ⟨k - a0 * p, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, j = a0 * p + y := ⟨j - a0 * p, by omega⟩
  have e1 : (a0 + c) * p = a0 * p + c * p := by ring
  have hcl : (c + 1) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
  have e2 : (c + 1) * p = c * p + p := by ring
  have hys : y ≤ l * p + w := by omega
  have hbs := hK.hbs
  rw [← ext_blk _ hbs (by omega : x ≤ l * p + w) hys, hK.hprojK, ext_mul_mulMat_eq]
  obtain ⟨e, he⟩ : ∃ e, y = c * p + e := ⟨y - c * p, by omega⟩
  have hew : w + 1 ≤ e := by omega
  have hep : e < p := by omega
  rw [sum_grid_right hp (l * p + w + 1) (l * p + w - y) (by omega) _ (fun h => coeff h R2)
    (fun h hh hnd => hK.gR2 h (by omega) hnd) ?_]
  swap
  · intro h hh
    exact ext_of_ge_right _ (by omega) _
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hβ' : β ≤ (l * p + w - y) / p := by simpa [Nat.lt_succ_iff] using hβ
  have hβp : β * p ≤ l * p + w - y := (Nat.le_div_iff_mul_le hp).1 hβ'
  rw [ext_mulMat_mul_eq S _ (by omega : x ≤ l * p + w), Finset.sum_eq_zero, zero_mul]
  intro k' hk'
  have hk'x : k' ≤ x := by simpa [Nat.lt_succ_iff] using hk'
  rw [ext_blk _ hbs (by omega : k' ≤ l * p + w) (by omega : y + β * p ≤ l * p + w)]
  have hmod : (a0 * p + (y + β * p)) % p = e := by
    have : a0 * p + (y + β * p) = e + (a0 + c + β) * p := by
      rw [he]; ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hep]
  have hdiv : (a0 * p + (y + β * p)) / p = a0 + c + β := by
    have : a0 * p + (y + β * p) = e + (a0 + c + β) * p := by
      rw [he]; ring
    rw [this, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hep, Nat.zero_add]
  have h1 : (a0 + c + β) * p = a0 * p + c * p + β * p := by ring
  rw [hK.hKT (a0 * p + k') (a0 * p + (y + β * p)) (by have := hK.hMtp; have := hK.hmT; omega)
    (by rw [hmod]; omega) (by rw [hdiv]; omega), mul_zero]


end CoveredColsLow

end SkewRestorationClock.Operators

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

theorem compN_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    compN (antiT L) = compN L := by
  unfold compN
  rw [antiT_antiT, wOf_comm]

theorem constantCoeff_compN_ne_zero {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C)
    (hlast : Fin.last m ∉ I) : constantCoeff (compN L) ≠ 0 := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  unfold compN
  rw [PowerSeries.constantCoeff_inv]
  exact inv_ne_zero (constantCoeff_wOf hH hU hU')

/-- **The compensated columns of every private window inside a whole large interval**, from the cuts at
its ends, the equal window selections, the gauges `U_H = R U_T`, `U_H' = R' U_T'` with `R'⁻¹` gridded
below `l p`, and the private-column bound of the trial's `𝒦`. -/
theorem colsOK_covered_of_trial {m p w Mt a l : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT)
    (h0H : 0 ∉ CH) (h0T : 0 ∉ CT) (hlastH : Fin.last m ∉ IH) (hlastT : Fin.last m ∉ IT)
    {R R' : LambdaField⟦X⟧} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = Mt * p + w)
    (hfin : a + l + 1 ≤ Mt)
    (hcH1 : IsCut LH (a * p)) (hcH2 : IsCut LH (a * p + (l * p + w + 1)))
    (hcT1 : IsCut LT (a * p)) (hcT2 : IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ hwin : a * p + (l * p + w + 1) ≤ m + 1,
      winSel (a * p) (l * p + w) hwin CH = winSel (a * p) (l * p + w) hwin CT ∧
        winSel (a * p) (l * p + w) hwin IH = winSel (a * p) (l * p + w) hwin IT)
    (hR : unitU m LH jtSeries = R * unitU m LT jtSeries)
    (hR' : unitU m (antiT LH) jtSeries = R' * unitU m (antiT LT) jtSeries)
    (gR' : GriddedBelow p (l * p) R'⁻¹)
    (HK : StripColsPriv (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p w Mt) :
    ∀ i, a ≤ i → i < a + l → ColsOK (projOp m LH jtSeries) (compN LH) p w i := by
  have hep : (a + l + 1) * p = a * p + l * p + p := by ring
  have hMp : (a + l + 1) * p ≤ Mt * p := Nat.mul_le_mul_right p hfin
  have hwin : a * p + (l * p + w + 1) ≤ m + 1 := by omega
  have hJ : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hUH : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hUT : constantCoeff (unitU m LT jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]; exact one_ne_zero
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hkern := private_return_kernel (H := jtSeries) hH hT hwin hcH1 hcH2 hcT1 hcT2
    (hsel hwin).1 (hsel hwin).2 hUH hUT hR hR'
  have hKe : projOp m LH jtSeries * mulMat m (compN LH) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) :=
    projOpOf_mul_inv_wOf LH hJ hUH hUH'
  have c1 : ∀ k j, k < a * p → a * p ≤ j → ext (projOp m LH jtSeries * mulMat m (compN LH)) k j = 0 :=
    fun k j hk hj => cutK_of_cutP _ _ (fun k' j' hk' hj' => ext_cut_proj LH jtSeries hcH1 k' j' hk' hj') k j hk hj
  have hC : CoveredColsLow (projOp m LH jtSeries) (kOp LT (unitU m LT jtSeries)
      (unitU m (antiT LT) jtSeries)) (compN LH) R⁻¹ R'⁻¹ p a l w Mt :=
    { hp := hp, hw := hw, hbs := hwin
      hprojK := by rw [hKe]; exact hkern
      hKT := HK, hmT := hm, hMtp := by nlinarith
      cutK1 := c1
      gR2 := fun d hd hnd => gR' d hd hnd }
  intro i h1 h2 k l' hl1 hl2 hk
  exact hC.cols h1 h2 hl1 hl2 hk

/-- **The compensated columns of every private window inside the reflected interval of the turned
reading.** -/
theorem colsOK_covered_turned_of_trial {m p w Mt a l a' : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT)
    (h0H : 0 ∉ CH) (h0T : 0 ∉ CT) (hlastH : Fin.last m ∉ IH) (hlastT : Fin.last m ∉ IT)
    {R R' : LambdaField⟦X⟧} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = Mt * p + w)
    (hrefl : a + l + a' = Mt) (hfin : a' + l + 1 ≤ Mt)
    (hcH1 : IsCut LH (a * p)) (hcH2 : IsCut LH (a * p + (l * p + w + 1)))
    (hcT1 : IsCut LT (a * p)) (hcT2 : IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ hwin : a * p + (l * p + w + 1) ≤ m + 1,
      winSel (a * p) (l * p + w) hwin CH = winSel (a * p) (l * p + w) hwin CT ∧
        winSel (a * p) (l * p + w) hwin IH = winSel (a * p) (l * p + w) hwin IT)
    (hR : unitU m LH jtSeries = R * unitU m LT jtSeries)
    (hR' : unitU m (antiT LH) jtSeries = R' * unitU m (antiT LT) jtSeries)
    (gR : GriddedBelow p (l * p) R⁻¹)
    (HKt : StripColsPriv (kOp (antiT LT) (unitU m (antiT LT) jtSeries)
      (unitU m (antiT (antiT LT)) jtSeries)) p w Mt) :
    ∀ i, a' ≤ i → i < a' + l → ColsOK (projOp m (antiT LH) jtSeries) (compN (antiT LH)) p w i := by
  obtain ⟨hH', h0H', hlastH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨hT', h0T', hlastT'⟩ := board_antiT hT h0T hlastT
  have hsum : Mt * p = a * p + l * p + a' * p := by
    have : (a + l + a') * p = a * p + l * p + a' * p := by ring
    rw [hrefl] at this
    exact this
  have hd2 : a' * p + (l * p + w + 1) ≤ m + 1 := by
    have h3 : (a' + l + 1) * p ≤ Mt * p := Nat.mul_le_mul_right p hfin
    have e : (a' + l + 1) * p = a' * p + l * p + p := by ring
    omega
  have hd1 : a' * p ≤ m + 1 := by omega
  refine colsOK_covered_of_trial hH' hT' h0H' h0T' hlastH' hlastT' hp hw hm hfin ?_ ?_ ?_ ?_ ?_ hR'
    (by rw [antiT_antiT, antiT_antiT]; exact hR) gR (by rw [antiT_antiT] at HKt ⊢; exact HKt)
  · exact isCut_antiT_of LH hd1 (by
      rw [show m + 1 - a' * p = a * p + (l * p + w + 1) by
        have : (a + l + a') * p = a * p + l * p + a' * p := by ring
        rw [hrefl] at this
        omega]; exact hcH2)
  · exact isCut_antiT_of LH hd2 (by
      rw [show m + 1 - (a' * p + (l * p + w + 1)) = a * p by
        have : (a + l + a') * p = a * p + l * p + a' * p := by ring
        rw [hrefl] at this
        omega]; exact hcH1)
  · exact isCut_antiT_of LT hd1 (by
      rw [show m + 1 - a' * p = a * p + (l * p + w + 1) by
        have : (a + l + a') * p = a * p + l * p + a' * p := by ring
        rw [hrefl] at this
        omega]; exact hcT2)
  · exact isCut_antiT_of LT hd2 (by
      rw [show m + 1 - (a' * p + (l * p + w + 1)) = a * p by
        have : (a + l + a') * p = a * p + l * p + a' * p := by ring
        rw [hrefl] at this
        omega]; exact hcT1)
  · intro hw''
    have hwf : a * p + (l * p + w + 1) ≤ m + 1 := by
      have : (a + l + a') * p = a * p + l * p + a' * p := by ring
      rw [hrefl] at this
      have h3 : (a' + l + 1) * p ≤ Mt * p := Nat.mul_le_mul_right p hfin
      have e : (a' + l + 1) * p = a' * p + l * p + p := by ring
      omega
    have hs := hsel hwf
    have hA : a * p + a' * p + (l * p + w) = m := by
      have : (a + l + a') * p = a * p + l * p + a' * p := by ring
      rw [hrefl] at this
      omega
    exact ⟨winSel_turned_eq hA hw'' (by omega) hs.2, winSel_turned_eq hA hw'' (by omega) hs.1⟩

end SkewRestorationClock.Probes
