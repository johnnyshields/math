/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PackOfTrial.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.ReadingSelf
import SkewRestorationClock.Probes.StripHypBoard

/-!
# The covered pack of a whole large interval from a trial that differs from the reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): "On a whole large interval the bare inverse is that of `T_K`.  The outside cuts
localize both triangular multiplications, giving the two formulas by `eq:operators`."

For a reading with board `LH` and a trial board `LT` with the same size, cut at both ends of the large interval
`[a p, (a + l) p + w]`, with equal window selections and `U_H = R U_T`, `U_H^* = R' U_T^*`:
`coveredPackLate_of_trial` is the `CoveredPackLate` of the reading `P = projOp LH`, `n = compN LH`: the block
formula `P_H = M_{1/R} P_T M_R` and `𝒦_H = M_{1/R} 𝒦_T M_{1/R'}` (`private_return_projection`, `_kernel`)
with the trial's row bound, band periodicity and private-column bound, the nongrid rows of `P` and `P_T`
agreeing below `(a + l + 1) p` (`hag_of_gridded`).  The ratios `R`, `R⁻¹`, `R'⁻¹` are gridded through the
interval and `R` through `(a + l + 1) p`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

theorem ext_cut_proj {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (H : LambdaField⟦X⟧) {d : ℕ} (h : IsCut L d) :
    ∀ k j, k < d → d ≤ j → Operators.ext (projOp m L H) k j = 0 :=
  fun k j hk hj => Grid.ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut L H h) hk hj

theorem coveredPackLate_of_trial {m p w Mt a l : ℕ}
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
    (hR0 : constantCoeff R = 1) (hR0' : constantCoeff R' = 1)
    (gR : GriddedBelow p ((a + l + 1) * p) R) (gRi : GriddedBelow p (l * p + w + 1) R⁻¹)
    (gR' : GriddedBelow p (l * p + w + 1) R'⁻¹)
    (H1 : StripRows (projOp m LT jtSeries) p Mt)
    (H2 : StripPeriodicFrom (projOp m LT jtSeries) p Mt p)
    (HK : StripColsPriv (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p w Mt) :
    CoveredPackLate (projOp m LH jtSeries) (compN LH) p a l w := by
  have hep : (a + l + 1) * p = a * p + l * p + p := by ring
  have hMp : (a + l + 1) * p ≤ Mt * p := Nat.mul_le_mul_right p hfin
  have hwin : a * p + (l * p + w + 1) ≤ m + 1 := by omega
  have hUH : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hUT : constantCoeff (unitU m LT jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]; exact one_ne_zero
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  obtain ⟨hT', h0T', -⟩ := board_antiT hT h0T hlastT
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hJ : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hRne : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hproj := private_return_projection (H := jtSeries) hH hT hwin hcH1 hcH2 hcT1 hcT2
    (hsel hwin).1 (hsel hwin).2 hR
  have hkern := private_return_kernel (H := jtSeries) hH hT hwin hcH1 hcH2 hcT1 hcT2
    (hsel hwin).1 (hsel hwin).2 hUH hUT hR hR'
  have hag := hag_of_gridded hH hT h0H h0T hlastH hlastT hp hR hR0 gR (by omega)
  have c1 := ext_cut_proj LH jtSeries hcH1
  have c2 : ∀ k j, k < a * p + (l * p + w) + 1 → a * p + (l * p + w) + 1 ≤ j →
      Operators.ext (projOp m LH jtSeries) k j = 0 := fun k j hk hj =>
    ext_cut_proj LH jtSeries hcH2 k j (by omega) (by omega)
  have cT2 : ∀ k j, k < a * p + (l * p + w) + 1 → a * p + (l * p + w) + 1 ≤ j →
      Operators.ext (projOp m LT jtSeries) k j = 0 := fun k j hk hj =>
    ext_cut_proj LT jtSeries hcT2 k j (by omega) (by omega)
  have hC : CoveredBlock (projOp m LH jtSeries) (projOp m LT jtSeries) R⁻¹ R p a l w Mt :=
    { hp := hp, hw := hw, hbs := hwin, hproj := hproj, cutP1 := c1, cutP2 := c2, cutT2 := cT2
      H1 := H1, H2 := H2, hTM := by omega
      hSR := PowerSeries.inv_mul_cancel _ hRne
      gS := fun d hd hnd => gRi d (by omega) hnd
      gR := fun d hd hnd => gR d (by omega) hnd
      ag := fun x hx hxl q hq => hag x hx (by omega) q hq }
  have hKe : projOp m LH jtSeries * mulMat m (compN LH) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) :=
    projOpOf_mul_inv_wOf LH hJ hUH hUH'
  have hK : CoveredCols (projOp m LH jtSeries) (kOp LT (unitU m LT jtSeries)
      (unitU m (antiT LT) jtSeries)) (compN LH) R⁻¹ R'⁻¹ p a l w Mt :=
    { hp := hp, hw := hw, hbs := hwin
      hprojK := by rw [hKe]; exact hkern
      hKT := HK, hmT := hm, hMtp := by nlinarith
      cutK1 := cutK_of_cutP _ _ c1
      gR2 := fun d hd hnd => gR' d hd hnd }
  exact ⟨_, _, _, _, _, Mt, hC, hK, fun x hx hxl q hq => hag x hx hxl q hq, hMp⟩

/-- **The `ReadingLayout` of a reading from the covered packs of its large intervals**: `StripHyp` of the
reading, the cuts of its uncovered windows, and a `CoveredPackLate` for each large interval. -/
theorem readingLayout_of_packLate {K : Type*} [Field K] {m : ℕ}
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n : K⟦X⟧} {p w Mw : ℕ}
    (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 2 ≤ p) (hMw : 1 ≤ Mw) (hm : m = Mw * p + w)
    (SH : StripHyp P n p w Mw)
    (hcut : ∀ j, j + 1 ≤ Mw → (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j)
    (hpackL : ∀ a l, large a l → CoveredPackLate P n p a l w) :
    ReadingLayout P n p w Mw large := by
  have hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j := by
    intro j hj i' k hi' hk
    have hjp : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    have hq : (j * p + (w + 1) + i') / p = j :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hnd : ¬ p ∣ j * p + (w + 1) + i' := by
      intro h
      have h' : p ∣ (w + 1) + i' :=
        (Nat.dvd_add_right (dvd_mul_left p j)).1 (by rwa [Nat.add_assoc] at h)
      have := Nat.le_of_dvd (by omega) h'
      omega
    exact SH.rows _ _ (by omega) hnd (by rw [hq]; exact hk)
  have hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0 := by
    intro d q hd hq
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact SH.row0 q
    · exact SH.rows d q (by nlinarith) (fun h => Nat.not_dvd_of_pos_of_lt hd0 hd h)
        (by rw [Nat.div_eq_of_lt hd]; omega)
  exact
    { hrows := hrows, hrowsp := hrowsp, hn := SH.unit, hcut := hcut
      hpack := fun a l hl => (hpackL a l hl).toPack
      hbdry := fun v hv a l hl i0 h1 h2 hi =>
        edge_of_packLate P n hp (by omega) hi (by nlinarith) hrows hrowsp SH.unit (hpackL a l hl)
          h1 h2 hv
      hPP := SH.idem }

end SkewRestorationClock.Probes
