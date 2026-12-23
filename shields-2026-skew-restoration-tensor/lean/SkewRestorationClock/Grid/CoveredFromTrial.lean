/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredFromTrial.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.PackOfTrial
import SkewRestorationClock.Probes.MixedEnd
import SkewRestorationClock.Probes.EdgeLate

/-!
# The covered block of a large interval from a trial gridded through the interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "On a whole large interval the bare inverse is that of `T_K`.  The
outside cuts localize both triangular multiplications, giving the two formulas by `eq:operators`."

`coveredBlock_of_trial`: the `CoveredBlock` of a whole large interval `[a p, (a + l) p + w]` of the
reading with board `LH` against a trial board `LT` of the same size, from the cuts at its two ends in
both boards, the equal window selections, `U_H = R U_T` with `R` gridded below `l p`, and the row bound
and band periodicity of the trial.  Only the gridding of `R` through the interval itself is used (the
nongrid rows below `l p` of `P` and of the trial agree), not through `(a + l + 1) p`.

`winSel_map_rev_iff`, `winSel_turned_eq`: the window selection of a turned board `antiT L` (columns
`I.map rev`) in a window is the reflection of the selection of `L` in the reflected window, so the
equality of the window selections of two boards gives that of their turns on the reflected window.

`coveredBlock_turned_of_trial`: the `CoveredBlock` of the turned reading on the reflected interval
`(a', l')` of an interval `(a, l)` with `a + a' + l = M`, `m = M p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

theorem coveredBlock_of_trial {m p w Mt a l : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT)
    (h0H : 0 ∉ CH) (h0T : 0 ∉ CT) (hlastH : Fin.last m ∉ IH) (hlastT : Fin.last m ∉ IT)
    {R : LambdaField⟦X⟧} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = Mt * p + w)
    (hfin : a + l + 1 ≤ Mt)
    (hcH1 : IsCut LH (a * p)) (hcH2 : IsCut LH (a * p + (l * p + w + 1)))
    (hcT1 : IsCut LT (a * p)) (hcT2 : IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ hwin : a * p + (l * p + w + 1) ≤ m + 1,
      winSel (a * p) (l * p + w) hwin CH = winSel (a * p) (l * p + w) hwin CT ∧
        winSel (a * p) (l * p + w) hwin IH = winSel (a * p) (l * p + w) hwin IT)
    (hR : unitU m LH jtSeries = R * unitU m LT jtSeries)
    (hR0 : constantCoeff R = 1)
    (gR : GriddedBelow p (l * p) R) (gRi : GriddedBelow p (l * p) R⁻¹)
    (H1 : StripRows (projOp m LT jtSeries) p Mt)
    (H2 : StripPeriodicFrom (projOp m LT jtSeries) p Mt p) :
    CoveredBlock (projOp m LH jtSeries) (projOp m LT jtSeries) R⁻¹ R p a l w Mt := by
  have hep : (a + l + 1) * p = a * p + l * p + p := by ring
  have hMp : (a + l + 1) * p ≤ Mt * p := Nat.mul_le_mul_right p hfin
  have hwin : a * p + (l * p + w + 1) ≤ m + 1 := by omega
  have hRne : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hproj := private_return_projection (H := jtSeries) hH hT hwin hcH1 hcH2 hcT1 hcT2
    (hsel hwin).1 (hsel hwin).2 hR
  have hag := hag_of_gridded hH hT h0H h0T hlastH hlastT hp hR hR0 gR (N := l * p) (by omega)
  have c1 := ext_cut_proj LH jtSeries hcH1
  have c2 : ∀ k j, k < a * p + (l * p + w) + 1 → a * p + (l * p + w) + 1 ≤ j →
      Operators.ext (projOp m LH jtSeries) k j = 0 := fun k j hk hj =>
    ext_cut_proj LH jtSeries hcH2 k j (by omega) (by omega)
  have cT2 : ∀ k j, k < a * p + (l * p + w) + 1 → a * p + (l * p + w) + 1 ≤ j →
      Operators.ext (projOp m LT jtSeries) k j = 0 := fun k j hk hj =>
    ext_cut_proj LT jtSeries hcT2 k j (by omega) (by omega)
  exact
    { hp := hp, hw := hw, hbs := hwin, hproj := hproj, cutP1 := c1, cutP2 := c2, cutT2 := cT2
      H1 := H1, H2 := H2, hTM := by omega
      hSR := PowerSeries.inv_mul_cancel _ hRne
      gS := fun d hd hnd => gRi d hd hnd
      gR := fun d hd hnd => gR d hd hnd
      ag := fun x hx hxl q hq => hag x hx hxl q hq }

/-- A column of the window of a turned board is the reflection of a column of the window of the
board. -/
theorem winSel_map_rev_iff {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hw' : (m - a - w) + (w + 1) ≤ m + 1) (C : Finset (Fin (m + 1))) (j : Fin (w + 1)) :
    j ∈ winSel a w hw (C.map Fin.revPerm.toEmbedding) ↔
      (⟨w - (j : ℕ), by omega⟩ : Fin (w + 1)) ∈ winSel (m - a - w) w hw' C := by
  have hj := j.2
  simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  have : (Fin.revPerm.symm (winEmb a w hw j)) = winEmb (m - a - w) w hw' ⟨w - (j : ℕ), by omega⟩ := by
    apply Fin.ext
    simp only [winEmb, Equiv.symm_apply_apply]
    simp [Fin.revPerm, Fin.val_rev]
    omega
  rw [this]

theorem winSel_turned_eq {m a w A : ℕ} (hA : A + a + w = m) (hw : a + (w + 1) ≤ m + 1)
    (hw' : A + (w + 1) ≤ m + 1) {C C' : Finset (Fin (m + 1))}
    (h : winSel A w hw' C = winSel A w hw' C') :
    winSel a w hw (C.map Fin.revPerm.toEmbedding) = winSel a w hw (C'.map Fin.revPerm.toEmbedding) := by
  obtain rfl : A = m - a - w := by omega
  ext j
  rw [winSel_map_rev_iff hw hw', winSel_map_rev_iff hw hw', h]

/-- **The `CoveredBlock` of the turned reading** on the reflected interval.  The interval `(a, l)` of
the forward board has the cuts `A = a p`, `A + (l p + w + 1)` in both boards, the equal window
selections, and `U_H' = R' U_T'`; the turned board has the interval `(a', l)` with `a + l + a' = M`,
the reflection. -/
theorem coveredBlock_turned_of_trial {m p w Mt a l a' : ℕ}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT)
    (h0H : 0 ∉ CH) (h0T : 0 ∉ CT) (hlastH : Fin.last m ∉ IH) (hlastT : Fin.last m ∉ IT)
    {R' : LambdaField⟦X⟧} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = Mt * p + w)
    (hrefl : a + l + a' = Mt) (hfin : a' + l + 1 ≤ Mt)
    (hcH1 : IsCut LH (a * p)) (hcH2 : IsCut LH (a * p + (l * p + w + 1)))
    (hcT1 : IsCut LT (a * p)) (hcT2 : IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ hwin : a * p + (l * p + w + 1) ≤ m + 1,
      winSel (a * p) (l * p + w) hwin CH = winSel (a * p) (l * p + w) hwin CT ∧
        winSel (a * p) (l * p + w) hwin IH = winSel (a * p) (l * p + w) hwin IT)
    (hR : unitU m (antiT LH) jtSeries = R' * unitU m (antiT LT) jtSeries)
    (hR0 : constantCoeff R' = 1)
    (gR : GriddedBelow p (l * p) R') (gRi : GriddedBelow p (l * p) R'⁻¹)
    (H1 : StripRows (projOp m (antiT LT) jtSeries) p Mt)
    (H2 : StripPeriodicFrom (projOp m (antiT LT) jtSeries) p Mt p) :
    CoveredBlock (projOp m (antiT LH) jtSeries) (projOp m (antiT LT) jtSeries) R'⁻¹ R' p a' l w Mt := by
  obtain ⟨hH', h0H', hlastH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨hT', h0T', hlastT'⟩ := board_antiT hT h0T hlastT
  have hA : a * p = m + 1 - (a' * p + (l * p + w + 1)) := by
    have : (a + l + a') * p = a * p + l * p + a' * p := by ring
    rw [hrefl] at this
    omega
  have hA2 : a * p + (l * p + w + 1) = m + 1 - a' * p := by
    have : (a + l + a') * p = a * p + l * p + a' * p := by ring
    rw [hrefl] at this
    omega
  have e1 : m - (a' * p) - (l * p + w) = a * p := by omega
  have hwin : a' * p + (l * p + w + 1) ≤ m + 1 := by
    have : (a' + l + 1) * p ≤ Mt * p := Nat.mul_le_mul_right p hfin
    have e : (a' + l + 1) * p = a' * p + l * p + p := by ring
    omega
  refine coveredBlock_of_trial hH' hT' h0H' h0T' hlastH' hlastT' hp hw hm hfin ?_ ?_ ?_ ?_ ?_ hR hR0
    gR gRi H1 H2
  · exact isCut_antiT_of LH (by omega) (by rw [show m + 1 - a' * p = a * p + (l * p + w + 1) by omega]; exact hcH2)
  · exact isCut_antiT_of LH (by omega) (by
      rw [show m + 1 - (a' * p + (l * p + w + 1)) = a * p by omega]; exact hcH1)
  · exact isCut_antiT_of LT (by omega) (by rw [show m + 1 - a' * p = a * p + (l * p + w + 1) by omega]; exact hcT2)
  · exact isCut_antiT_of LT (by omega) (by
      rw [show m + 1 - (a' * p + (l * p + w + 1)) = a * p by omega]; exact hcT1)
  · intro hw''
    have hwf : a * p + (l * p + w + 1) ≤ m + 1 := by omega
    have hs := hsel hwf
    have hA : a * p + a' * p + (l * p + w) = m := by omega
    exact ⟨winSel_turned_eq hA hw'' (by omega) hs.2, winSel_turned_eq hA hw'' (by omega) hs.1⟩

end SkewRestorationClock.Probes
