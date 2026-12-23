/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/OneStartHopp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsChart
import SkewRestorationClock.Cell.FreeStopHopp

/-!
# The opposite first-head differences at the window `p` of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(one start): "The paired sum has the initial positive rows by the source, so the free member has them
too."

`hopp_chart_source`: for a chart source `PF` and a Schur-equal mate board `L` of the same span, the
first heads of the two reads of the mate at the window `p` (principal blocks of the projections of `L`
and of `antiT L`) have opposite nonfirst differences against the initial heads.  The positive rows of
the source heads at the window `p` are the initial ones (`chart_source_rows_initial`), and the sum
`P^+ + P^-` is common to the source and the mate (`common_P_sum`); no cut of the mate after the first
head is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

/-- A principal block of `bigP` depends on the window only through its value. -/
theorem blk_bigP_congr {m w : ℕ} [NeZero (m + 1)]
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {a b : ℕ} (h : a = b)
    (ha : a + w < m + 1) (hb : b + w < m + 1) :
    blk (w := w) (bigP jtSeries L) a ha = blk (w := w) (bigP jtSeries L) b hb := by
  subst h; rfl

/-- **`hopp` at the window `p` of a chart source.** -/
theorem hopp_chart_source {F : Diagram} {χ : Chart} {p : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {w : ℕ} (hwid : χ.ω.width = w) {m : ℕ}
    (hm : Prof.span PF = m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    (hH : IsPaddedInverse (mulMat m jtSeries) L C I) (h0H : (0 : Fin (m + 1)) ∉ C)
    (hlastH : Fin.last m ∉ I)
    (hχ : coeff m (valueV m (hm ▸ Prof.properPaddedInverse PF) jtSeries) =
      coeff m (valueV m L jtSeries))
    (hEA : E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    (hs : p + w < m + 1) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) p hs - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) p hs - E.A (-1)) i j = 0 := by
  subst hwid
  subst hm
  have hM : 2 ≤ span χ.D := (hχp.span_data hF).2.2.1
  obtain ⟨hr1, hr1'⟩ := chart_source_rows_initial hχp hF PF v hFeq (j := 1) le_rfl (by omega)
  rw [one_mul] at hr1 hr1'
  exact hopp_E_form E (Prof.isPaddedInverse_properPaddedInverse PF)
    hH (Prof.properPadded_zero_notMem PF) h0H (Prof.properPadded_last_notMem PF) hlastH hχ hEA hEAm
    hs hr1 hr1'

end SkewRestorationClock.Cell
