/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.PrivateReturnFinal
import SkewRestorationClock.Probes.FreeHeadCutsFinal

/-!
# `lem:private-return` with the free cuts derived

`lemPrivateReturn_final_layout` is `lemPrivateReturn_final` with the hypothesis `hfree` (free heads have
both cuts) replaced by its producer `Grid.freeHeadCuts_of_layout`: the layout input `LargeExtremes` of the
two readings of the mate, the sorted pairings of the proper board, and the source crossing entries
`SourceCrossZero` at the free boundaries.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries
  Matrix

variable {n : ℕ}

/-- **`lem:private-return` with the free cuts derived from the layout.** -/
theorem lemPrivateReturn_final_layout (PH : Profile n) (K : Diagram)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w Mw t : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span PH) LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp (Prof.span PH) (antiT LF) jtSeries) nFm p w Mw)
    (SHp : StripHyp (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) nHp p w Mw)
    (SHm : StripHyp (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) nHm
      p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1)))
    (large : ℕ → ℕ → Prop)
    (hlayP : LargeExtremes (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      large p w)
    (hlayM : LargeExtremes (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      large p w)
    (eH : (Finset.univ.image (Prof.properCol PH)) ≃ (Finset.univ.image (Prof.properRow PH)))
    (heH : ∀ c d : (Finset.univ.image (Prof.properCol PH)),
      ((c : Fin (Prof.span PH + 1)) : ℕ) < (d : Fin (Prof.span PH + 1)) →
        ((eH c : Fin (Prof.span PH + 1)) : ℕ) < ((eH d : Fin (Prof.span PH + 1)) : ℕ))
    (eH' : (Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding ≃
      (Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : (Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span PH + 1)) : ℕ) < (d : Fin (Prof.span PH + 1)) →
        ((eH' c : Fin (Prof.span PH + 1)) : ℕ) < ((eH' d : Fin (Prof.span PH + 1)) : ℕ))
    (hsrc : ∀ i ≤ Mw, ¬ (∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l) →
      SourceCrossZero (projOp (Prof.span PH) LF jtSeries) (projOp (Prof.span PH) (antiT LF) jtSeries)
          (i * p) p ∧
        SourceCrossZero (projOp (Prof.span PH) LF jtSeries)
          (projOp (Prof.span PH) (antiT LF) jtSeries) (i * p + (w + 1)) p)
    (hint : ∀ a l, large a l → IsCut (Prof.properPaddedInverse PH) (a * p) ∧
      IsCut (Prof.properPaddedInverse PH) (a * p + (l * p + w + 1)))
    (hcov : ∀ i < Mw, (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) → PrivateWindowWords PH.cells K p w i)
    (hstart : ∀ i < Mw, ¬ (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) →
      (i = 0 ∨ ¬ ¬ (∃ a l, large a l ∧ a ≤ i - 1 ∧ i - 1 < a + l)) →
        PrivateWindowWords PH.cells K p w i)
    {LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CT IT : Finset (Fin (Prof.span PH + 1))}
    (hT : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LT CT IT)
    (hcutT : ∀ a l, large a l → IsCut LT (a * p) ∧ IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ a l, large a l → ∀ hw : a * p + (l * p + w + 1) ≤ Prof.span PH + 1,
      winSel (a * p) (l * p + w) hw (Finset.univ.image (Prof.properCol PH)) =
          winSel (a * p) (l * p + w) hw CT ∧
        winSel (a * p) (l * p + w) hw (Finset.univ.image (Prof.properRow PH)) =
          winSel (a * p) (l * p + w) hw IT)
    {R R' : LambdaField⟦X⟧}
    (hUT : constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0)
    (hR : unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries =
      R * unitU (Prof.span PH) LT jtSeries)
    (hR' : unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries =
      R' * unitU (Prof.span PH) (antiT LT) jtSeries)
    (hrows : ∀ a l, large a l →
      LocalRowsAgree (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (projOp (Prof.span PH) LT jtSeries)
        (kOp (Prof.properPaddedInverse PH)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries))
        (kOp LT (unitU (Prof.span PH) LT jtSeries) (unitU (Prof.span PH) (antiT LT) jtSeries))
        (a * p) w)
    (hS : StripBounds (projOp (Prof.span PH) LT jtSeries)
      (kOp LT (unitU (Prof.span PH) LT jtSeries) (unitU (Prof.span PH) (antiT LT) jtSeries))
      p w Mw)
    (hlarge : ∀ a l, large a l → a + l ≤ Mw ∧ l ≤ t)
    (hgR : GriddedBelow p (t * p) R⁻¹) (hgR' : GriddedBelow p (t * p) R'⁻¹) :
    PrivateReturnFinal PH K LT R R' p w Mw large := by
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0H := Prof.properPadded_zero_notMem (P := PH)
  have hlastH := Prof.properPadded_last_notMem (P := PH)
  have hfree := freeHeadCuts_of_layout hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH'
    (p := p) (w := w) (Mw := Mw) (by omega) (by omega) large hlayP hlayM hsrc
  exact lemPrivateReturn_final PH K hF h0F hlastF hχ hw hMw hm SFp SFm SHp SHm stp stm hΔ large
    (fun j hj hnc => hfree j hj hnc) hint hcov hstart hT hcutT hsel hUT hR hR' hrows hS hlarge
    hgR hgR'

end SkewRestorationClock.Probes
