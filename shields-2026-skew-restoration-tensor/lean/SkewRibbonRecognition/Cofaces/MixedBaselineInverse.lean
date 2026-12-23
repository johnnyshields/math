-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBaselineInverse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBaselineInverse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBaselineInverse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaselineCuts
import SkewRibbonRecognition.Cofaces.MixedBaselineCounts

/-!
# The inverse of the mixed baseline vanishes across the copy cuts

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: "the final inverse
column is supported only on final mark columns at least `2r`, and the initial inverse row only on
initial mark rows at most `v`."  For any letters `h` vanishing at negative arguments and any
invertible baseline, the inverse entry from a column of a lower copy to a row of a higher copy is
zero, at the cut `2r` (`mixBaseline_inv_zero_two`) and at the cut `r` (`mixBaseline_inv_zero_one`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K]

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem mixBaseline_inv_zero_two (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) {m : ℕ}
    (hR : (mixRows ω).card = m) (hC : (mixCols ω s t).card = m)
    (hdet : (jtG h (decEnum (mixRows ω) hR) (decEnum (mixCols ω s t) hC)).det ≠ 0)
    (i j : Fin m) (hi : (ordBp ω).card ≤ i.val) (hj : j.val < (ordBp ω).card) :
    (jtG h (decEnum (mixRows ω) hR) (decEnum (mixCols ω s t) hC))⁻¹ i j = 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  exact jt_inv_zero_of_threshold h hneg _ _ hR hC (2 * ω.period) (ordBp ω).card
    (card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (ordBp_bounds (ω := ω)) (ordBm_bounds (ω := ω)) rfl)
    (card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph))
    hdet i j hi hj

theorem mixBaseline_inv_zero_one (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) {m : ℕ}
    (hR : (mixRows ω).card = m) (hC : (mixCols ω s t).card = m)
    (hdet : (jtG h (decEnum (mixRows ω) hR) (decEnum (mixCols ω s t) hC)).det ≠ 0)
    (i j : Fin m) (hi : (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) ≤ i.val)
    (hj : j.val < (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card)) :
    (jtG h (decEnum (mixRows ω) hR) (decEnum (mixCols ω s t) hC))⁻¹ i j = 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  exact jt_inv_zero_of_threshold h hneg _ _ hR hC ω.period
    ((ordBp ω).card + ((ordBm ω).card + (ordBp ω).card))
    (card_filter_one_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (ordBp_bounds (ω := ω)) (ordBm_bounds (ω := ω)) rfl rfl)
    (card_filter_one_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
      (card_ordBm_eq_ordCm hl hc hph).symm)
    hdet i j hi hj

end Z

end SkewRibbonRecognition
