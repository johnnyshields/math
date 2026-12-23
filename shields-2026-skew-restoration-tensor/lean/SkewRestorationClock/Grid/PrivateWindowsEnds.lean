/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateWindowsEnds.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.PrivateReturnFinal4
import SkewRestorationClock.Probes.FlagsFromChain

/-!
# The private words of the mate from the upper triangles, the covered windows and the first window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): the two global end blocks on the mate carry the private word of `K`
(`lem:windows`), the covered windows carry it from the large interval, and the upper triangles of the
changes of the principal blocks make consecutive free windows equal.

`privateWindows_of_upper`: every private window carries the words of `K`.  The covered windows carry them
from the large interval.  A free window is compared with window `0`, which is free and carries the words of `K`
(`lem:windows`): the upper triangles of the changes of the principal blocks vanish between consecutive windows, so
the upper triangle of the block of window `i` equals that of window `0`, and both windows have their two cuts, so
the selections (the words) agree.  No run start and no last window is used.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries
  Matrix

/-- **Every private window carries the words of `K`**: the covered windows from the large interval, and a free
window from window `0`, which is free and carries the words of `K`, by the vanishing upper triangle of the
change of the principal blocks (summed along the chain) and the cuts of the two free windows. -/
theorem privateWindows_of_upper {n : ℕ} (PH : Profile n) (K : Diagram) {p w Mw : ℕ}
    (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    (hup : ∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0)
    (large : ℕ → ℕ → Prop)
    (hfree : ∀ j ≤ Mw, (¬ ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l) →
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (hint : ∀ a l, large a l → IsCut (Prof.properPaddedInverse PH) (a * p) ∧
      IsCut (Prof.properPaddedInverse PH) (a * p + (l * p + w + 1)))
    (hcov : ∀ i < Mw, (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) → PrivateWindowWords PH.cells K p w i)
    (h0free : ¬ ∃ a l, large a l ∧ a ≤ 0 ∧ 0 < a + l)
    (h0 : PrivateWindowWords PH.cells K p w 0) :
    ∀ i < Mw, PrivateWindowWords PH.cells K p w i := by
  classical
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0H := Prof.properPadded_zero_notMem (P := PH)
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  -- the upper triangle of the block of window `i` is that of window `0`
  have hsum : ∀ i, i < Mw → ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) x y =
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1) x y := by
    intro i
    induction i with
    | zero => intro _ x y _; rfl
    | succ j ih =>
      intro hj x y hxy
      have h1 := hup j (by omega) x y hxy
      rw [Matrix.sub_apply] at h1
      rw [sub_eq_zero.1 h1]
      exact ih (by omega) x y hxy
  intro i hi
  by_cases hc : ∃ a l, large a l ∧ a ≤ i ∧ i < a + l
  · exact hcov i hi hc
  intro r hr1 hr2
  have hMp : (i + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p (by omega)
  have e1 : (i + 1) * p = i * p + p := by ring
  have hws : (w + 1) + i * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
  have hws0 : (w + 1) + 0 * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
  have hcw := freeWindow_cuts (L := Prof.properPaddedInverse PH) (p := p) (w := w) (M := Mw)
    (i := i) large hfree hint (by omega) hc
  have hcw0 := freeWindow_cuts (L := Prof.properPaddedInverse PH) (p := p) (w := w) (M := Mw)
    (i := 0) large hfree hint (by omega) h0free
  have hcA : IsCut (Prof.properPaddedInverse PH) ((w + 1) + i * p) := by
    have := hcw.1; rwa [show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  have hcB : IsCut (Prof.properPaddedInverse PH) ((w + 1) + i * p + (p - w - 2 + 1)) := by
    rw [show (w + 1) + i * p + (p - w - 2 + 1) = (i + 1) * p by omega]; exact hcw.2
  have hcA0 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + 0 * p) := by
    have := hcw0.1; rwa [show 0 * p + (w + 1) = (w + 1) + 0 * p by ring] at this
  have hcB0 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + 0 * p + (p - w - 2 + 1)) := by
    rw [show (w + 1) + 0 * p + (p - w - 2 + 1) = (0 + 1) * p by omega]; exact hcw0.2
  obtain ⟨hC, hI⟩ := winSel_eq_of_upper_blk hH hws hws0 hcA hcB hcA0 hcB0
    (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) hU hH0 (hsum i hi)
  have key := words_eq_of_winSel PH (a := (w + 1) + i * p) (a' := (w + 1) + 0 * p)
    (w := p - w - 2) hws hws0 hC hI (by omega) (by omega) (by omega) (by omega) (r - (w + 1))
    (by omega)
  rw [show (w + 1) + i * p + (r - (w + 1)) = i * p + r by omega,
    show (w + 1) + 0 * p + (r - (w + 1)) = 0 * p + r by omega] at key
  have k0 := h0 r hr1 hr2
  exact ⟨key.2.trans k0.1, key.1.trans k0.2⟩

end SkewRestorationClock.Probes
