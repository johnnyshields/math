/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/EndBlocks.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Ribbon.WindowFlags
import SkewRestorationClock.Grid.PrivateBitsChain
import SkewRestorationClock.Probes.SelFromWords

/-!
# The end traces and the stationary blocks from the cuts and the flags of the windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The two end private blocks on the mate agree separately in each read ...:
they are the same private word of `K` with the same gauges" and "The paired principal sums agree and are
stationary by the source strip."

For a padded inverse `L` of the heat series with cuts at both ends of two private windows, the principal
blocks of `P = M_{1/U} L M_V` on the windows are equal when the window selections are
(`Ribbon.blk_projOpOf_congr_flags`).  `stp_of_flags` is the stationarity of the principal blocks along the
windows `(w + 1) + i p`; `hΔ_of_flags` is the equality of the end traces; `winSel_eq_of_words2` reads the
flags off the words of a profile.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

section Blocks

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}

/-- **Stationarity of the principal blocks along the private windows** from the cuts at the window
boundaries and the equality of the flags. -/
theorem stp_of_flags (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {p w Mw : ℕ}
    (hwin : ∀ i ≤ Mw - 1, (w + 1) + i * p + (p - w - 2 + 1) ≤ m + 1)
    (hcut : ∀ i ≤ Mw - 1, IsCut L ((w + 1) + i * p) ∧ IsCut L ((w + 1) + i * p + (p - w - 2 + 1)))
    (hC : ∀ i (hi : i ≤ Mw - 1), winSel ((w + 1) + i * p) (p - w - 2) (hwin i hi) C =
      winSel ((w + 1) + 0 * p) (p - w - 2) (hwin 0 (Nat.zero_le _)) C)
    (hI : ∀ i (hi : i ≤ Mw - 1), winSel ((w + 1) + i * p) (p - w - 2) (hwin i hi) I =
      winSel ((w + 1) + 0 * p) (p - w - 2) (hwin 0 (Nat.zero_le _)) I) :
    ∀ i ≤ Mw - 1, blk (projOp m L jtSeries) ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
      blk (projOp m L jtSeries) ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1) := by
  intro i hi
  exact blk_projOpOf_congr_flags hL (hwin i hi) (hwin 0 (Nat.zero_le _)) (hcut i hi).1 (hcut i hi).2
    (hcut 0 (Nat.zero_le _)).1 (hcut 0 (Nat.zero_le _)).2 (hC i hi) (hI i hi) _

/-- `stp_of_flags` in the shape of the hypothesis `stp` of `blockChange_of_strip`. -/
theorem stp_of_flags' (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {p w Mw : ℕ}
    (hwin : ∀ i ≤ Mw - 1, (w + 1) + i * p + (p - w - 2 + 1) ≤ m + 1)
    (hcut : ∀ i ≤ Mw - 1, IsCut L ((w + 1) + i * p) ∧ IsCut L ((w + 1) + i * p + (p - w - 2 + 1)))
    (hC : ∀ i (hi : i ≤ Mw - 1), winSel ((w + 1) + i * p) (p - w - 2) (hwin i hi) C =
      winSel ((w + 1) + 0 * p) (p - w - 2) (hwin 0 (Nat.zero_le _)) C)
    (hI : ∀ i (hi : i ≤ Mw - 1), winSel ((w + 1) + i * p) (p - w - 2) (hwin i hi) I =
      winSel ((w + 1) + 0 * p) (p - w - 2) (hwin 0 (Nat.zero_le _)) I) :
    ∀ i ≤ Mw - 1, blk (projOp m L jtSeries) ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) =
      blk (projOp m L jtSeries) (w + 1) (w + 1) (p - w - 2 + 1) := by
  intro i hi
  have := stp_of_flags hL hwin hcut hC hI i hi
  simpa using this

/-- **The end traces agree** when the end windows have equal flags and are cut at both ends. -/
theorem hΔ_of_flags (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {p w Mw : ℕ}
    (hwin : ∀ i ≤ Mw - 1, (w + 1) + i * p + (p - w - 2 + 1) ≤ m + 1)
    (hcut : ∀ i ≤ Mw - 1, IsCut L ((w + 1) + i * p) ∧ IsCut L ((w + 1) + i * p + (p - w - 2 + 1)))
    (hC : winSel ((w + 1) + (Mw - 1) * p) (p - w - 2) (hwin (Mw - 1) le_rfl) C =
      winSel ((w + 1) + 0 * p) (p - w - 2) (hwin 0 (Nat.zero_le _)) C)
    (hI : winSel ((w + 1) + (Mw - 1) * p) (p - w - 2) (hwin (Mw - 1) le_rfl) I =
      winSel ((w + 1) + 0 * p) (p - w - 2) (hwin 0 (Nat.zero_le _)) I) :
    ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp m L jtSeries) ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p)
            (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp m L jtSeries) ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1)) := by
  intro v _
  have hb : blk (projOp m L jtSeries) ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p)
        (p - w - 2 + 1) =
      blk (projOp m L jtSeries) ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1) :=
    blk_projOpOf_congr_flags hL (hwin (Mw - 1) le_rfl) (hwin 0 (Nat.zero_le _))
      (hcut (Mw - 1) le_rfl).1 (hcut (Mw - 1) le_rfl).2 (hcut 0 (Nat.zero_le _)).1
      (hcut 0 (Nat.zero_le _)).2 hC hI _
  rw [hb]

end Blocks

section Words

variable {n : ℕ}

/-- **The flags of two windows of a profile from their words.** -/
theorem winSel_eq_of_words2 (PH : Profile n) {a a' len : ℕ}
    (hw : a + (len + 1) ≤ Prof.span PH + 1) (hw' : a' + (len + 1) ≤ Prof.span PH + 1)
    (ha : 0 < a) (ha' : 0 < a') (hs : a + len < Prof.span PH) (hs' : a' + len < Prof.span PH)
    (hY : ∀ y, y ≤ len → wordY PH.cells (a + y) = wordY PH.cells (a' + y))
    (hX : ∀ y, y ≤ len → wordX PH.cells (a + y) = wordX PH.cells (a' + y)) :
    winSel a len hw (Finset.univ.image (Prof.properCol PH)) =
        winSel a' len hw' (Finset.univ.image (Prof.properCol PH)) ∧
      winSel a len hw (Finset.univ.image (Prof.properRow PH)) =
        winSel a' len hw' (Finset.univ.image (Prof.properRow PH)) := by
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol PH hw j (by omega), word_iff_mem_properCol PH hw' j (by omega),
      hY j (by have := j.2; omega)]
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properRow PH hw j (by have := j.2; omega),
      word_iff_mem_properRow PH hw' j (by have := j.2; omega), hX j (by have := j.2; omega)]

end Words

end SkewRestorationClock.Probes
