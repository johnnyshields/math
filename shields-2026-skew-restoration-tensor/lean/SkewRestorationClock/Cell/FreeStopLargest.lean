/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopLargest.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopChartSig

/-!
# The first-row signature facts of `lem:free-stop` from a largest signature that occurs once

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "Suppose a greatest signature before the stop occurs exactly once [...]
`r = r_1(e_d) ≠ 0`", with «Nonspanning heads» (`sec:heads`): "the paired first row fixes `d` and all
signatures of span `d` with multiplicity on the mate".

`LargestOnceAt Lp Lm a w d` is `Operators.LargestOnce` with the span `d` fixed: the pair of the
window `a` has the largest initial signature of span `d`, occurring in one of the two reads and not
as the same entry in both.  `firstRowSigAt_of_largestOnce`: for the board data of `lem:enter` at the
window `s`, a largest signature of span `d` occurring once in the source pair `(LF, antiT LF)` gives
`FirstRowSigAt` for the mate (`hrz` above `d`, `hrd` at `d`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **A largest signature of span `d` occurring once in the pair at the window `a`.** -/
def LargestOnceAt {m : ℕ} (Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a w d : ℕ) :
    Prop :=
  0 < d ∧ d ≤ w ∧ (ReadSig Lp a d ∨ ReadSig Lm a d) ∧
    (∀ d', d < d' → d' ≤ w → ¬ ReadSig Lp a d' ∧ ¬ ReadSig Lm a d') ∧
    ¬ (ReadSig Lp a d ∧ ReadSig Lm a d ∧
      Operators.blk Lp a a (d + 1) 0 (Fin.last d) = Operators.blk Lm a a (d + 1) 0 (Fin.last d))

theorem largestOnce_of_at {m : ℕ} {Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {a w d : ℕ} (h : LargestOnceAt Lp Lm a w d) : LargestOnce Lp Lm a w :=
  ⟨d, h⟩

/-- **The bare first row of a window vanishes above the largest signature.** -/
theorem bare_row0_zero_of_noSig {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w d : ℕ} (hca : IsCut L a)
    (hcaw : IsCut L (a + (w + 1))) (hdw : d ≤ w)
    (hno : ∀ d', d < d' → d' ≤ w → ¬ ReadSig L a d') :
    ∀ y : Fin (w + 1), d < (y : ℕ) → Operators.blk L a a (w + 1) 0 y = 0 := by
  intro y hy
  have hyw : (y : ℕ) < w + 1 := y.2
  have := row0_ne_zero_iff_readSig he hweak hL hca hcaw (d := (y : ℕ)) (by omega) hyw
    (fun d' h1 h2 => hno d' (by omega) h2)
  by_contra hne
  exact hno y hy (by omega) (this.mp hne)

/-- **`FirstRowSigAt` for the mate from a largest source signature occurring once.** -/
theorem firstRowSigAt_of_largestOnce {m w s d : ℕ} (D : EnterBoardData m w s)
    (h : LargestOnceAt D.LF (antiT D.LF) s w d) :
    FirstRowSigAt D.LH w s d (by have := h.2.1; omega) := by
  obtain ⟨hd, hdw, hR, hno, honce⟩ := h
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  obtain ⟨eF, heF, hwF⟩ := Windows.exists_sorted_weak_pairing D.hF
  have hdw' : d < w + 1 := by omega
  refine firstRowSigAt_of_data D hd hdw' he hweak heF hwF ?_ ?_ ?_
  · exact bare_row0_zero_of_noSig heF hwF D.hF D.cF1 D.cF2 hdw
      (fun d' h1 h2 => (hno d' h1 h2).1)
  · exact bare_row0_zero_of_noSig (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.cG1 D.cG2 hdw (fun d' h1 h2 => (hno d' h1 h2).2)
  · exact source_row0_ne_of_largestOnce heF hwF (turnPair_mono eF heF) (turnPair_weak eF hwF)
      D.hF (board_antiT D.hF D.h0F D.hlastF).1 D.cF1 D.cF2 D.cG1 D.cG2 hd hdw' hR hno honce

end SkewRestorationClock.Cell
