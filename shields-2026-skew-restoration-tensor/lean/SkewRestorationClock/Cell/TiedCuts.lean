/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TiedCuts.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.TiedHendBoard
import SkewRestorationClock.Strip.Band

/-!
# The cuts of the tied middle windows from heights

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, tied case): "The first and reflected last internal heads are free; the required
subcuts transfer at those sites."

`source_cuts_of_heights`: a position `q` with source heights `H(q - 1) = H(span - q) = 1` is a cut
of the proper padded inverse of the source and of its turn.  `tied_end_cuts` collects the nine cuts
of `tied_hend_board` (the source and the mate, both readings, at the two ends of the middle window
of the initial head, and the source cut at the window of the terminal head) from four heights.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Words

/-- **A position of height one on both sides is a cut of the source board and of its turn.** -/
theorem source_cuts_of_heights {r : ℕ} (PF : Profile (r + 1)) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : q ≤ Prof.span PF) (h1 : heightB PF.cells (q - 1) = 1)
    (h2 : heightB PF.cells (Prof.span PF - q) = 1) :
    IsCut (Prof.properPaddedInverse PF) q ∧ IsCut (antiT (Prof.properPaddedInverse PF)) q := by
  refine ⟨Strip.isCut_properPadded_generic PF hq1 hq h1, ?_⟩
  refine isCut_antiT_of _ (by omega) ?_
  refine Strip.isCut_properPadded_generic PF (by omega) (by omega) ?_
  rwa [show Prof.span PF + 1 - q - 1 = Prof.span PF - q by omega]

/-- **The nine cuts of `tied_hend_board` from four heights.**  For the proper padded inverse `LF`
of the source profile of span `J + (d + 1 + L + 1 + d)` and a mate board `LH` with the same
terminal value, the cuts at the two ends of the middle window `[d + 1, d + L + 2)` of `LF`, of its
turn and of `LH` and its turn, and the cut of `LF` at the window `J + d + 1`, follow from the
heights `H(d) = H(d + L + 1) = H(J + d) = H(J + d + L + 1) = 1`. -/
theorem tied_end_cuts {r : ℕ} (PF : Profile (r + 1))
    {LH : Matrix (Fin (Prof.span PF + 1)) (Fin (Prof.span PF + 1)) LambdaField}
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (hχ : PowerSeries.coeff (Prof.span PF)
        (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      PowerSeries.coeff (Prof.span PF) (valueV (Prof.span PF) LH jtSeries))
    {d L J : ℕ} (hm : Prof.span PF = J + (d + 1 + L + 1 + d))
    (hd : heightB PF.cells d = 1) (hdL : heightB PF.cells (d + L + 1) = 1)
    (hJ : heightB PF.cells (J + d) = 1) (hJL : heightB PF.cells (J + d + L + 1) = 1) :
    IsCut (Prof.properPaddedInverse PF) (d + 1) ∧
      IsCut (Prof.properPaddedInverse PF) (d + 1 + L + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (d + 1 + L + 1) ∧
      IsCut LH (d + 1) ∧ IsCut LH (d + 1 + L + 1) ∧
      IsCut (antiT LH) (d + 1) ∧ IsCut (antiT LH) (d + 1 + L + 1) ∧
      IsCut (Prof.properPaddedInverse PF) (J + (d + 1)) := by
  have hF := Prof.isPaddedInverse_properPaddedInverse PF
  have h0F := Prof.properPadded_zero_notMem PF
  have hlF := Prof.properPadded_last_notMem PF
  obtain ⟨a1, a2⟩ := source_cuts_of_heights PF (q := d + 1) (by omega) (by omega)
    (by simpa using hd) (by rw [show Prof.span PF - (d + 1) = J + d + L + 1 by omega]; exact hJL)
  obtain ⟨b1, b2⟩ := source_cuts_of_heights PF (q := d + 1 + L + 1) (by omega) (by omega)
    (by rw [show d + 1 + L + 1 - 1 = d + L + 1 by omega]; exact hdL)
    (by rw [show Prof.span PF - (d + 1 + L + 1) = J + d by omega]; exact hJ)
  obtain ⟨c1, c2⟩ := isCut_transfer hF hH h0F h0H hlF hlastH hχ a1 a2
  obtain ⟨e1, e2⟩ := isCut_transfer hF hH h0F h0H hlF hlastH hχ b1 b2
  refine ⟨a1, b1, a2, b2, c1, e1, c2, e2, ?_⟩
  exact Strip.isCut_properPadded_generic PF (by omega) (by omega)
    (by rw [show J + (d + 1) - 1 = J + d by omega]; exact hJ)

end SkewRestorationClock.Cell
