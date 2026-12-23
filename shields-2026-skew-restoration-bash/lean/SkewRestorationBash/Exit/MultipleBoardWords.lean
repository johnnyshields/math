/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePackedGapBoard
import SkewRestorationBash.Exit.CellsCentralWords

/-!
# Equal central boards give equal central words

Two actual central boards, of two connected diagrams at two windows of the same width, with the
same row set and the same column set read the same words at the corresponding absolute positions.
This is the last step of every central-word conclusion: a gap board of the mate is shown equal to
the reference board, and the words follow.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Boards with equal flag sets read equal words at the corresponding interior positions. -/
theorem central_boards_words_eq {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') {n n' a a' d : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hT' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    (hw : a + (d + 1) ≤ n + 1) (hw' : a' + (d + 1) ≤ n' + 1)
    (B : CentralReadingBoard hT hw) (B' : CentralReadingBoard hT' hw')
    (hr : B.board.rows = B'.board.rows) (hc : B.board.cols = B'.board.cols)
    (i : Fin (d + 1)) (hi : 0 < a + i.val) (hi' : 0 < a' + i.val) :
    Xw D (((a + i.val : ℕ)) : ℤ) = Xw D' (((a' + i.val : ℕ)) : ℤ) ∧
      Yw D (((a + i.val : ℕ)) : ℤ) = Yw D' (((a' + i.val : ℕ)) : ℤ) := by
  have wk := CentralReadingBoard.word_membership hD hT hw B i hi
  have wk' := CentralReadingBoard.word_membership hD' hT' hw' B' i hi'
  have hspan : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hT
  have hspan' : (span D' : ℤ) = ((n' + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD').trans hT'
  have hdi := i.isLt
  constructor
  · apply cells_bit_eq_of_iff
    · exact Xw_bit hD (by positivity) (by rw [hspan]; push_cast; omega)
    · exact Xw_bit hD' (by positivity) (by rw [hspan']; push_cast; omega)
    · rw [← wk.1, ← wk'.1, hr]
  · apply cells_bit_eq_of_iff
    · exact Yw_bit hD (by positivity) (by rw [hspan]; push_cast; omega)
    · exact Yw_bit hD' (by positivity) (by rw [hspan']; push_cast; omega)
    · rw [← wk.2, ← wk'.2, hc]

/-- The mate's gap board at the window after a child equals the board of the source at grid `0`
exactly when the words agree: in particular, equal boards give the mark's native central words. -/
theorem packed_gap_words_of_board_eq {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (SkewRibbonPeriod.interior D)).card + 1 +
      ∑ C ∈ edgeComponents (SkewRibbonPeriod.interior D), span C)
    {n d j : ℕ} (hj : j + 1 < span D)
    (hend : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), η.period.toNat ≤ span Y ∧
      ∃ a t : ℕ, (minContent Y - minContent H).toNat = a * η.period.toNat ∧
      span Y = t * η.period.toNat + η.width ∧ j = a + t)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hF : IsConnectedSkew (η.compose D))
    (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (B₀ : CentralReadingBoard hFT hB)
    (hr : ∀ A : CentralReadingBoard hHT hA, A.board.rows = B₀.board.rows)
    (hc : ∀ A : CentralReadingBoard hHT hA, A.board.cols = B₀.board.cols)
    (i : Fin (d + 1)) :
    Xw H (((j * η.period.toNat + (η.width + 1) + i.val : ℕ)) : ℤ) =
        Xw (η.compose D) (((0 * η.period.toNat + (η.width + 1) + i.val : ℕ)) : ℤ) ∧
      Yw H (((j * η.period.toNat + (η.width + 1) + i.val : ℕ)) : ℤ) =
        Yw (η.compose D) (((0 * η.period.toNat + (η.width + 1) + i.val : ℕ)) : ℤ) := by
  obtain ⟨A⟩ := packed_mate_gap_board hη hq hD hD2 hH hwhole hspan hpacked hj hend hp hA hHT
  exact central_boards_words_eq hH hF hHT hFT hA hB A B₀ (hr A) (hc A) i (by omega) (by omega)

end SkewRestorationBash
