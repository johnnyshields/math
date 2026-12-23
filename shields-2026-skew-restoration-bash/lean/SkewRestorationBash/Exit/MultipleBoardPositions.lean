/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkFlags
import SkewRestorationBash.Exit.MultipleGapWords

/-!
# From equal position sets to the board identification of the packed gap words

`packed_gap_words_of_boards` asks, for the mate's central board `A` at grid `j` and the source's
board `B₀` at grid `0`, that the two boards have the same row and column flag sets.  A
`CentralReadingBoard` records its flags by membership of the window positions in the literal row and
column position sets of the profile.  Those position sets are the proper rows `ξ_{k+1}` and columns
`ζ_k` of the profile (`rowPos_cast`, with last column zero).  So the board identification follows
from the equality of the two position sets on the two windows, which is what the flag lemmas of
`MultipleLinkFlags` and the band recognition produce.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast)

section Positions

variable {m : ℕ} (P : SkewGluing.Profile m)

theorem mem_range_rowPos_iff (y : ℕ) :
    y ∈ Set.range (rowPos (profileBetaDiagram P)) ↔
      (y : ℤ) ∈ Set.range (fun k : Fin m => P.xi k.succ) := by
  have hz : P.zeta (Fin.last m) = 0 := P.zeta_last
  have hc (k : Fin m) : (rowPos (profileBetaDiagram P) k : ℤ) = P.xi k.succ := by
    rw [rowPos_cast]
    change P.xi k.succ - P.zeta (Fin.last m) = _
    rw [hz, sub_zero]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (hc k).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by exact_mod_cast (hc k).trans hk⟩

theorem mem_range_colPos_iff (y : ℕ) :
    y ∈ Set.range (colPos (profileBetaDiagram P)) ↔
      (y : ℤ) ∈ Set.range (fun k : Fin m => P.zeta k.castSucc) := by
  have hz : P.zeta (Fin.last m) = 0 := P.zeta_last
  have hc (k : Fin m) : (colPos (profileBetaDiagram P) k : ℤ) = P.zeta k.castSucc := by
    rw [colPos_cast]
    change P.zeta k.castSucc - P.zeta (Fin.last m) = _
    rw [hz, sub_zero]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (hc k).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by exact_mod_cast (hc k).trans hk⟩

end Positions

/-- **Equal position sets give equal board flag sets.** -/
theorem central_boards_eq_of_positions {D D' : Diagram} {n n' a a' d : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hT' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : a + (d + 1) ≤ n + 1} {hw' : a' + (d + 1) ≤ n' + 1}
    (B : CentralReadingBoard hT hw) (B' : CentralReadingBoard hT' hw')
    (hr : ∀ i : Fin (d + 1), ((a + i.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin (cellProfile D).1 => (cellProfile D).2.xi k.succ) ↔
      ((a' + i.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin (cellProfile D').1 => (cellProfile D').2.xi k.succ))
    (hc : ∀ i : Fin (d + 1), ((a + i.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin (cellProfile D).1 => (cellProfile D).2.zeta k.castSucc) ↔
      ((a' + i.val : ℕ) : ℤ) ∈ Set.range (fun k : Fin (cellProfile D').1 => (cellProfile D').2.zeta k.castSucc)) :
    B.board.rows = B'.board.rows ∧ B.board.cols = B'.board.cols := by
  constructor
  · ext i
    rw [B.rows, B'.rows]
    unfold chartBeta
    rw [mem_range_rowPos_iff, mem_range_rowPos_iff]
    exact hr i
  · ext i
    rw [B.cols, B'.cols]
    unfold chartBeta
    rw [mem_range_colPos_iff, mem_range_colPos_iff]
    exact hc i

/-- **Packed gap words from equal position sets.**  For the gap words at grid `j`, it suffices that
the source has a central board at grid `0` and that the literal row and column position sets of the
mate's profile on its window at grid `j` agree with the source's on its window at grid `0`.  The
position sets are what the numerator's flags, recognized from its returned band
(`window_flags_eq_of_upper_bands`) and identified with the mate's by `link_row_mem_iff` and the
cap versions, supply. -/
theorem packed_gap_words_of_positions {η : MarkedInner} (hLN : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C)
    {j : ℕ} (hj : j + 1 < span D)
    (hend : ∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t' : ℕ,
      (minContent Y - minContent H).toNat = a * η.period.toNat ∧
      span Y = t' * η.period.toNat + η.width ∧ j = a + t')
    (hexists : ∀ {n d : ℕ} (_hp : η.width + 1 + (d + 1) = η.period.toNat)
      (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      Nonempty (CentralReadingBoard hFT hB))
    (hpos : ∀ {n d : ℕ} (_hp : η.width + 1 + (d + 1) = η.period.toNat)
      (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hB : (0 * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hFT : (cellProfile (η.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      (∀ i : Fin (d + 1),
        (((j * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile H).1 => (cellProfile H).2.xi k.succ) ↔
          (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile (η.compose D)).1 =>
              (cellProfile (η.compose D)).2.xi k.succ)) ∧
      (∀ i : Fin (d + 1),
        (((j * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile H).1 => (cellProfile H).2.zeta k.castSucc) ↔
          (((0 * η.period.toNat + (η.width + 1)) + i.val : ℕ) : ℤ) ∈
            Set.range (fun k : Fin (cellProfile (η.compose D)).1 =>
              (cellProfile (η.compose D)).2.zeta k.castSucc))) :
    ∀ r : ℤ, η.widthZ < r → r < η.period →
      Xw H ((j : ℤ) * η.period + r) = Xw η.E r ∧ Yw H ((j : ℤ) * η.period + r) = Yw η.E r := by
  refine packed_gap_words_of_boards hLN hph hq hD hD2 hH hwhole hspan hpacked hj hend ?_
  intro n d hp hA hB hHT hFT A
  obtain ⟨B₀⟩ := hexists hp hB hFT
  obtain ⟨hr, hc⟩ := hpos hp hA hB hHT hFT
  exact ⟨B₀, central_boards_eq_of_positions A B₀ hr hc⟩

end SkewRestorationBash
