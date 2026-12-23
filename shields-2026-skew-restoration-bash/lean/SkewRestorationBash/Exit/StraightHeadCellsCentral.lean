/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadReflection
import SkewRestorationBash.Exit.CellsCentralWords

/-!
# Every central board of the mate has the same determinant and rank (pure-cell exit)

The central words of the mate equal those of the actual child at every interval
(`cells_central_words_gap`), so all of its central reading boards have the same flag sets, hence
the same determinant and the same rank.  Together with the reflection identification this gives
the paired identities of `a27central:identities` in the pure-cell setting with no further input.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- All central reading boards of the mate of a pure-cell source have the same determinant. -/
theorem cells_central_boards_det_const {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {k : ℕ} (hk : k < span C)
    {hA : k * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    {h0 : 0 * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    (Bk : CentralReadingBoard hT hA) (B0 : CentralReadingBoard hT h0) :
    Bk.board.det = B0.board.det := by
  obtain ⟨Y, -, -, hwords⟩ := cells_central_words_gap hη hq hC hC₂ hd hne hH hwhole hM hspan hp
  exact central_board_det_const hH hwords hk (by omega) Bk B0

/-- All central reading boards of the mate have the same rank. -/
theorem cells_central_boards_rank_const {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {k : ℕ} (hk : k < span C)
    {hA : k * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    {h0 : 0 * η.period.toNat + (η.width + 1) + (d + 1) ≤ n + 1}
    (Bk : CentralReadingBoard hT hA) (B0 : CentralReadingBoard hT h0) :
    Bk.board.rows.card = B0.board.rows.card := by
  obtain ⟨Y, -, -, hwords⟩ := cells_central_words_gap hη hq hC hC₂ hd hne hH hwhole hM hspan hp
  have hpos1 : 0 < k * η.period.toNat + (η.width + 1) := by omega
  have hpos2 : 0 < 0 * η.period.toNat + (η.width + 1) := by omega
  have e1 := Bk.rows_eq hH hpos1
  have e2 := B0.rows_eq hH hpos2
  rw [e1, e2]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(hwords k hk i).1, show 0 * η.period.toNat + (η.width + 1) + i.val = (η.width + 1) + i.val
    by ring, ← (hwords 0 (by omega) i).1]
  simp

end SkewRestorationBash
