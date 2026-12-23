/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceHeadSumsCells
import SkewRestorationClock.Cell.B20E
import SkewRestorationClock.Cell.B20Free
import SkewRestorationClock.Cell.B20Mate
import SkewRestorationClock.Windows.BordersWinB20

/-!
# `freeFirst_of_setting` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`b20_freeFirst_of_setting` instantiates `freeFirst_of_setting` at the nonribbon pair
`(b20Partner, b20Mate)`, `p = 3`, `w = 2`, with every hypothesis discharged: the `Setting` and the
windows of `lem:windows` (`b20_windows`), the first occurrence of the mate at `9 > s = 5`, the cuts of
the mate board, the paired end equality of the mate (from that of the cell), and `SourceHeadSums`
(`sourceHeadSums_of_cells`: the source cells carry the board of the mate's cell, the first border
of the source is not matched with the first border of the mate).  The hypotheses of
`freeFirst_of_setting` are therefore jointly satisfiable.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  Matrix PowerSeries

/-- **`eq:free-first` at the `N = 20`b pair through `freeFirst_of_setting`.** -/
theorem b20_freeFirst_of_setting :
    ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) 3 3
          (2 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
          (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1) *ᵥ x := by
  have hwin := b20_windows
  rw [b20_f_mate] at hwin
  obtain ⟨S, hW⟩ := hwin
  have hr := S.O₂.r_pos
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  obtain ⟨LY, CY, IY, hY, hCs, hIs⟩ :=
    child_board_sel S.O₂.mate S.hs hr S.hd (S.O₂.mate_occ_eq hr)
  have hK : IsChildBoard S.O₂.mate 0 LY CY IY := ⟨hY, hCs, hIs⟩
  obtain ⟨c3, cT3⟩ := b20G_boardCuts
  obtain ⟨-, -, c6, c18, -, -, -⟩ := b20Mate_cuts
  have hsa : 5 < S.O₂.a 1 := by
    rw [show S.O₂.a 1 = 9 from b20Mate_start S.O₂ hr]; norm_num
  have hWA : WindowsAgree 3 (compProfile (S.O₂.flags.comp 0 hr)).cells b20Mate.cells := by
    have := hW 1 hr
    simpa only [Setting.cellOf, hr, dite_true] using this
  have cFR : IsCut (Prof.properPaddedInverse b20Mate) (Prof.span b20Mate + 1 - 3) := by
    have e : Prof.span b20Mate + 1 - 3 = 18 := by rw [hsp]
    rw [e]; exact c18
  have e18 : Prof.span b20Mate - 2 = 18 := by rw [hsp]
  -- the paired end equality of the mate from that of the cell
  have hpairedK := b20_hpaired hK
  have hA := (b20G_window_heads S.O₂ hr hK).1
  have hT := b20G_T_plus S.O₂ hr hK
  have hpaired : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
      InKe 2 (((Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
            jtSeries) 0 0 (2 + 1) -
          Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
            (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1)) -
        adj (gram 2 b20W)
          (Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
            0 0 (2 + 1) -
          Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
            (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1))) *ᵥ x) := by
    intro x hx
    have := hpairedK x hx
    rw [e18, hA, hT]
    exact this
  -- the source head sums
  obtain ⟨hT1, hT2⟩ := b20E_T hK hpairedK
  have hgramY := (b20G_window_heads S.O₂ hr hK).2
  have hcut := b20G_childCuts S.O₂ hr hK
  have hne : S.O₁.a 1 ≠ S.O₂.a 1 := by
    have h6 : S.O₁.a 1 = 6 := b20Src_start S.O₁ S.O₁.r_pos
    have h9 : S.O₂.a 1 = 9 := b20Mate_start S.O₂ hr
    omega
  have hLY : ∀ (k : ℕ) (LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY' IY' : Finset (Fin (5 + 1))), k < S.O₁.r → IsChildBoard S.O₁.mate k LY' CY' IY' →
      LY' = LY := by
    intro k LY' CY' IY' hk h'
    obtain ⟨e1, e2⟩ := b20Src_childSel S.O₁ hk h'
    obtain ⟨e1', e2'⟩ := b20G_childSel S.O₂ hr hK
    have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY CY' IY' := by
      rw [e1, e2, ← e1', ← e2']; exact hK.1
    exact h'.1.unique h2
  obtain ⟨c15, c18s, k3, k6⟩ := b20Src_parentCuts
  obtain ⟨LY0, CY0, IY0, hY0, hC0, hI0⟩ :=
    child_board_sel S.O₁.mate S.hs S.O₁.r_pos S.hd (S.O₁.mate_occ_eq S.O₁.r_pos)
  have h0 : IsChildBoard S.O₁.mate 0 LY0 CY0 IY0 := ⟨hY0, hC0, hI0⟩
  have hL0 : LY0 = LY := hLY 0 LY0 CY0 IY0 S.O₁.r_pos h0
  have hgramP : ∀ i, i ≤ 2 →
      coeff i (boardW (Prof.span b20Partner) (Prof.properPaddedInverse b20Partner) jtSeries) =
        coeff i b20W := fun i hi =>
    ((b20Src_window_heads S.O₁ S.O₁.r_pos h0).2 i hi).symm.trans (by rw [hL0]; exact hgramY i hi)
  have hcap : InitialCap (Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1))
      (Operators.blk (projOp (Prof.span b20Partner) (Prof.properPaddedInverse b20Partner) jtSeries)
        15 15 (2 + 1)) := by
    rw [← hL0]; exact b20Src_hcap S.O₁ S.O₁.r_pos h0
  have hsums := sourceHeadSums_of_cells (a := 15) S (by norm_num) hne (b20E LY hpairedK) hLY hcut
    hcut hgramY hT1 hT2 (by rw [b20Partner_span]) c15 c18s k3 k6 hgramP hcap
  have hTs : Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1) +
      Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
        jtSeries) (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1) =
      (b20E LY hpairedK).T 1 + (b20E LY hpairedK).T (-1) := by
    rw [e18, hT1, hT2, b20G_T_plus S.O₂ hr hK, b20G_T_minus S.O₂ hr hK]
  rw [← hTs] at hsums
  exact freeFirst_of_setting S (by norm_num) (by norm_num) hsa hWA c3 cT3 c3 cFR c6 hpaired hsums

end SkewRestorationClock.Cell
