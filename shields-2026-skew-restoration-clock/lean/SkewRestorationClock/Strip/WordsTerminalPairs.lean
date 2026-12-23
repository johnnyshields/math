/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsEndSelPairs
import SkewRestorationClock.Cell.Pair20Schur
import SkewRestorationClock.Cell.PairN20bOcc

/-!
# The terminal blocks and the first coefficients of the cell board at the one-cell-child pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`terminal_of_setting` is `terminal_blocks_of_endSel` at a `Setting` with the end selection of
`endSel_of_composite_occ`: the height of the mate at `w` and at `span - w - 1`, and the balance
`Bal` at `p`, give the cuts at `w + 1` of the board and of its turn.  At the pairs `m6`, `N = 17`,
`q4`, `n6`, `N = 20`, `b20` all hypotheses are discharged: `m6_terminal`, `k4_terminal`,
`q4_terminal`, `n6_terminal`, `n20_terminal`, `b20_terminal` state `TerminalConcl` for a child
board of the first occurrence, and `m6_hWag`, ... the equality of the first `w + 1` coefficients of
the board of the cell and of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- The conclusion of `terminal_blocks_of_endSel`. -/
def TerminalConcl {n : ℕ} (P : Profile n) (s p w : ℕ)
    (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) : Prop :=
  Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) ∧
      (∀ i, i ≤ w → coeff i (boardW s LY jtSeries) =
        coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) ∧
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) 0 0
          (w + 1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1) ∧
      Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
          (Prof.span P - w) (Prof.span P - w) (w + 1) =
        Operators.blk (projOp s LY jtSeries) p p (w + 1) ∧
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
          (Prof.span P - w) (Prof.span P - w) (w + 1) =
        Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1)

/-- **The terminal blocks at a `Setting`** with equal end selections. -/
theorem terminal_of_setting {n m : ℕ} {P : Profile n} {Ps : Profile m} {f : Lambda}
    {s p w : ℕ} (S : Windows.Setting p w s f Ps P) (hs : p + w = s) (hwp : w < p)
    (hpP : p ≤ Prof.span P) (hH : heightB P.cells w = 1)
    (hH' : heightB P.cells (Prof.span P - w - 1) = 1) (hbal : Bal (profRows P) (profCols P) p)
    (hE : ∀ hr : 0 < S.O₂.r, EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) P (p - 1)) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1)))
      (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl P s p w LY := by
  have hr := S.O₂.r_pos
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel S.O₂.mate (by omega : 0 < s) (k := 0) hr
    S.hd (S.O₂.mate_occ_eq hr)
  have hsp : w + 1 ≤ Prof.span P := by omega
  have cM : IsCut (Prof.properPaddedInverse P) (w + 1) :=
    isCut_properPadded_generic P (by omega) hsp (by simpa using hH)
  have cMT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1) := by
    refine isCut_antiT_of _ (isCut_properPadded_generic P (by omega) (by omega) ?_)
    have e : Prof.span P + 1 - (w + 1) - 1 = Prof.span P - w - 1 := by omega
    rw [e]; exact hH'
  exact ⟨LY, CY, IY, ⟨hY, hC, hI⟩,
    terminal_blocks_of_endSel S.O₂ hr hs hwp hpP hH hbal (hE hr) cM cMT ⟨hY, hC, hI⟩⟩

/-- **The first coefficients of the cell board and of the mate board agree at a `Setting`.** -/
theorem hWag_of_setting {n m : ℕ} {P : Profile n} {Ps : Profile m} {f : Lambda}
    {s p w : ℕ} (S : Windows.Setting p w s f Ps P) (hs : p + w = s) (hwp : w < p)
    (hpP : p ≤ Prof.span P) (hH : heightB P.cells w = 1)
    (hH' : heightB P.cells (Prof.span P - w - 1) = 1) (hbal : Bal (profRows P) (profCols P) p)
    (hE : ∀ hr : 0 < S.O₂.r, EndSelAgree (compProfile (S.O₂.flags.comp 0 hr)) P (p - 1)) :
    ∀ i, i ≤ w →
      coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
        (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) := by
  have hr := S.O₂.r_pos
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel S.O₂.mate (by omega : 0 < s) (k := 0) hr
    S.hd (S.O₂.mate_occ_eq hr)
  have hsp : w + 1 ≤ Prof.span P := by omega
  have cM : IsCut (Prof.properPaddedInverse P) (w + 1) :=
    isCut_properPadded_generic P (by omega) hsp (by simpa using hH)
  have cMT : IsCut (antiT (Prof.properPaddedInverse P)) (w + 1) := by
    refine isCut_antiT_of _ (isCut_properPadded_generic P (by omega) (by omega) ?_)
    have e : Prof.span P + 1 - (w + 1) - 1 = Prof.span P - w - 1 := by omega
    rw [e]; exact hH'
  exact hWag_of_endSel S.O₂ hr hs hwp hpP hH hbal (hE hr) cM cMT ⟨hY, hC, hI⟩

theorem height_of_hv {n : ℕ} {B : Diagram} {P : Profile n} (hv : ∃ v, B = translate v P.cells)
    {k : ℕ} (hk : k ≤ Prof.span P) (h : heightB B k = 1) : heightB P.cells k = 1 :=
  (heightB_cells_of_translate hv hk).trans h

theorem n20Mate_hv : ∃ v, pairMark'.compose matOuter = translate v pairMate.cells :=
  ⟨(0, 0), by rw [pairMate_cells]; exact (Windows.translate_zero_diagram _).symm⟩

theorem m6_terminal :
    ∃ S : Windows.Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
      ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1)))
        (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl m6Mate 5 4 1 LY := by
  obtain ⟨S, -⟩ := m6_setting_two
  exact ⟨S, terminal_of_setting S (by norm_num) (by norm_num) (by rw [m6Mate_span]; norm_num)
    (height_of_hv m6Mate_hv (by rw [m6Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv m6Mate_hv (by rw [m6Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => m6_endSel S hr⟩

theorem m6_hWag :
    ∃ S : Windows.Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
      ∀ i, i ≤ 1 →
        coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
          (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
        coeff i (boardW (Prof.span m6Mate) (Prof.properPaddedInverse m6Mate) jtSeries) := by
  obtain ⟨S, -⟩ := m6_setting_two
  exact ⟨S, hWag_of_setting S (by norm_num) (by norm_num) (by rw [m6Mate_span]; norm_num)
    (height_of_hv m6Mate_hv (by rw [m6Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv m6Mate_hv (by rw [m6Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => m6_endSel S hr⟩

theorem k4_terminal :
    ∃ S : Windows.Setting 4 1 (9 - 4) (compProfile p4Mate_comp).schur p4Src p4Mate,
      ∃ (LY : Matrix (Fin ((9 - 4) + 1)) (Fin ((9 - 4) + 1)) LambdaField)
        (CY IY : Finset (Fin ((9 - 4) + 1)))
        (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl p4Mate (9 - 4) 4 1 LY := by
  obtain ⟨S, -⟩ := p4_setting
  exact ⟨S, terminal_of_setting S (by norm_num) (by norm_num) (by rw [p4Mate_span]; norm_num)
    (height_of_hv matP4Mate_hv (by rw [p4Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv matP4Mate_hv (by rw [p4Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => k4_endSel S hr⟩

theorem k4_hWag :
    ∃ S : Windows.Setting 4 1 (9 - 4) (compProfile p4Mate_comp).schur p4Src p4Mate,
      ∀ i, i ≤ 1 →
        coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
          (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
        coeff i (boardW (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries) := by
  obtain ⟨S, -⟩ := p4_setting
  exact ⟨S, hWag_of_setting S (by norm_num) (by norm_num) (by rw [p4Mate_span]; norm_num)
    (height_of_hv matP4Mate_hv (by rw [p4Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv matP4Mate_hv (by rw [p4Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => k4_endSel S hr⟩

theorem q4_terminal :
    ∃ S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
      ∃ (LY : Matrix (Fin (6 + 1)) (Fin (6 + 1)) LambdaField) (CY IY : Finset (Fin (6 + 1)))
        (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl q4Mate 6 4 2 LY := by
  obtain ⟨S, -⟩ := q4_setting
  exact ⟨S, terminal_of_setting S (by norm_num) (by norm_num) (by rw [q4Mate_span]; norm_num)
    (height_of_hv q4Mate_hv (by rw [q4Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv q4Mate_hv (by rw [q4Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => q4_endSel S hr⟩

theorem q4_hWag :
    ∃ S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
      ∀ i, i ≤ 2 →
        coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
          (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
        coeff i (boardW (Prof.span q4Mate) (Prof.properPaddedInverse q4Mate) jtSeries) := by
  obtain ⟨S, -⟩ := q4_setting
  exact ⟨S, hWag_of_setting S (by norm_num) (by norm_num) (by rw [q4Mate_span]; norm_num)
    (height_of_hv q4Mate_hv (by rw [q4Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv q4Mate_hv (by rw [q4Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => q4_endSel S hr⟩

theorem n6_terminal :
    ∃ S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
      ∃ (LY : Matrix (Fin (6 + 1)) (Fin (6 + 1)) LambdaField) (CY IY : Finset (Fin (6 + 1)))
        (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl n6Mate 6 4 2 LY := by
  obtain ⟨S, -⟩ := n6_setting
  exact ⟨S, terminal_of_setting S (by norm_num) (by norm_num) (by rw [n6Mate_span]; norm_num)
    (height_of_hv n6Mate_hv (by rw [n6Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv n6Mate_hv (by rw [n6Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => n6_endSel S hr⟩

theorem n6_hWag :
    ∃ S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
      ∀ i, i ≤ 2 →
        coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
          (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
        coeff i (boardW (Prof.span n6Mate) (Prof.properPaddedInverse n6Mate) jtSeries) := by
  obtain ⟨S, -⟩ := n6_setting
  exact ⟨S, hWag_of_setting S (by norm_num) (by norm_num) (by rw [n6Mate_span]; norm_num)
    (height_of_hv n6Mate_hv (by rw [n6Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv n6Mate_hv (by rw [n6Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => n6_endSel S hr⟩

theorem n20_terminal :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      ∃ (LY : Matrix (Fin ((11 - 6) + 1)) (Fin ((11 - 6) + 1)) LambdaField)
        (CY IY : Finset (Fin ((11 - 6) + 1)))
        (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl pairMate (11 - 6) 3 2 LY := by
  obtain ⟨S, -⟩ := pair_setting_unconditional
  exact ⟨S, terminal_of_setting S (by norm_num) (by norm_num) (by rw [pairMate_span]; norm_num)
    (height_of_hv n20Mate_hv (by rw [pairMate_span]; norm_num) (by decide +kernel))
    (height_of_hv n20Mate_hv (by rw [pairMate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => n20_endSel S hr⟩

theorem n20_hWag :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      ∀ i, i ≤ 2 →
        coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
          (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
        coeff i (boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) := by
  obtain ⟨S, -⟩ := pair_setting_unconditional
  exact ⟨S, hWag_of_setting S (by norm_num) (by norm_num) (by rw [pairMate_span]; norm_num)
    (height_of_hv n20Mate_hv (by rw [pairMate_span]; norm_num) (by decide +kernel))
    (height_of_hv n20Mate_hv (by rw [pairMate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => n20_endSel S hr⟩

theorem b20_terminal :
    ∃ S : Windows.Setting 3 2 (14 - 9) (compProfile b20Mate_comp).schur b20Partner b20Mate,
      ∃ (LY : Matrix (Fin ((14 - 9) + 1)) (Fin ((14 - 9) + 1)) LambdaField)
        (CY IY : Finset (Fin ((14 - 9) + 1)))
        (_ : IsChildBoard S.O₂.mate 0 LY CY IY), TerminalConcl b20Mate (14 - 9) 3 2 LY := by
  obtain ⟨S, -⟩ := b20_setting
  exact ⟨S, terminal_of_setting S (by norm_num) (by norm_num) (by rw [b20Mate_span]; norm_num)
    (height_of_hv b20Mate_hv (by rw [b20Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv b20Mate_hv (by rw [b20Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => b20_endSel S hr⟩

theorem b20_hWag :
    ∃ S : Windows.Setting 3 2 (14 - 9) (compProfile b20Mate_comp).schur b20Partner b20Mate,
      ∀ i, i ≤ 2 →
        coeff i (boardW (Prof.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)))
          (Prof.properPaddedInverse (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos))) jtSeries) =
        coeff i (boardW (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) := by
  obtain ⟨S, -⟩ := b20_setting
  exact ⟨S, hWag_of_setting S (by norm_num) (by norm_num) (by rw [b20Mate_span]; norm_num)
    (height_of_hv b20Mate_hv (by rw [b20Mate_span]; norm_num) (by decide +kernel))
    (height_of_hv b20Mate_hv (by rw [b20Mate_span]; norm_num) (by decide +kernel))
    (by unfold Bal below; decide +kernel) fun hr => b20_endSel S hr⟩

end SkewRestorationClock.Strip
