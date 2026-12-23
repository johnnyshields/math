/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompUnitBlocks.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Cell.SourceCompositeCell
import SkewRestorationClock.Cell.FreeFirstAssembly
import SkewRestorationClock.Cell.SourceCell

/-!
# `eq:cell-blocks` from the cell board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:cell-blocks`): "They agree with the corresponding proper heads of `K` by the
two windows."

For a read `R : CellRead jtSeries L C I g y p w W` of the cell `[g, y]` and the board `LY` of the
cell (the block of the proper cell inverse, `hLY`) with the cuts at `w + 1` and `p`:

* `blk_properP_initial`, `blk_properP_terminal`: the head blocks of the proper projection of the
  cell in the gauge of the board at `g` and at `g + p` are the initial and terminal blocks of the
  projection of `LY`;
* `endHeads_turn_heads`: for end heads `E` with `E.A 1`, `E.T 1` the initial and terminal blocks of
  `LY`, `E.A (-1)`, `E.T (-1)` are those of the turned board `antiT LY`;
* `cellBlocksEq_of_board`: the four identifications of `cell_blocks_pair` follow, so `CellBlocksEq`
  holds with no identification as an input.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Strip Matrix PowerSeries Finset

/-- **The cut of a cell board is the cut of the cell inverse.** -/
theorem compInv_cut_of_isCut {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {g y : Fin (m + 1)} {s d : ℕ} (hy : (y : ℕ) = g + s) {LY : Matrix (Fin (s + 1)) (Fin (s + 1))
      LambdaField}
    (hLY : ∀ x z : Fin (s + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) (hd : IsCut LY d) :
    ∀ x z : Fin (m + 1), (x : ℕ) < g + d → g + d ≤ (z : ℕ) → compInv L g y x z = 0 := by
  intro x z hx hz
  have hyn := y.2
  by_cases hxg : (x : ℕ) < g
  · exact compInv_apply_of_not_mem_left (by
      simp only [Finset.mem_Icc, Fin.le_def, not_and, not_le]; intro h; omega) z
  by_cases hzy : (y : ℕ) < z
  · exact compInv_apply_of_not_mem_right (by
      simp only [Finset.mem_Icc, Fin.le_def, not_and, not_le]; intro h; omega) x
  have h1 := hd (x - g) (z - g) (by omega) (by omega)
  have hxs : (x : ℕ) - g < s + 1 := by omega
  have hzs : (z : ℕ) - g < s + 1 := by omega
  unfold Operators.ext at h1
  rw [dif_pos ⟨hxs, hzs⟩, hLY] at h1
  convert h1 using 2 <;> exact Fin.ext (by simp only; omega)

/-- **The initial block of the proper projection at the start of the cell is the initial block of
the projection of the cell board.** -/
theorem blk_properP_initial {m : ℕ} [NeZero (m + 1)]
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}
    (R : CellRead jtSeries L C I g y p w W)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs : (g : ℕ) + w < m + 1) {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩) :
    blk (properP jtSeries L g y) (g : ℕ) hs =
      Operators.blk (projOp (p + w) LY jtSeries) 0 0 (w + 1) :=
  (R.initial_block_eq_of_cut hcut hs).trans
    (pCell_initial_block_eq_projOp_block R.comp R.hy hLY hs (by omega))

/-- **The terminal block of the proper projection at `g + p` is the terminal block of the projection
of the cell board.** -/
theorem blk_properP_terminal {m : ℕ} [NeZero (m + 1)]
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}
    (R : CellRead jtSeries L C I g y p w W)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs : (g : ℕ) + p + w < m + 1) {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩) :
    blk (properP jtSeries L g y) ((g : ℕ) + p) hs =
      Operators.blk (projOp (p + w) LY jtSeries) p p (w + 1) :=
  (R.terminal_block_eq_of_cut hcut hs).trans (pCell_block_eq_projOp_block R.comp R.hy hLY hs)

/-- **The end heads of the turned read are the heads of the turned cell board.** -/
theorem endHeads_turn_heads {s p w : ℕ} (hs : p + w = s) {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField w W) (hW0 : constantCoeff W ≠ 0)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hl : Fin.last s ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (hgram : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (hEA : E.A 1 = Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
    (hET : E.T 1 = Operators.blk (projOp s LY jtSeries) p p (w + 1)) :
    E.A (-1) = Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1) ∧
      E.T (-1) = Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1) := by
  have hG := isUnit_det_gram (w := w) hW0
  have hsym := gram_symm (w := w) (K := LambdaField) W
  refine ⟨?_, ?_⟩
  · have h1 : E.T 1 = adj (gram w W) (E.A (-1)) := E.turn 1
    have h2 : E.A (-1) = adj (gram w W) (E.T 1) := by
      rw [h1, adj_adj hG hsym]
    have hY' := Windows.isPaddedInverse_antiT (H := jtSeries) hY
    have h0' : (0 : Fin (s + 1)) ∉ IY.map Fin.revPerm.toEmbedding := by
      intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hl hm
    have hl' : Fin.last s ∉ CY.map Fin.revPerm.toEmbedding := by
      intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0 hm
    have c1T : IsCut (antiT LY) (w + 1) := isCut_antiT_of LY (by
      have e : s + 1 - (w + 1) = p := by omega
      rw [e]; exact c2)
    have c2T : IsCut (antiT LY) p := isCut_antiT_of LY (by
      have e : s + 1 - p = w + 1 := by omega
      rw [e]; exact c1)
    have hct := child_turn_head hs hY' h0' hl' c1T c2T
    have hbY : boardW s (antiT LY) jtSeries = boardW s LY jtSeries := by
      unfold boardW wOf; rw [Operators.antiT_antiT]; ring
    rw [Operators.antiT_antiT, hbY, gram_congr hgram] at hct
    rw [h2, hET, hct, adj_adj hG hsym]
  · have h1 := E.turn (-1)
    rw [neg_neg] at h1
    rw [h1, hEA, child_turn_head hs hY h0 hl c1 c2, gram_congr hgram]

/-- **The board of the turned cell.**  The turn of the board of a cell is the board of the
reflected cell in the turned read, and its cut at `p` is the cut of the cell inverse at
`y.rev + p`. -/
theorem turn_board_of_board {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {g y : Fin (m + 1)} {p w : ℕ} (hy : (y : ℕ) = g + (p + w))
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) (c1 : IsCut LY (w + 1)) :
    (∀ x z : Fin (p + w + 1), antiT LY x z =
      compInv (antiT L) y.rev g.rev ⟨y.rev + x, by have := x.2; simp only [Fin.val_rev]; omega⟩
        ⟨y.rev + z, by have := z.2; simp only [Fin.val_rev]; omega⟩) ∧
    ∀ x z : Fin (m + 1), (x : ℕ) < y.rev + p → y.rev + p ≤ (z : ℕ) →
      compInv (antiT L) y.rev g.rev x z = 0 := by
  have hyn := y.2
  have hgn := g.2
  have hLY' : ∀ x z : Fin (p + w + 1), antiT LY x z =
      compInv (antiT L) y.rev g.rev ⟨y.rev + x, by have := x.2; simp only [Fin.val_rev]; omega⟩
        ⟨y.rev + z, by have := z.2; simp only [Fin.val_rev]; omega⟩ := by
    intro x z
    rw [antiT_apply, hLY, compInv_antiT]
    congr 1 <;> exact Fin.ext (by have := x.2; have := z.2; simp only [Fin.val_rev]; omega)
  refine ⟨hLY', compInv_cut_of_isCut (by simp only [Fin.val_rev]; omega) hLY'
    (isCut_antiT_of LY (by
      have e : p + w + 1 - p = w + 1 := by omega
      rw [e]; exact c1))⟩

/-- **`eq:cell-blocks` from the board of the cell.**  `R` is a read of the cell `[g, y]`, `LY` the
board of the cell (the block of the proper cell inverse) with the cuts at `w + 1` and `p`, and `E`
the end heads whose `A_+`, `T_+` are the initial and terminal blocks of the projection of `LY`;
`W` is the series of `R`.  Then `CellBlocksEq` holds for the blocks of the board projections at the
start of the cell in the two reads. -/
theorem cellBlocksEq_of_board {m : ℕ} [NeZero (m + 1)]
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}
    (R : CellRead jtSeries L C I g y p w W) (E : EndHeads LambdaField w W)
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField} {CY IY : Finset (Fin (p + w + 1))}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩)
    (hY : IsPaddedInverse (mulMat (p + w) jtSeries) LY CY IY) (h0 : (0 : Fin (p + w + 1)) ∉ CY)
    (hl : Fin.last (p + w) ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (hgram : ∀ i, i ≤ w → coeff i (boardW (p + w) LY jtSeries) = coeff i W)
    (hEA : E.A 1 = Operators.blk (projOp (p + w) LY jtSeries) 0 0 (w + 1))
    (hET : E.T 1 = Operators.blk (projOp (p + w) LY jtSeries) p p (w + 1))
    (hs1 : (g : ℕ) + w < m + 1) (hs2 : (g : ℕ) + p + w < m + 1)
    (hs1' : (y.rev : ℕ) + w < m + 1) (hs2' : (y.rev : ℕ) + p + w < m + 1) :
    ∃ Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      CellBlocksEq E Ba Ba1 (lVec L g y W p w)
          (fun σ => if σ = 1 then bVec jtSeries L g y p w
            else bVec jtSeries (antiT L) y.rev g.rev p w) ∧
        Ba 1 = blk (bigP jtSeries L) g hs1 ∧ Ba (-1) = blk (bigP jtSeries (antiT L)) y.rev hs1' ∧
        Ba1 1 = blk (bigP jtSeries L) (g + p) hs2 ∧
        Ba1 (-1) = blk (bigP jtSeries (antiT L)) (y.rev + p) hs2' := by
  have hy := R.hy
  have hyn := y.2
  have hgn := g.2
  have hW0 : constantCoeff W ≠ 0 := by
    have := hgram 0 (Nat.zero_le _)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    exact constantCoeff_boardW_ne_zero hY h0 hl
  obtain ⟨hEA', hET'⟩ := endHeads_turn_heads rfl E hW0 hY h0 hl c1 c2 hgram hEA hET
  have hcut := compInv_cut_of_isCut hy hLY c2
  obtain ⟨hLY', hcutT⟩ := turn_board_of_board R.hy hLY c1
  refine cell_blocks_pair R E hs1 hs2 hs1' hs2' ?_ ?_ ?_ ?_
  · rw [hEA, blk_properP_initial R hcut hs1 hLY]
  · rw [hET, blk_properP_terminal R hcut hs2 hLY]
  · rw [hEA', blk_properP_initial R.turn hcutT hs1' hLY']
  · rw [hET', blk_properP_terminal R.turn hcutT hs2' hLY']

/-- **A padded inverse with the selection of the cell is the block of the proper cell inverse.** -/
theorem board_eq_blk_compInv {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
    (h : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {S : ℕ}
    (hS : (y : ℕ) = g + S)
    {K : Matrix (Fin (S + 1)) (Fin (S + 1)) LambdaField} {CY IY : Finset (Fin (S + 1))}
    (hK : IsPaddedInverse (mulMat S jtSeries) K CY IY)
    (hCY : ∀ x : Fin (S + 1), x ∈ CY ↔
      (⟨g + x, by have := y.2; have := x.2; omega⟩ : Fin (m + 1)) ∈ (C ∩ Icc g y).erase g)
    (hIY : ∀ x : Fin (S + 1), x ∈ IY ↔
      (⟨g + x, by have := y.2; have := x.2; omega⟩ : Fin (m + 1)) ∈ (I ∩ Icc g y).erase y) :
    ∀ x z : Fin (S + 1), K x z = compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
      ⟨g + z, by have := y.2; have := z.2; omega⟩ := by
  have hy := y.2
  have hcomp : IsPaddedInverse (mulMat m jtSeries) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact h.compInv_isPaddedInverse
  have hw : (g : ℕ) + (S + 1) ≤ m + 1 := by omega
  have hL₁ := isPaddedInverse_blk hcomp hw (compInv_isCut_left L g y)
    (by have := compInv_isCut_right L g y; rwa [show (g : ℕ) + (S + 1) = (y : ℕ) + 1 by omega])
  have e1 : CY = Finset.univ.filter fun j => winEmb (g : ℕ) S hw j ∈ (C ∩ Icc g y).erase g := by
    ext x; rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, (hCY x).1 h⟩, fun h => (hCY x).2 h.2⟩
  have e2 : IY = Finset.univ.filter fun j => winEmb (g : ℕ) S hw j ∈ (I ∩ Icc g y).erase y := by
    ext x; rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, (hIY x).1 h⟩, fun h => (hIY x).2 h.2⟩
  rw [e1, e2] at hK
  have := hK.unique hL₁
  intro x z
  rw [this]
  simp only [Operators.blk, Matrix.of_apply, Operators.ext]
  rw [dif_pos ⟨by have := x.2; omega, by have := z.2; omega⟩]

end SkewRestorationClock.Cell
