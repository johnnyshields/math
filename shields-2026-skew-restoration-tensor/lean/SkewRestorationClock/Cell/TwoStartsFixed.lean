/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsFixed.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsChi
import SkewRestorationClock.Cell.CellFive

/-!
# The cap blocks, `ρ` and the Gram matrix of a cell are fixed by the variation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`): "The cuts after `w` and before `p` in the cell make the cap blocks and `ρ`
rational in the letters through `h_w`, which the derivative fixes since `w < p`."

For a cell read `R` of the component `[g, y]` of a board `L` (`y = g + p + w`, `w < p`) with the
cuts of the proper inverse of the component at `g + w + 1` and `g + p`:

* `blk_properP_first`, `blk_properP_last`: the blocks of the intrinsic projection `properP` of the
  component at `g` and `g + p` are the heads `headA`, `headT` of its proper board
  (`blk (compInv L g y) g g (S + 1)`, `S = p + w`);
* `lowFree_heads_board`: the heads, `ρ` and the Gram matrix of any board of span `p + w` with the
  cuts at `w + 1` and `p` lie in `lowFree p (p + w)`;
* `fixed_cell_data`: the blocks of `properP` at `g`, `g + p`, the coefficients of `ρ` and the Gram
  matrix of the series `W` of the board are fixed by every derivation killing `lowFree p (p + w)`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Words Matrix
  PowerSeries Finset

section Board

/-- **The heads, `ρ` and the Gram matrix of a board with the cuts at `w + 1` and `p` are rational in
the letters below `p`** (the board form of `lowFree_heads`): they are free of every letter `h_S`,
`S ≥ p`, so they lie in `lowFree p m'` for every `m'`. -/
theorem lowFree_heads_board {m p w : ℕ} (m' : ℕ) (hm : m = p + w) (hp : 1 ≤ p) (hw : w < p)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (c1 : IsCut L (w + 1)) (c2 : IsCut L p) :
    (∀ i j, headA m w L jtSeries i j ∈ lowFree p m') ∧
      (∀ i j, headT m w p L jtSeries i j ∈ lowFree p m') ∧
      (∀ j, rhoRow w (boardW m L jtSeries) j ∈ lowFree p m') ∧
      (∀ i j, gram w (boardW m L jtSeries) i j ∈ lowFree p m') := by
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hlast
  have c1' : IsCut (antiT L) (w + 1) :=
    Ribbon.isCut_antiT_of L (by omega) (by rw [show m + 1 - (w + 1) = p by omega]; exact c2)
  have hU : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (unitU m L jtSeries) := fun S hS =>
    lowCoeffs_unitU_win (by omega) (by omega) hL c1
  have hU' : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (unitU m (antiT L) jtSeries) := fun S hS =>
    lowCoeffs_unitU_win (by omega) (by omega) hL' c1'
  have hU0 : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
  have hW : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (boardW m L jtSeries) := fun S hS => by
    unfold boardW wOf
    exact LowCoeffs.mul (lowCoeffs_jt (by omega)) (LowCoeffs.mul (hU S hS) (hU' S hS))
  refine ⟨fun i j S hS _ => ?_, fun i j S hS _ => ?_, fun j S hS _ => ?_, fun i j S hS _ => ?_⟩
  · exact head_block_letterFree (by omega) hL (by omega) (isCut_zero L) (by simpa using c1)
      (hU S hS) hU0 i j
  · exact head_block_letterFree (by omega) hL (by omega) c2
      (by rw [show p + (w + 1) = m + 1 by omega]; exact isCut_last L) (hU S hS) hU0 i j
  · exact hW S hS _ (by omega)
  · simp only [Operators.gram, Matrix.of_apply]
    split_ifs
    · exact hW S hS _ (by omega)
    · exact LetterFree.zero

end Board

section Component

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

/-- **The proper board of a component is a padded inverse without the column `0` and the last
row.** -/
theorem compBlock_padded (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    {S : ℕ} (hy : (y : ℕ) = g + S) :
    ∃ C' I' : Finset (Fin (S + 1)),
      IsPaddedInverse (mulMat S (jtSeries : LambdaField⟦X⟧))
        (Operators.blk (compInv L g y) g g (S + 1)) C' I' ∧ (0 : Fin (S + 1)) ∉ C' ∧
        Fin.last S ∉ I' := by
  have h' : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact hcomp.compInv_isPaddedInverse
  have hw : (g : ℕ) + (S + 1) ≤ m + 1 := by have := y.2; omega
  refine ⟨_, _, isPaddedInverse_blk h' hw (compInv_isCut_left L g y)
    (by have := compInv_isCut_right L g y; rwa [show (g : ℕ) + (S + 1) = (y : ℕ) + 1 by omega]),
    ?_, ?_⟩
  · intro hmem
    simp [winEmb, Finset.mem_erase] at hmem
  · intro hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, winEmb, Finset.mem_erase] at hmem
    exact hmem.1 (Fin.ext (by simp; omega))

/-- A cut of the proper inverse of a component gives the cut of its proper board. -/
theorem isCut_block {S a : ℕ} (h : IsCut (compInv L g y) (g + a)) :
    IsCut (Operators.blk (compInv L g y) g g (S + 1)) a := by
  intro k l hk hl
  unfold Operators.ext
  split_ifs with hkl
  · simp only [Operators.blk, Matrix.of_apply]
    have := h (g + k) (g + l) (by omega) (by omega)
    exact this
  · rfl

/-- The window `[a, a + w]` of the proper board is the window `[g + a, g + a + w]` of the proper
inverse. -/
theorem blk_compInv_sub {S a w : ℕ} (ha : a + (w + 1) ≤ S + 1) :
    Operators.blk (compInv L g y) (g + a) (g + a) (w + 1) =
      Operators.blk (Operators.blk (compInv L g y) g g (S + 1)) a a (w + 1) := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [Operators.blk, Matrix.of_apply, Operators.ext]
  rw [dif_pos (by omega : a + (i : ℕ) < S + 1 ∧ a + (j : ℕ) < S + 1)]
  rw [show g + a + (i : ℕ) = g + (a + (i : ℕ)) by omega,
    show g + a + (j : ℕ) = g + (a + (j : ℕ)) by omega]

/-- The gauge of the board agrees with the unit of the proper board of the component through
degree `w < p`. -/
theorem uSer_eq_unitU_block {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W) :
    ∀ k, k ≤ w → coeff k (uSer jtSeries L) =
      coeff k (unitU (p + w) (Operators.blk (compInv L g y) g g (p + w + 1)) jtSeries) :=
  fun k hk => by
  rw [← compU_eq_unitU_block R.comp R.hy k (by omega),
    compU_eq_uSer_low R k (by have := R.hwp; omega)]

/-- **The first head of the intrinsic projection of a component is the initial head of its proper
board**, with the cut of the proper inverse after the head. -/
theorem blk_properP_first {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hs1 : (g : ℕ) + w < m + 1) :
    Cell.blk (w := w) (properP jtSeries L g y) g hs1 =
      headA (p + w) w (Operators.blk (compInv L g y) g g (p + w + 1)) jtSeries := by
  have hy := R.hy
  have hgm := y.2
  have hwp := R.hwp
  have hw : (g : ℕ) + (w + 1) ≤ m + 1 := by omega
  have cA := isCut_block (S := p + w) hcA
  rw [cellBlk_eq_blk_gen, properP_eq_projOpOf,
    blk_projOpOf_local (compInv L g y) jtSeries (uSer jtSeries L) hw (compInv_isCut_left L g y)
      hcA _ (uSer_eq_unitU_block R) (by rw [R.U1]; exact one_ne_zero)]
  unfold headA projOp
  rw [blk_projOpOf _ _ _ (by omega) (isCut_zero _) (by simpa using cA)]
  have e := blk_compInv_sub (L := L) (g := g) (y := y) (S := p + w) (a := 0) (w := w) (by omega)
  simp only [Nat.add_zero] at e
  unfold projOpOf
  rw [e]

/-- **The block of the intrinsic projection of a component at `g + p` is the terminal head of its
proper board**, with the cut of the proper inverse before the head. -/
theorem blk_properP_last {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcT : IsCut (compInv L g y) (g + p)) (hs2 : (g : ℕ) + p + w < m + 1) :
    Cell.blk (w := w) (properP jtSeries L g y) (g + p) hs2 =
      headT (p + w) w p (Operators.blk (compInv L g y) g g (p + w + 1)) jtSeries := by
  have hy := R.hy
  have hgm := y.2
  have hwp := R.hwp
  have hw : (g : ℕ) + p + (w + 1) ≤ m + 1 := by omega
  have cT := isCut_block (S := p + w) hcT
  rw [cellBlk_eq_blk_gen, properP_eq_projOpOf,
    blk_projOpOf_local (compInv L g y) jtSeries (uSer jtSeries L) hw hcT
      (by
        have := compInv_isCut_right L g y
        rwa [show (g : ℕ) + p + (w + 1) = (y : ℕ) + 1 by omega])
      _ (uSer_eq_unitU_block R) (by rw [R.U1]; exact one_ne_zero)]
  unfold headT projOp
  rw [blk_projOpOf _ _ _ (by omega) cT
    (by rw [show p + (w + 1) = (p + w) + 1 by omega]; exact isCut_last _)]
  have e := blk_compInv_sub (L := L) (g := g) (y := y) (S := p + w) (a := p) (w := w) (by omega)
  unfold projOpOf
  rw [e]

/-- **The cap blocks, `ρ` and the Gram matrix of a cell read are fixed by a derivation killing the
low field.**  The cuts of the proper inverse of the component at `g + w + 1` and `g + p` (the
cuts of the cell `K` after `w` and before `p`) give: the blocks of `properP` at `g` and `g + p`,
the coefficients of `ρ` and the Gram matrix of the series `W` of the board are rational in the
letters through `h_w`, hence fixed. -/
theorem fixed_cell_data {W : LambdaField⟦X⟧} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcT : IsCut (compInv L g y) (g + p))
    (hs1 : (g : ℕ) + w < m + 1) (hs2 : (g : ℕ) + p + w < m + 1)
    (m' : ℕ) (D : DerOn LambdaField) (hD : ∀ x ∈ lowFree p m', D x = 0) :
    FixedM D (Cell.blk (w := w) (properP jtSeries L g y) g hs1) ∧
      FixedM D (Cell.blk (w := w) (properP jtSeries L g y) (g + p) hs2) ∧
      FixedV D (rhoRow w W) ∧ FixedM D (gram w W) := by
  have hwp := R.hwp
  obtain ⟨C', I', hLb, h0', hl'⟩ := compBlock_padded R.comp (S := p + w) R.hy
  obtain ⟨h1, h2, h3, h4⟩ := lowFree_heads_board m' rfl (by omega) hwp hLb h0' hl'
    (isCut_block (S := p + w) hcA) (isCut_block (S := p + w) hcT)
  refine ⟨fun i j => ?_, fun i j => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [blk_properP_first R hcA hs1]; exact hD _ (h1 i j)
  · rw [blk_properP_last R hcT hs2]; exact hD _ (h2 i j)
  · rw [← rhoBlock_eq R]; exact hD _ (h3 j)
  · rw [← gramBlock_eq R]; exact hD _ (h4 i j)

end Component

end SkewRestorationClock.Cell
