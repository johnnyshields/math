/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsWindow.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsFromSource
import SkewRestorationClock.Cell.MateHeads
import SkewRestorationClock.Cell.CompUnitCellRead

/-!
# The initial head of a cell is the initial head of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`): "Write `A_σ, T_σ` for the initial and terminal proper head projections of the mate.
They agree with the corresponding proper heads of `K` by the two windows."

`cell_first_head_eq_window`: let `[g, y]`, `y = g + p + w`, be a cell component of a board `L` with
the cut at `w + 1`, and suppose the flags of the positions `0, …, w` of the board are those of
`g, …, g + w` (columns from `1`, rows from `0`; the column `0` of the board is not selected).  Then
the first head of the intrinsic projection of the component at `g` is the head of the projection of
the board at the window `0`.  This is the identification `hA0` of `lem:two-starts` (and its turned
form for the reflected read), obtained from the same first-window flags that produce a `CellRead`
(`cellRead_of_flags`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows Matrix PowerSeries Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {W : LambdaField⟦X⟧}

/-- **The first head of the cell is the head of the board at the window `0`.** -/
theorem cell_first_head_eq_window {g y : Fin (m + 1)} {p w : ℕ}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcut : IsCut L (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I))
    (hs1 : (g : ℕ) + w < m + 1) :
    Cell.blk (w := w) (properP jtSeries L g y) g hs1 =
      Operators.blk (projOp m L jtSeries) 0 0 (w + 1) := by
  have hwp := R.hwp
  have hy := R.hy
  have hgm := y.2
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R.inv; rwa [toep_eq_mulMat_gen] at this
  have hw0 : 0 + (w + 1) ≤ m + 1 := by omega
  have hwg : (g : ℕ) + (w + 1) ≤ m + 1 := by omega
  have hc0 : IsCut L (0 + (w + 1)) := by simpa using hcut
  have hb1 := isPaddedInverse_blk hH hw0 (isCut_zero L) hc0
  have h' : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) (compInv L g y)
      ((C ∩ Icc g y).erase g) ((I ∩ Icc g y).erase y) := by
    rw [← toep_eq_mulMat_gen]; exact R.comp.compInv_isPaddedInverse
  have hb2 := isPaddedInverse_blk h' hwg (compInv_isCut_left L g y) hcA
  have hselC : (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ C) =
      Finset.univ.filter fun j : Fin (w + 1) => winEmb g w hwg j ∈ (C ∩ Icc g y).erase g := by
    refine Finset.filter_congr fun j _ => ?_
    have hj := j.2
    simp only [winEmb, Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq,
      Fin.ext_iff]
    by_cases h0 : (j : ℕ) = 0
    · have : (⟨0 + (j : ℕ), by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [h0])
      rw [this]
      simp only [R.zero_not_col, false_iff]
      intro h
      exact h.1 (by omega)
    · have e1 := hC j (by omega) (by omega)
      rw [mem_posSet_iff (by omega), mem_posSet_iff (by omega)] at e1
      have e2 : (⟨0 + (j : ℕ), by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp)
      rw [e2, e1]
      constructor
      · intro h
        exact ⟨by omega, h, by omega, by omega⟩
      · intro h; exact h.2.1
  have hselI : (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ I) =
      Finset.univ.filter fun j : Fin (w + 1) => winEmb g w hwg j ∈ (I ∩ Icc g y).erase y := by
    refine Finset.filter_congr fun j _ => ?_
    have hj := j.2
    simp only [winEmb, Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq,
      Fin.ext_iff]
    have e1 := hI j (by omega)
    rw [mem_posSet_iff (by omega), mem_posSet_iff (by omega)] at e1
    have e2 : (⟨0 + (j : ℕ), by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp)
    rw [e2, e1]
    constructor
    · intro h
      exact ⟨by omega, h, by omega, by omega⟩
    · intro h; exact h.2.1
  have hb2' : IsPaddedInverse (mulMat w (jtSeries : LambdaField⟦X⟧))
      (Operators.blk (compInv L g y) g g (w + 1))
      (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ C)
      (Finset.univ.filter fun j : Fin (w + 1) => winEmb 0 w hw0 j ∈ I) := by
    rw [hselC, hselI]; exact hb2
  have hbl : Operators.blk L 0 0 (w + 1) = Operators.blk (compInv L g y) g g (w + 1) :=
    hb1.unique hb2'
  obtain ⟨C', I', hKb, h0', hl'⟩ := compBlock_padded R.comp (S := p + w) R.hy
  have hcK : IsCut (Operators.blk (compInv L g y) g g (p + w + 1)) (0 + (w + 1)) := by
    simpa using isCut_block (S := p + w) hcA
  have e := blk_compInv_sub (L := L) (g := g) (y := y) (S := p + w) (a := 0) (w := w) (by omega)
  simp only [Nat.add_zero] at e
  rw [blk_properP_first R hcA hs1]
  unfold headA
  symm
  refine initial_head_eq_of_window L (Operators.blk (compInv L g y) g g (p + w + 1)) (by omega)
    (by omega) (by rw [← e]; exact hbl) hc0 hcK ?_ ?_ ?_
  · intro n hn
    rw [← uSer_eq_unitU]
    exact uSer_eq_unitU_block R n hn
  · rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 R.zero_not_col)]; exact one_ne_zero
  · rw [constantCoeff_unitU _ _ (hKb.row_eq_zero 0 h0')]; exact one_ne_zero

end SkewRestorationClock.Cell
