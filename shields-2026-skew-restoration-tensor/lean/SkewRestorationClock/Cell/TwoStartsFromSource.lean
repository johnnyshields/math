/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsFromSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsEdge
import SkewRestorationClock.Cell.TwoStartsHoppSrc
import SkewRestorationClock.Cell.TwoStartsSrcPos
import SkewRestorationClock.Cell.TwoStartsLow
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# `lem:two-starts` from the source: the cuts and the fixed rows are derived

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`).  The proof uses on the mate "only the cuts before `J_1` and after
`J_2`", and on the source "the positive rows at start and end are initial by `lem:strip` and the
neutral inclusion"; the projected expression is then "constant along the variation".

Setting: a mate board `L` (a padded inverse of the Toeplitz square without the column `0` and the
last row) whose plain read has a cell component `[p, 2 p + w]` and whose turned read has a cell
component starting at `p` (`R₁`, `R₂`: both first heads start cells), and a source board `LF` of the
same square with the same terminal value.

* The four cuts of the source needed by the edge sum, at `p` and at `2 p + w + 1` in both reads, are
  the cut transfer from the mate, whose cuts there are those outside the two components
  (`Ribbon.isCut_transfer`, `isCut_of_compData`); they are not hypotheses.
* The rows `i ≥ 1` of the source heads at the windows `p` and `2 p` equal those at the window `0`
  (the conclusion of `lem:strip`, `Strip.source_rows_initial`), and the source board has the cuts at
  `w + 1` in both reads (the end cuts of the source).  Then the head at the window `0` is rational
  in the letters below `p` (`lowFree_headA_board`), so it is fixed by the variation, and the first
  rows of the source heads at `p` and `2 p` do not enter (`inKe_dv_edV_sum_of_rows`).

`startVariation_of_cells_source` produces a `StartVariation` for every driver of the low field in
the kernel of `ρ`, and `lem_two_starts_of_cells_source` the conclusion `π Δ_+|_{R_0} = 0`.
Remaining inputs, none a cut or a fixedness of the source: the identifications of the end heads `E`
with the heads of the cell and of the mate at the window `0` (`lem:windows`), the two cells having
the same selections (`lem:windows`), the cuts of the cell after `w` and before `p`, and the source
rows at the windows `p` and `2 p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Words Matrix
  PowerSeries Finset

/-- **The initial head of a board with the cut at `w + 1` is rational in the letters below `p`.**
(The head at the window `0` of the proper board of a source or a mate of any span.) -/
theorem lowFree_headA_board {m p w : ℕ} (m' : ℕ) (hwp : w < p) (hwm : w ≤ m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (c1 : IsCut L (w + 1)) :
    ∀ i j, headA m w L jtSeries i j ∈ lowFree p m' := by
  have hU : ∀ S : ℕ+, p ≤ (S : ℕ) → LowCoeffs S w (unitU m L jtSeries) := fun S hS =>
    lowCoeffs_unitU_win (by omega) hwm hL c1
  have hU0 : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
  intro i j S hS _
  exact head_block_letterFree (by omega) hL (by omega) (isCut_zero L) (by simpa using c1)
    (hU S hS) hU0 i j

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g₁ y₁ g₂ y₂ : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}

/-- **The coefficients of `ρ` of a cell read are rational in the letters below `p`**, from the
cuts of the cell after `w` and before `p`. -/
theorem lowFree_rho_cell {g y : Fin (m + 1)}
    (R : CellRead (jtSeries : LambdaField⟦X⟧) L C I g y p w W)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcT : IsCut (compInv L g y) (g + p))
    (m' : ℕ) : ∀ j, rhoRow w W j ∈ lowFree p m' := by
  have hwp := R.hwp
  obtain ⟨C', I', hLb, h0', hl'⟩ := compBlock_padded R.comp (S := p + w) R.hy
  obtain ⟨-, -, h3, -⟩ := lowFree_heads_board m' rfl (by omega) hwp hLb h0' hl'
    (isCut_block (S := p + w) hcA) (isCut_block (S := p + w) hcT)
  intro j
  rw [← rhoBlock_eq R]
  exact h3 j

/-- **`StartVariation` of `lem:two-starts` with the source cuts and the source's fixed rows
derived.**  See the module docstring.  `hA0`, `hA0'`: the end heads `A_σ` are the heads of the mate
board at the window `0` (`lem:windows`).  `hrowsP`, `hrows2P`: the rows `i ≥ 1` of the source head
at the windows `p` and `2 p` are those at the window `0`, plain and turned. -/
theorem startVariation_of_cells_source
    (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (R₂ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₂ y₂ p w W)
    (E : EndHeads LambdaField w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP jtSeries L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP jtSeries L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hCY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₂ y₂).erase y₂)
    (hCYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase y₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase y₂.rev)
    (hIYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase g₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase g₂.rev)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p)
    (hcA₁ : IsCut (compInv L g₁ y₁) (g₁ + (w + 1))) (hcT₁ : IsCut (compInv L g₁ y₁) (g₁ + p))
    (hcA₂ : IsCut (compInv (antiT L) y₂.rev g₂.rev) (y₂.rev + (w + 1)))
    (hcT₂ : IsCut (compInv (antiT L) y₂.rev g₂.rev) (y₂.rev + p))
    (hA0 : E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
    (hA0' : E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hcw : IsCut LF (w + 1)) (hcw' : IsCut (antiT LF) (w + 1))
    (hrowsP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) p p (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hrowsP' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j)
    (hrows2P : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) (p + p) (p + p) (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hrows2P' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) (p + p) (p + p) (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j)
    {u : Fin (w + 1) → LambdaField} (hLow : LowVec (lowFree p m) u)
    (hu : rhoRow w W ⬝ᵥ u = 0) :
    Nonempty (StartVariation E u) := by
  have hwp := R₁.hwp
  have hp1 : 1 ≤ p := by omega
  have hy1 := R₁.hy
  have hy2 := R₂.turn.hy
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R₁.inv; rwa [toep_eq_mulMat_gen] at this
  have hlastH : Fin.last m ∉ I := by simpa using R₁.last_not_row
  obtain ⟨k1, k2⟩ := isCut_of_compData R₁.comp
  obtain ⟨k3, k4⟩ := isCut_of_compData R₂.turn.comp
  have e1 : (g₁ : ℕ) = p := hg
  have e2 : (y₁ : ℕ) + 1 = p + p + (w + 1) := by omega
  have e3 : (y₂.rev : ℕ) = p := hg'
  have e4 : (g₂.rev : ℕ) + 1 = p + p + (w + 1) := by omega
  -- the cuts of the source at `p` and at `2 p + w + 1`, in both reads, by cut transfer
  obtain ⟨cpF, cpG⟩ := Ribbon.isCut_transfer hH hF R₁.zero_not_col h0F hlastH hlastF hχ.symm
    (d := p) (by rw [← e1]; exact k1) (by rw [← e3]; exact k3)
  obtain ⟨ceF, ceG⟩ := Ribbon.isCut_transfer hH hF R₁.zero_not_col h0F hlastH hlastF hχ.symm
    (d := p + p + (w + 1)) (by rw [← e2]; exact k2) (by rw [← e4]; exact k4)
  have cF : EdgeCutSet3 LF w p p := ⟨cpF, cpF, ceF⟩
  have cG : EdgeCutSet3 (antiT LF) w p p := ⟨cpG, cpG, ceG⟩
  have hFix : ∀ D : DerOn LambdaField, (∀ x ∈ lowFree p m, D x = 0) →
      FixedM D (Operators.blk (projOp m LF jtSeries) 0 0 (w + 1)) ∧
        FixedM D (Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) := by
    intro D hD
    obtain ⟨hF', h0F', -⟩ := Ribbon.board_antiT hF h0F hlastF
    have hwm : w ≤ m := by have := y₁.2; omega
    exact ⟨fun i j => hD _ (lowFree_headA_board m hwp hwm hF h0F hcw i j),
      fun i j => hD _ (lowFree_headA_board m hwp hwm hF' h0F' hcw' i j)⟩
  have k1' : IsCut L p := by rw [← e1]; exact k1
  have k3' : IsCut (antiT L) p := by rw [← e3]; exact k3
  refine startVariation_of_cells R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hCY hIY hCYt hIYt hg hg'
    k1' k3' hcA₁ hcT₁ hcA₂ hcT₂ hLow hu ?_
    (fun x => edV (Operators.blk (projOp m LF jtSeries) (p + p) (p + p) (w + 1))
        (Operators.blk (projOp m LF jtSeries) p p (w + 1))
        (Operators.blk (projOp m LF jtSeries) p p (w + 1)) u x +
      edV (Operators.blk (projOp m (antiT LF) jtSeries) (p + p) (p + p) (w + 1))
        (Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1))
        (Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1)) u x)
    (fun x => ?_) ?_
  · exact hopp_of_source_rows R₁ E hs2 hs2' (a := p + p) (by omega) (by omega) hA0 hA0' hF h0F
      hlastF hχ hrows2P hrows2P'
  · exact hcommon_of_source R₁ R₂ hs1 hs2 hs1' hs2' hg hg' hF h0F hlastF hχ cF cG hp1 u x
  · intro D hD x hx
    exact inKe_dv_edV_sum_of_rows (hFix D hD).1 (hFix D hD).2 hrowsP hrowsP' hrows2P hrows2P'
      (fun i => hD _ (hLow i)) hx

/-- **`lem:two-starts` from the source.**  If both first heads start cells (`R₁` in the plain read,
`R₂` in the turned read), `π Δ_+|_{R_0} = 0` for the end heads `E` of the cell, with the source
inputs of `startVariation_of_cells_source`: the source cuts are derived from the cuts of the mate,
and the source's first rows are not required to be fixed.  The variations over the low field are
those of `startVariation_of_cells_source`, assembled by `lem_two_starts_low`. -/
theorem lem_two_starts_of_cells_source
    (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (R₂ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₂ y₂ p w W)
    (E : EndHeads LambdaField w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP jtSeries L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP jtSeries L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hCY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₂ y₂).erase y₂)
    (hCYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase y₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase y₂.rev)
    (hIYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase g₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase g₂.rev)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p)
    (hcA₁ : IsCut (compInv L g₁ y₁) (g₁ + (w + 1))) (hcT₁ : IsCut (compInv L g₁ y₁) (g₁ + p))
    (hcA₂ : IsCut (compInv (antiT L) y₂.rev g₂.rev) (y₂.rev + (w + 1)))
    (hcT₂ : IsCut (compInv (antiT L) y₂.rev g₂.rev) (y₂.rev + p))
    (hA0 : E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
    (hA0' : E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hcw : IsCut LF (w + 1)) (hcw' : IsCut (antiT LF) (w + 1))
    (hrowsP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) p p (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hrowsP' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) p p (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j)
    (hrows2P : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) (p + p) (p + p) (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hrows2P' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) (p + p) (p + p) (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  have hW : constantCoeff W ≠ 0 := by
    have h0 := R₁.hW 0 (by omega)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      R₁.U1, R₁.U1', constantCoeff_jtSeries] at h0
    rw [h0]; simp
  refine lem_two_starts_low (lowFree p m) hW (lowFree_rho_cell R₁ hcA₁ hcT₁ m) E
    fun u hLow hu => ?_
  exact startVariation_of_cells_source R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hCY hIY hCYt hIYt
    hg hg' hcA₁ hcT₁ hcA₂ hcT₂ hA0 hA0' hF h0F hlastF hχ hcw hcw' hrowsP hrowsP' hrows2P hrows2P'
    hLow hu

end SkewRestorationClock.Cell
