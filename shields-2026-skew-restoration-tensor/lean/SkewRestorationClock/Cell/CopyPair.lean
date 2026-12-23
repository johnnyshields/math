/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyPair.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyBlocks

/-!
# `eq:cell-blocks` for the two reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:cell-blocks`).

The cell `[g, y]` of the read `L` is the cell `[rev y, rev g]` of the turned read `antiT L`
(`CellRead.turn`).  The two applications of `first_head_block` and `last_head_block` give
`CellBlocksEq` (`cell_blocks_pair`): `B_a^σ = A_σ + e r_σ`, `B_{a+1}^σ = T_σ + b_σ ρ`,
`r_σ = ℓ + G b_{-σ}`, with `ℓ(j) = [z^{p+w-j}] W / χ`, `b_σ = d_σ / χ` and `χ = (L g y)⁻¹` common
to both reads.  The end heads `A_σ, T_σ` of `E` enter as the first and last head blocks of the
intrinsic proper projection of the cell with the gauges of the read (`hA`, `hT`: the proper heads of
the mate agree with those of the cell by the two windows).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K}
  {C I : Finset (Fin n)} {g y : Fin n} {p w : ℕ} {W : K⟦X⟧}

/-- The turned read of a cell is a cell. -/
theorem CellRead.turn (R : CellRead H L C I g y p w W) :
    CellRead H (antiT L) (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding)
      y.rev g.rev p w W where
  inv := by
    have := R.inv.antiT
    rwa [antiT_toep] at this
  zero_not_col := by
    intro hm
    obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
    apply R.last_not_row
    have : a = Fin.rev 0 := by rw [← hav]; simp [Fin.revPerm]
    rwa [this] at ha
  last_not_row := by
    intro hm
    obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
    apply R.zero_not_col
    have : a = 0 := by
      have := congrArg Fin.rev hav
      simpa [Fin.revPerm] using this
    rwa [this] at ha
  H0 := R.H0
  comp := compData_rev R.comp
  hy := by
    have := R.hy
    have := y.2
    simp only [Fin.val_rev]
    omega
  hwp := R.hwp
  fw := R.fw'
  fw' := by
    intro k hk1 hkp
    simpa [antiT_antiT, Fin.rev_rev] using R.fw k hk1 hkp
  hW := by
    intro k hk
    rw [R.hW k hk, antiT_antiT]
    congr 1
    ring

theorem lVec_turn (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) (W : K⟦X⟧) (p w : ℕ) :
    lVec (antiT L) y.rev g.rev W p w = lVec L g y W p w := by
  funext j
  simp [lVec, antiT_apply]

theorem bVec_turn (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) (p w : ℕ) :
    bVec H (antiT (antiT L)) g.rev.rev y.rev.rev p w = bVec H L g y p w := by
  simp [antiT_antiT]

/-- **`eq:cell-blocks`.**  For a cell `[g, y]` of the read `L` and its reflection in the turned
read, the principal head blocks of the two projections at the first and last head of the cell are
`B_a^σ = A_σ + e r_σ` and `B_{a+1}^σ = T_σ + b_σ ρ` with `r_σ = ℓ + G b_{-σ}`. -/
theorem cell_blocks_pair (R : CellRead H L C I g y p w W) (E : EndHeads K w W)
    (hs1 : (g : ℕ) + w < n) (hs2 : (g : ℕ) + p + w < n)
    (hs1' : (y.rev : ℕ) + w < n) (hs2' : (y.rev : ℕ) + p + w < n)
    (hA : E.A 1 = blk (properP H L g y) g hs1)
    (hT : E.T 1 = blk (properP H L g y) (g + p) hs2)
    (hA' : E.A (-1) = blk (properP H (antiT L) y.rev g.rev) y.rev hs1')
    (hT' : E.T (-1) = blk (properP H (antiT L) y.rev g.rev) (y.rev + p) hs2') :
    ∃ Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K,
      CellBlocksEq E Ba Ba1 (lVec L g y W p w)
          (fun σ => if σ = 1 then bVec H L g y p w else bVec H (antiT L) y.rev g.rev p w) ∧
        Ba 1 = blk (bigP H L) g hs1 ∧ Ba (-1) = blk (bigP H (antiT L)) y.rev hs1' ∧
        Ba1 1 = blk (bigP H L) (g + p) hs2 ∧ Ba1 (-1) = blk (bigP H (antiT L)) (y.rev + p) hs2' := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨fun σ => if σ = 1 then blk (bigP H L) g hs1 else blk (bigP H (antiT L)) y.rev hs1',
    fun σ => if σ = 1 then blk (bigP H L) (g + p) hs2
      else blk (bigP H (antiT L)) (y.rev + p) hs2', ?_, by simp, by simp [hne], by simp,
    by simp [hne]⟩
  intro σ
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [if_true]
      rw [R.first_head_block hs1, hA]
      simp [readRow, rowOf, hne]
    · simp only [if_true]
      rw [R.last_head_block hs2, hT]
  · refine ⟨?_, ?_⟩
    · simp only [hne, if_false]
      rw [R.turn.first_head_block hs1', hA', lVec_turn, bVec_turn]
      simp [readRow, rowOf]
    · simp only [hne, if_false]
      rw [R.turn.last_head_block hs2', hT']

end SkewRestorationClock.Cell
