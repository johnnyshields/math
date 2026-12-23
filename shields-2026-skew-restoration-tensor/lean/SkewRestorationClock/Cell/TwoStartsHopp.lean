/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsHopp.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.TwoStartsGen
import SkewRestorationClock.Cell.TwoStartsCompCut
import SkewRestorationClock.Operators.EnterHyps

/-!
# `hopp` of `lem:two-starts` from the source cuts and inclusions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`, `lem:enter`).

`hopp_of_enter`: the opposite nonfirst differences of the two reads of the mate at the last head of
the cell, `(P_+(a) - A_+) + (P_-(a) - A_-)`, vanish off the first row, where `a = g₁ + p = y₂.rev + p`
is the window of the last head and `A_σ` the initial block.  The inputs are those of `enter_hopp`:
the cuts of the source at the windows `a`, `a + w + 1`, `w + 1` in both reads, the cuts of the mate at
`w + 1`, the same terminal value of source and mate, and the inclusions of the source head at `a` in
its initial head (`lem:include`, the neutral inclusion).  No cut of the mate inside the cell is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon Matrix PowerSeries Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g₁ y₁ y₂ : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}

/-- **`hopp` from the source cuts and inclusions.** -/
theorem hopp_of_enter (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (E : EndHeads LambdaField w W) {a : ℕ}
    (hs2 : (g₁ : ℕ) + p + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (ha : (g₁ : ℕ) + p = a) (ha' : (y₂.rev : ℕ) + p = a)
    (hA0 : E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
    (hA0' : E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hwa : a + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF a) (cF2 : IsCut LF (a + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) a) (cG2 : IsCut (antiT LF) (a + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH0 : IsCut L (w + 1)) (cK0 : IsCut (antiT L) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb a w hwa j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb a w hwa j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb a w hwa j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb a w hwa j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding)) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) (g₁ + p) hs2 - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) (y₂.rev + p) hs2' - E.A (-1)) i j = 0 := by
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R₁.inv; rwa [toep_eq_mulMat_gen] at this
  obtain ⟨-, -, h3⟩ := enter_hopp hF hH h0F R₁.zero_not_col hlastF
    (by simpa using R₁.last_not_row) hχ hwa cF1 cF2 cF0 cG1 cG2 cG0 cH0 cK0 hIp hCp hIm hCm
  intro i hi j
  have := h3 i hi j
  simp only [cellBlk_eq_blk_gen, bigP_eq_projOp, ha, ha', hA0, hA0']
  exact this

end SkewRestorationClock.Cell
