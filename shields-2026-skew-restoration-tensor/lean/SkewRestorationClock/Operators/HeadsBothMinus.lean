/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothMinus.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsBothCorner
import SkewRestorationClock.Operators.ConjWindow

/-!
# `lem:neighbors`, third case, minus reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case, tex lines 423 to 427): "the paired sum supplies the other
reading".

The minus reading of a board is the plain reading of its turn.  `proj_eq_of_corner_minus` applies
`proj_eq_of_corner` to `antiT LF` and `antiT LH` (padded inverses by `board_antiT`, equal terminal
values by `chi_antiT`), exchanging the roles of the two readings in every hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix PowerSeries

theorem cuts4_swap {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {d : ℕ}
    (h : Cuts4 LF LH d) : Cuts4 (antiT LF) (antiT LH) d := by
  obtain ⟨a, b, c, e⟩ := h
  refine ⟨b, ?_, e, ?_⟩
  · rw [antiT_antiT]; exact a
  · rw [antiT_antiT]; exact c

/-- **`lem:neighbors`, third case, minus reading**: the mate's projection blocks of the turned board
at
the windows `a` and `a + s` are equal when the minus head at `s` spans. -/
theorem proj_eq_of_corner_minus {m w a s : ℕ} (hw0 : 0 < w)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : a + s + (w + 1) ≤ m + 1) (hs' : s + (w + 1) ≤ m + 1) (hs1 : 1 ≤ s)
    (c1 : Cuts4 LF LH s) (c2 : Cuts4 LF LH (s + (w + 1))) (c3 : Cuts4 LF LH a)
    (c4 : Cuts4 LF LH (a + s + (w + 1))) (c5 : Cuts4 LF LH (a + (w + 1)))
    (c6 : Cuts4 LF LH (a + s)) (c0 : Cuts4 LF LH (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (zk : blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1) 0 (Fin.last w) = 0)
    (zk' : blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1) 0 (Fin.last w) = 0)
    (zj : blk (projOp m LH jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (projOp m (antiT LH) jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (hcor : blk (antiT LH) s s (w + 1) 0 (Fin.last w) ≠ 0)
    (zs : blk (projOp m LH jtSeries) s s (w + 1) 0 (Fin.last w) = 0)
    (zF : blk (projOp m LF jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (zF' : blk (projOp m (antiT LF) jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (hFeq : blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1))
    (hFeq' : blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    -- inclusions at `s` of the turned mate and of both readings of the source
    (hIH : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CH.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ CH.map Fin.revPerm.toEmbedding)
    (hCH : (Finset.univ.filter fun j => winEmb s w hs' j ∈ IH.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IH.map Fin.revPerm.toEmbedding))
    (hIF : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ IF)
    (hCF : (Finset.univ.filter fun j => winEmb s w hs' j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIF' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCF' : (Finset.univ.filter fun j => winEmb s w hs' j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding)) :
    blk (projOp m (antiT LH) jtSeries) a a (w + 1) =
      blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1) := by
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH2, h0H2, hlH2⟩ := board_antiT hH h0H hlastH
  have hχ2 : coeff m (valueV m (antiT LF) jtSeries) = coeff m (valueV m (antiT LH) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  refine proj_eq_of_corner hw0 hF2 hH2 h0F2 h0H2 hlF2 hlH2 hχ2 hws hs' hs1
    (cuts4_swap c1) (cuts4_swap c2) (cuts4_swap c3) (cuts4_swap c4) (cuts4_swap c5) (cuts4_swap c6)
    (cuts4_swap c0) hvar ?_ ?_ ?_ ?_ hcor ?_ ?_ ?_ ?_ ?_ hIH hCH hIF' hCF' ?_ ?_
  · exact zk'
  · rw [antiT_antiT]; exact zk
  · exact zj'
  · rw [antiT_antiT]; exact zj
  · rw [antiT_antiT]; exact zs
  · exact zF'
  · rw [antiT_antiT]; exact zF
  · exact hFeq'
  · rw [antiT_antiT]; exact hFeq
  · rw [map_rev_rev]; exact hIF
  · rw [map_rev_rev]; exact hCF

end SkewRestorationClock.Operators
