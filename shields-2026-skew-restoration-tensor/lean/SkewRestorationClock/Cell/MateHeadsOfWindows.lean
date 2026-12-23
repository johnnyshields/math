/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/MateHeadsOfWindows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyHmate
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Cell.SourceEnd
import SkewRestorationClock.Operators.StarDuality

/-!
# The end heads of the mate are those of the cell, from the windows (general `p`, `w`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`sec:cell`,
l. 586: "`A_σ, T_σ` for the initial and terminal proper head projections of the mate.  They agree with
the corresponding proper heads of `K` by the two windows").

`mateHeads_of_sel` takes a board `L` of the mate (span `m' = b + w`) and a board `LY` of the cell `K`
(span `s = p + w`) whose selections agree on the first `w + 1` positions in both readings (the
selections of the first window and, turned, of the last window: the words `hini`, `hterm`), with the
cuts of `K` at `w + 1` and `p` and of the mate at `w + 1` in both readings, and gives the four
identifications

* `A_+^m = A_+^K` (`window_heads_of_sel`) and `W^m = W^K` through degree `w`;
* `T_+^m = T_+^K`, `A_-^m = (T_+^K)^*`, `T_-^m = (A_+^K)^*` (`blk_projOp_antiT_adj`, `child_turn_head`),

with `^*` the adjoint for the Gram matrix of `W^K`.  This is `b20G_window_heads`, `b20G_T_plus`,
`b20G_T_minus` for every `p`, `w` and board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries Matrix

private theorem isCut_top₀ {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := by
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

private theorem map_rev_rev₀ {n : ℕ} (S : Finset (Fin n)) :
    (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
  ext x
  have e : ∀ y : Fin n, Fin.revPerm (Fin.revPerm y) = y := fun y => Fin.rev_rev y
  simp only [Finset.mem_map_equiv, Fin.revPerm_symm, e]

theorem mateHeads_of_sel {m' s p w b : ℕ} (hps : p + w = s) (hbm : b + w = m') (hwm' : w ≤ m')
    {L : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {C I : Finset (Fin (m' + 1))}
    (hL : IsPaddedInverse (mulMat m' jtSeries) L C I) (h0M : (0 : Fin (m' + 1)) ∉ C)
    (hlM : Fin.last m' ∉ I)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hlY : Fin.last s ∉ IY)
    (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (cM : IsCut L (w + 1)) (cMT : IsCut (antiT L) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈ C ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈ I ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈
        I.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IY.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m' + 1) x ∈
        C.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CY.map Fin.revPerm.toEmbedding) :
    Operators.blk (projOp m' L jtSeries) 0 0 (w + 1) =
        Operators.blk (projOp s LY jtSeries) 0 0 (w + 1) ∧
      (∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i (boardW m' L jtSeries)) ∧
      Operators.blk (projOp m' L jtSeries) b b (w + 1) =
        Operators.blk (projOp s LY jtSeries) p p (w + 1) ∧
      Operators.blk (projOp m' (antiT L) jtSeries) 0 0 (w + 1) =
        adj (gram w (boardW s LY jtSeries)) (Operators.blk (projOp s LY jtSeries) p p (w + 1)) ∧
      Operators.blk (projOp m' (antiT L) jtSeries) b b (w + 1) =
        adj (gram w (boardW s LY jtSeries)) (Operators.blk (projOp s LY jtSeries) 0 0 (w + 1)) := by
  obtain ⟨hA, hW⟩ := window_heads_of_sel hps hwm' hL h0M hY h0 c1 c2 cM cMT hCF hIF hCT hIT
  -- the turned boards
  obtain ⟨hL', h0L', hlL'⟩ := Ribbon.board_antiT hL h0M hlM
  obtain ⟨hY', h0Y', hlY'⟩ := Ribbon.board_antiT hY h0 hlY
  have hs1 : s + 1 - (w + 1) = p := by omega
  have hs2 : s + 1 - p = w + 1 := by omega
  have c1T : IsCut (antiT LY) (w + 1) := Cell.isCut_antiT_of LY (by rw [hs1]; exact c2)
  have c2T : IsCut (antiT LY) p := Cell.isCut_antiT_of LY (by rw [hs2]; exact c1)
  have cMTT : IsCut (antiT (antiT L)) (w + 1) := by rw [antiT_antiT]; exact cM
  obtain ⟨hAT, -⟩ := window_heads_of_sel hps hwm' hL' h0L' hY' h0Y' c1T c2T cMT cMTT
    hCT hIT
    (fun x => by rw [map_rev_rev₀, map_rev_rev₀]; exact hCF x)
    (fun x => by rw [map_rev_rev₀, map_rev_rev₀]; exact hIF x)
  -- constants of the units
  have hU : constantCoeff (unitU m' L jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL h0M
  have hU' : constantCoeff (unitU m' (antiT L) jtSeries) = 1 :=
    Domino.constantCoeff_unitU hL' h0L'
  have hUY : constantCoeff (unitU s LY jtSeries) = 1 := Domino.constantCoeff_unitU hY h0
  have hUY' : constantCoeff (unitU s (antiT LY) jtSeries) = 1 := Domino.constantCoeff_unitU hY' h0Y'
  have hGW : gram w (boardW m' L jtSeries) = gram w (boardW s LY jtSeries) :=
    gram_congr (fun n hn => (hW n hn).symm)
  have hbW : jtSeries * unitU m' (antiT L) jtSeries * unitU m' L jtSeries = boardW m' L jtSeries := by
    unfold boardW wOf; ring
  have hWc : constantCoeff (boardW s LY jtSeries) ≠ 0 := by
    unfold boardW wOf
    rw [map_mul, map_mul, constantCoeff_jtSeries, hUY, hUY']; simp
  have hG := isUnit_det_gram (w := w) hWc
  have hsym := gram_symm (w := w) (K := LambdaField) (boardW s LY jtSeries)
  -- the turned head of the cell
  have hTK : Operators.blk (projOp s LY jtSeries) p p (w + 1) =
      adj (gram w (boardW s LY jtSeries)) (Operators.blk (projOp s (antiT LY) jtSeries) 0 0 (w + 1)) := by
    have := child_turn_head (LY := antiT LY) hps hY' (by
      intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hlY hm)
      (by intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0 hm) c1T c2T
    rw [antiT_antiT] at this
    have hb : boardW s (antiT LY) jtSeries = boardW s LY jtSeries := by
      unfold boardW wOf; rw [antiT_antiT]; ring
    rw [hb] at this
    exact this
  refine ⟨hA, hW, ?_, ?_, ?_⟩
  · -- T_+^m = (A_-^m)^*
    have key := blk_projOp_antiT_adj (w := w) (m := m') (a := 0) (a' := b) (L := antiT L)
      (by omega) (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using cMT)
      (Cell.isCut_antiT_of _ (by
        have e : m' + 1 - b = w + 1 := by omega
        rw [e]; exact cMT))
      (by
        have e : b + (w + 1) = m' + 1 := by omega
        rw [e]; exact isCut_top₀ _)
      (by rw [hU']; exact one_ne_zero)
      (by rw [antiT_antiT, hU]; exact one_ne_zero)
    rw [antiT_antiT] at key
    rw [key]
    rw [hbW, hGW, hAT, hTK]
  · -- A_-^m = (T_+^K)^*
    rw [hAT, hTK, adj_adj hG hsym]
  · -- T_-^m = (A_+^m)^*
    have key := blk_projOp_antiT_adj (w := w) (m := m') (a := 0) (a' := b) (L := L)
      (by omega) (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using cM)
      (Cell.isCut_antiT_of _ (by
        have e : m' + 1 - b = w + 1 := by omega
        rw [e]; exact cM))
      (by
        have e : b + (w + 1) = m' + 1 := by omega
        rw [e]; exact isCut_top₀ _)
      (by rw [hU]; exact one_ne_zero) (by rw [hU']; exact one_ne_zero)
    rw [key]
    have hb3 : jtSeries * unitU m' L jtSeries * unitU m' (antiT L) jtSeries =
        boardW m' L jtSeries := by
      unfold boardW wOf; ring
    rw [hb3, hGW, hA]

end SkewRestorationClock.Cell
