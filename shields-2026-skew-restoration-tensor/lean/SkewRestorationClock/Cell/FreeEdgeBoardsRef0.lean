/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeEdgeBoardsRef0.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.EdgeRowsBoards
import SkewRestorationClock.Cell.InitialTripleSumZero

/-!
# `eq:free-edge` from the boards with the references of the source and of the mate independent

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`sec:cell`,
`lem:free-stop`: "On the source only first-row modifications occur [...] On the mate, expansion of the
summed difference [...] gives `eq:free-edge`").

`free_edge_of_boards_row_ref0` is `free_edge_of_boards_row` for the driver `z^d`, `0 ≤ d ≤ w`, with the
source heads `Bp + e g`, `Bm + e g'` built on the principal blocks `Bp`, `Bm` of the source at the
window `0` (not on the blocks `Ap`, `Am` of the mate): the initial-triple sum of the two reads
(`initial_triple_sum_all`, the derivative of the initial square) replaces the identification of the
blocks of the source with those of the mate.  The conclusion is `eq:free-edge` for the mate alone.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {m w s a : ℕ}

theorem free_edge_of_boards_row_ref0 {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1) (hwa : a + s + (w + 1) ≤ m + 1)
    (cF : EdgeCutSet3W LF w s a) (cG : EdgeCutSet3W (antiT LF) w s a)
    (cH : EdgeCutSet3W LH w s a) (cK : EdgeCutSet3W (antiT LH) w s a) (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (Ap Am Bp Bm Xn Xc X1 : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc gp1 gm1 : Fin (w + 1) → LambdaField)
    (hmPn : blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1) =
      Ap + Matrix.vecMulVec (e0 w) fpn + Xn)
    (hmPc : blk (projOp m LH jtSeries) a a (w + 1) = Ap + Matrix.vecMulVec (e0 w) fpc + Xc)
    (hmP1 : blk (projOp m LH jtSeries) s s (w + 1) = Ap + Matrix.vecMulVec (e0 w) fp1 + X1)
    (hmMn : blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1) =
      Am + Matrix.vecMulVec (e0 w) fmn - Xn)
    (hmMc : blk (projOp m (antiT LH) jtSeries) a a (w + 1) =
      Am + Matrix.vecMulVec (e0 w) fmc - Xc)
    (hmM1 : blk (projOp m (antiT LH) jtSeries) s s (w + 1) =
      Am + Matrix.vecMulVec (e0 w) fm1 - X1)
    (hsPn : blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1) = Bp + Matrix.vecMulVec (e0 w) gpn)
    (hsPc : blk (projOp m LF jtSeries) a a (w + 1) = Bp + Matrix.vecMulVec (e0 w) gpc)
    (hsP1 : blk (projOp m LF jtSeries) s s (w + 1) = Bp + Matrix.vecMulVec (e0 w) gp1)
    (hsMn : blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1) =
      Bm + Matrix.vecMulVec (e0 w) gmn)
    (hsMc : blk (projOp m (antiT LF) jtSeries) a a (w + 1) = Bm + Matrix.vecMulVec (e0 w) gmc)
    (hsM1 : blk (projOp m (antiT LF) jtSeries) s s (w + 1) = Bm + Matrix.vecMulVec (e0 w) gm1)
    (hn : fpn + fmn = gpn + gmn) (hc : fpc + fmc = gpc + gmc) (h1 : fp1 + fm1 = gp1 + gm1)
    (hAp : Ap = blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hAm : Am = blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (hBp : Bp = blk (projOp m LF jtSeries) 0 0 (w + 1))
    (hBm : Bm = blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
    (hcF : IsCut LF (w + 1)) (hcG : IsCut (antiT LF) (w + 1))
    (hcH : IsCut LH (w + 1)) (hcK : IsCut (antiT LH) (w + 1))
    {d : ℕ} (hdw : d ≤ w) (x : Fin (w + 1) → LambdaField) :
    InKe w (freeEdge (Ap - Am) X1 Xc Xn (mono w d) x ((fp1 - fm1) ⬝ᵥ mono w d) ((fpc - fmc) ⬝ᵥ x)) := by
  have hsum := edge_sum_all_row hF hH h0F h0H hlastF hlastH hχ hws hwa cF cG cH cK hs1 hvar
    (ofVec w (mono w d))
  have hz : InKe w ((edV (Ap + Matrix.vecMulVec (e0 w) fpn + Xn)
        (Ap + Matrix.vecMulVec (e0 w) fpc + Xc) (Ap + Matrix.vecMulVec (e0 w) fp1 + X1)
        (mono w d) x
      + edV (Am + Matrix.vecMulVec (e0 w) fmn - Xn) (Am + Matrix.vecMulVec (e0 w) fmc - Xc)
        (Am + Matrix.vecMulVec (e0 w) fm1 - X1) (mono w d) x)
      - (edV (Bp + Matrix.vecMulVec (e0 w) gpn) (Bp + Matrix.vecMulVec (e0 w) gpc)
          (Bp + Matrix.vecMulVec (e0 w) gp1) (mono w d) x
        + edV (Bm + Matrix.vecMulVec (e0 w) gmn) (Bm + Matrix.vecMulVec (e0 w) gmc)
          (Bm + Matrix.vecMulVec (e0 w) gm1) (mono w d) x)) := by
    have hD := inKe_mulVec_of_rowEq hsum x
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, edgeGen_mulVec, hmPn, hmPc, hmP1, hmMn, hmMc,
      hmM1, hsPn, hsPc, hsP1, hsMn, hsMc, hsM1] at hD
    exact hD
  have hS0' := initial_triple_sum_all hF hH h0F h0H hlastF hlastH hχ (by omega) hcF hcG hcH hcK
    hvar hdw x
  have hS0 : InKe w ((edV Bp Bp Bp (mono w d) x + edV Bm Bm Bm (mono w d) x) -
      (edV Ap Ap Ap (mono w d) x + edV Am Am Am (mono w d) x)) := by
    have h := inKe_sub inKe_zero hS0'
    rw [hAp, hAm, hBp, hBm]
    convert h using 1
    abel
  have hE := free_edge_expansion_ref Ap Am Bp Bm Xn Xc X1 fpn fmn fpc fmc fp1 fm1 gpn gmn gpc gmc
    gp1 gm1 hn hc h1 (mono w d) x hS0
  have := inKe_sub hE hz
  rwa [add_sub_cancel_left] at this

end SkewRestorationClock.Cell
