/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroPencil

/-!
# The literal board of an interior window

An interior window of the whole inverse of a connected diagram, between two physical square cuts,
is the cap-gauge normalization of the physical inverse of a literal weak board over
`physicalRawMatrix (w + 1)`.  The flags of that board are the closed words of the window.  This is
the board whose flags the pencil argument recovers at a pin of the mate
(`rs:asymmetric-two-tail`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The window board.**  Row `x` of the window is a flag of the board exactly when the closed
word of `D` at position `t + x` is a row step, and likewise for columns; the band is the
normalized physical inverse of the board. -/
theorem tts_window_board {D : Diagram} (hD : IsConnectedSkew D) {n w t : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t)
    (ht : t + (w + 1) ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
    (hr : HasPhysicalSquareCutBefore D (t + (w + 1))) :
    ∃ (hg : wholeCreationCoefficients (cellProfile D).2 hTop 0 = 1)
      (B : OrdinaryGapBoard (physicalRawMatrix (w + 1))),
      (∀ x : Fin (w + 1), (x ∈ B.rows ↔ Xw D ((t + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ B.cols ↔ Yw D ((t + x.val : ℕ) : ℤ) = 1)) ∧
      (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow ht) (strideWindow ht) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) B.physicalInverse := by
  obtain ⟨hg, S, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ :=
    link_window_data' D hTop (t := t) (d := w + 1) ht hl hr
  refine ⟨hg, gapBoardOfEmb2 (physicalRawMatrix (w + 1)) r c V iAB iBA, fun x => ?_, ?_⟩
  · have rowIff : strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hTop) ↔
        Xw D ((t + x.val : ℕ) : ℤ) = 1 :=
      proper_row_mem_iff_Xw D hD hTop (p := t + x.val) (by omega)
        (by have := x.isLt; omega) (by have := x.isLt; omega)
    have colIff : strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hTop) ↔
        Yw D ((t + x.val : ℕ) : ℤ) = 1 :=
      proper_col_mem_iff_Yw D hD hTop (p := t + x.val) (by omega)
        (by have := x.isLt; omega) (by have := x.isLt; omega)
    constructor
    · change x ∈ Finset.univ.image r ↔ _
      rw [← rowIff, ← hR x]
      simp
    · change x ∈ Finset.univ.image c ↔ _
      rw [← colIff, ← hC x]
      simp
  · rw [hQ, gapBoardOfEmb2_physicalInverse]

end SkewRestorationBash
