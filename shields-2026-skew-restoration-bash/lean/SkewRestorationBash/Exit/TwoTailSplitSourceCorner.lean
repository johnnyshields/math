/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitWindow
import SkewRestorationBash.OrdinaryNoTailsNativePole

/-!
# The full-width corner of a window that is a connected board

A window of an original read whose flag words are those of a connected diagram `U` of span `w`,
between two square cuts, is the intrinsic inverse of `U` in the gauge of the actual cap.  The
gauge does not move the extreme northeast entry, so the corner of the window is minus the
reciprocal of the intrinsic monic of `U`.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Corner

variable {n a w : ℕ}

/-- **The corner of a window with the words of a connected board.** -/
theorem tts_window_corner (D : NoTailRead n) (hD : IsConnectedSkew D.diagram) (ha : 0 < a)
    (h : a + (w + 1) ≤ n + 1) (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    D.Q.submatrix (strideWindow h) (strideWindow h) 0 (Fin.last w) =
      -(noTailPanelMonic (cellProfile U).2)⁻¹ := by
  have hU' : (cellProfile U).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  rw [ordinary_no_tail_actual_panel_inverse D hD ha h c₀ c₁ hU hspan hU' hword]
  refine (ordinary_max_crossing_slot _ _ _ ?_).trans (no_tail_intrinsic_top _ hU')
  intro i j hi hj hstrict
  have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
  have hjw : j = Fin.last w := le_antisymm (Fin.le_last j) hj
  subst i
  subst j
  exact hstrict.elim (fun h => (lt_irrefl _ h).elim) (fun h => (lt_irrefl _ h).elim)

end Corner

end SkewRestorationBash
