/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTerminalNative
import SkewRestorationBash.Exit.CellsSpanningZero
import SkewRestorationBash.Exit.OneTailPlacedRotate

/-!
# The last-column support of the zero difference

The exit equation needs `D_0 e_w` supported in rows `a` with `a + L ≥ w`, where `D_0` is the difference
of the zero models of the two half-turned reads.  The support condition holds for every `L` at least
the support width `L_0` of the two zero boards (`zero_diff_support_ge`, from the half-turn of the zero
boards), and it holds for `L = w - s` as soon as both half-turned diagrams have a strict square cut at
the grid offset `s` (`zero_diff_last_col_of_cuts`): the last column of a window is zero above the cut.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The last column of a head window is zero in the rows above a strict cut at `g p + s`. -/
theorem window_last_col_zero_of_cut {D : Diagram} {n p w s g : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hcut : HasPhysicalSquareCutBefore D (g * p + s)) (hsw : s ≤ w) (a : Fin (w + 1))
    (ha : a.val + (w - s) < w) : headWin hT p w g a (Fin.last w) = 0 :=
  window_block_lower hT hcut a (Fin.last w) (by omega) (by simp only [Fin.val_last]; omega)

/-- **The zero difference has last column supported below the cut.**  If the two native zero models are
the head windows of two diagrams at grid `g` and both diagrams have a strict square cut at `g p + s`,
the last column of `D_0` vanishes in the rows `a` with `a + (w - s) < w`. -/
theorem zero_diff_last_col_of_cuts {F F' : Diagram} {n p w s g : ℕ} (N' O' : H8NativeRead w)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile F').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFm : headWin hFT p w g = N'.zeroModel) (hFrm : headWin hFrT p w g = O'.zeroModel)
    (cF : HasPhysicalSquareCutBefore F (g * p + s))
    (cFr : HasPhysicalSquareCutBefore F' (g * p + s)) (hsw : s ≤ w) :
    ∀ a : Fin (w + 1), a.val + (w - s) < w → (N'.zeroModel - O'.zeroModel) a (Fin.last w) = 0 := by
  intro a ha
  rw [Matrix.sub_apply, ← hFm, ← hFrm, window_last_col_zero_of_cut hFT cF hsw a ha,
    window_last_col_zero_of_cut hFrT cFr hsw a ha, sub_zero]

/-- The support condition of `D_0`, once true for `L_0`, is true for every larger `L`. -/
theorem zero_diff_support_mono {w L₀ L : ℕ} (D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h : ∀ a : Fin (w + 1), a.val + L₀ < w → D a (Fin.last w) = 0) (hL : L₀ ≤ L) :
    ∀ a : Fin (w + 1), a.val + L < w → D a (Fin.last w) = 0 :=
  fun a ha => h a (by omega)

/-- **`D_0` of the half-turned reads: the support width exists and the condition holds above it.**
For the half-turned pair `N', O'` with `D_0' = -D_0`, there is `L_0 ≤ w` such that the last-column
support condition holds for every `L ≥ L_0`, together with the vanishing corner. -/
theorem zero_diff_support_ge {w : ℕ} (N O N' O' : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse)
    (hD0' : N'.zeroModel - O'.zeroModel = -(N.zeroModel - O.zeroModel)) :
    (N'.zeroModel - O'.zeroModel) 0 (Fin.last w) = 0 ∧ ∃ L₀ ≤ w, ∀ L, L₀ ≤ L →
      ∀ a : Fin (w + 1), a.val + L < w → (N'.zeroModel - O'.zeroModel) a (Fin.last w) = 0 := by
  obtain ⟨h0w, ⟨L₀, hL₀, hs⟩, -⟩ := D0_facts_of_turn N O hg0 hh0 hturn
  refine ⟨by rw [hD0', Matrix.neg_apply, h0w, neg_zero], L₀, hL₀, fun L hL a ha => ?_⟩
  rw [hD0', Matrix.neg_apply, hs a (by omega), neg_zero]

/-- **The same, with the half-turn's cut stated on the diagram itself.**  A strict cut of `rotate F` at
`m` is a strict cut of `F` at `span F - m + 1` (`cut_rotate_iff`), so the support of `D_0` follows from
two cuts of `F`: at `g p + s` and at `span F - (g p + s) + 1`. -/
theorem zero_diff_last_col_of_cut_pair {F : Diagram} {n p w s g : ℕ} (N' O' : H8NativeRead w)
    (hF : IsConnectedSkew F)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFm : headWin hFT p w g = N'.zeroModel) (hFrm : headWin hFrT p w g = O'.zeroModel)
    (cF : HasPhysicalSquareCutBefore F (g * p + s))
    (cFr : HasPhysicalSquareCutBefore F (span F - (g * p + s) + 1))
    (hsp : g * p + s ≤ span F) (hsw : s ≤ w) :
    ∀ a : Fin (w + 1), a.val + (w - s) < w → (N'.zeroModel - O'.zeroModel) a (Fin.last w) = 0 :=
  zero_diff_last_col_of_cuts N' O' hFT hFrT hFm hFrm cF
    ((cut_rotate_iff hF hsp).mpr cFr) hsw

end SkewRestorationBash
