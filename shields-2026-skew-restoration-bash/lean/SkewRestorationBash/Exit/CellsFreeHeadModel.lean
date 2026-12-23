/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeCuts
import SkewRestorationBash.PureCellH8Assembly
import SkewRestorationBash.PureCellHeadWordBridge
import SkewRestorationBash.PureCellNativeHead

/-!
# A free head window is its native model exactly

At a free grid with both boundary returns, the normalized whole inverse on the head window is the
normalized inverse of the weak board of the grid's flags, in the whole gauge (`original_free_head_weak_board`).
If those flags are the rows and columns of a native table `X` and the native gauge agrees with the whole
gauge through degree `w`, the window equals the native model of `X` exactly, with no error term.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Two gap boards with the same flags have the same physical inverse. -/
theorem gapBoard_inverse_eq {w : ℕ} (W X : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : W.rows = X.rows) (hs : W.cols = X.cols) : W.physicalInverse = X.physicalInverse := by
  apply W.solve_unique
  · intro i hi j
    exact W.output_absent hi
  · intro i hi j
    exact X.output_absent (hs ▸ hi)
  · intro i hi j
    rw [W.row_equation hi, X.row_equation (hr ▸ hi)]

/-- The head window at a free grid equals the native model of any table with its flags. -/
theorem free_head_window_eq_model {D : Diagram} {n a p w q : ℕ} (hqa : q = a + p)
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hq : 0 < q) (hw : q + (w + 1) ≤ n + 1) (N : H8NativeRead w)
    (X : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hf : IsFreeGridHead D a p (p + w)) (h₀ : GridBoundaryReturn D a (p + w) p)
    (h₁ : GridBoundaryReturn D (a + p) (p + w) (w + 1))
    (hX : ∀ i : Fin (w + 1), (i ∈ X.rows ↔ Xw D (q + i.val : ℕ) = 1) ∧
      (i ∈ X.cols ↔ Yw D (q + i.val : ℕ) = 1)) :
    (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw) =
      normalizedInverse (capSeriesGauge w N.gauge) X.physicalInverse := by
  subst hqa
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  obtain ⟨ha, hb, W, U, hrows, hcols, hGauge', hQ⟩ :=
    original_free_head_weak_board (w := w) ht hw hf h₀ h₁
  have hU : U = capSeriesGauge w N.gauge := by
    apply Units.ext
    exact hGauge'.trans (h8_original_head_gauge hw C N.gauge hGauge).symm
  rw [hU] at hQ
  have hcutWord := original_head_cut_flags_closed_words hD ht hq hw ha hb
  have hCut (i : Fin (w + 1)) : (i ∈ W.rows ↔ Xw D (a + p + i.val : ℕ) = 1) ∧
      (i ∈ W.cols ↔ Yw D (a + p + i.val : ℕ) = 1) := by
    have h := hcutWord i
    rw [hrows, hcols]
    exact h
  have hr : W.rows = X.rows := Finset.ext fun i => (hCut i).1.trans (hX i).1.symm
  have hs : W.cols = X.cols := Finset.ext fun i => (hCut i).2.trans (hX i).2.symm
  rw [hQ, gapBoard_inverse_eq W X hr hs]


/-- At a free grid `j ≥ 1` whose flag word is that of the native zero table, `headWin` is the native
zero model exactly. -/
theorem headWin_eq_zeroModel {D : Diagram} {n p w j : ℕ} (hj : 1 ≤ j) (hp : 0 < p)
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : j * p + 0 + (w + 1) ≤ n + 1) (N : H8NativeRead w)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hf : IsFreeGridHead D ((j - 1) * p) p (p + w))
    (h₀ : GridBoundaryReturn D ((j - 1) * p) (p + w) p)
    (h₁ : GridBoundaryReturn D ((j - 1) * p + p) (p + w) (w + 1))
    (hX : ∀ i : Fin (w + 1), (i ∈ N.zero.rows ↔ Xw D (j * p + 0 + i.val : ℕ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw D (j * p + 0 + i.val : ℕ) = 1)) :
    headWin hT p w j = N.zeroModel := by
  have hqa : j * p + 0 = (j - 1) * p + p := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.succ_mul]
  have hq : 0 < j * p + 0 := by
    have := Nat.mul_pos (show 0 < j by omega) hp
    omega
  unfold headWin
  rw [cellsWin_pos hT hw]
  exact free_head_window_eq_model hqa hD hT hq hw N N.zero hGauge hf h₀ h₁ hX

end SkewRestorationBash
