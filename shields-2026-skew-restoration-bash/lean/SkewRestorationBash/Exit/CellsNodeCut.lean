/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowCutLift
import SkewRestorationBash.Exit.CellsTerminalNative

/-!
# The cut of the mate at the start of the terminal block

At a node of a run that is free in the mate and in the source, if the window difference vanishes in the
last column at every output `b ≤ s` (the offset `w - b` exceeds the ceiling), and the source has a
strict cut at `g p + s` with a nonzero corner of its window at `(s, w)`, then the mate has a strict cut at
`g p + s`.  The paper: ``all earlier outputs of the last column still vanish by the upper offset bound,
and its nonzero corner is unchanged''; the cut is the part of ``the genuine cut before the shared
terminal interval'' that does not need the connected whole.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The normalized entry at the first nonzero output of a column supported from `s`. -/
theorem norm_last_at_s {w : ℕ} (g : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (g : PowerSeries CohField) = 1)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (b0 : Fin (w + 1))
    (hP : ∀ b : Fin (w + 1), b.val < b0.val → P b (Fin.last w) = 0) :
    normalizedInverse (capSeriesGauge w g) P b0 (Fin.last w) = P b0 (Fin.last w) := by
  rw [gauge_last_col g hg0, Finset.sum_eq_single b0]
  · rw [gaugeInv_diag g hg0, one_mul]
  · intro c _ hc
    by_cases hlt : c < b0
    · rw [hP c hlt, mul_zero]
    · have : b0 < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hc)
      rw [gauge_inv_upper_zero g b0 c this, zero_mul]
  · simp

open Classical in
/-- **The mate has the source's cut at `g p + s`.** -/
theorem node_cut_of_ceiling {F H : Diagram} {n p w s g : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hg1 : 1 ≤ g) (hs1 : 1 ≤ s) (hsw : s ≤ w)
    (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (hfH : FreeAt H p w g) (hfF : FreeAt F p w g)
    (gs : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.constantCoeff (gs : PowerSeries CohField) = 1)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (hX : ∀ b : Fin (w + 1), b.val ≤ s →
      (headWin hHT p w g - headWin hFT p w g) b (Fin.last w) = 0)
    (cF : HasPhysicalSquareCutBefore F (g * p + s))
    (hFc : headWin hFT p w g ⟨s, by omega⟩ (Fin.last w) ≠ 0) :
    HasPhysicalSquareCutBefore H (g * p + s) := by
  obtain ⟨WH, hWH, hQH⟩ := free_window_board hg1 hp hH hHT hfit gs gH hfH
  obtain ⟨WF, hWF, hQF⟩ := free_window_board hg1 hp hF hFT hfit gs gF hfF
  -- the source's raw last column vanishes below `s`
  have hF0 : ∀ b : Fin (w + 1), b.val < s → WF.physicalInverse b (Fin.last w) = 0 := by
    have h := last_col_eq_of_normalized gs hg0 WF.physicalInverse 0 (s - 1) (fun b hb => by
      rw [← hQF] at *
      have e0 : normalizedInverse (capSeriesGauge w gs) (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
          b (Fin.last w) = 0 := by
        simp [normalizedInverse]
      rw [e0, ← hQF]
      exact window_block_lower hFT cF b (Fin.last w) (by omega) (by simp; omega))
    intro b hb
    simpa using h b (by omega)
  have hFcorner : WF.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0 := by
    rw [← norm_last_at_s gs hg0 WF.physicalInverse ⟨s, by omega⟩ (fun b hb => hF0 b hb), ← hQF]
    exact hFc
  have heq : ∀ b : Fin (w + 1), b.val ≤ s →
      normalizedInverse (capSeriesGauge w gs) WH.physicalInverse b (Fin.last w) =
        normalizedInverse (capSeriesGauge w gs) WF.physicalInverse b (Fin.last w) := by
    intro b hb
    rw [← hQH, ← hQF]
    have := hX b hb
    rw [Matrix.sub_apply] at this
    exact sub_eq_zero.mp this
  obtain ⟨hwrow, hz, hne⟩ := board_last_col_of_ceiling gs hg0 WH WF s heq hF0 ⟨s, by omega⟩ rfl hFcorner
  have hcnt := gapBoard_cut_of_last_column WH hwrow hz ⟨s, by omega⟩ rfl hne
  exact window_cut_lift hH hHT hg1 hp hfit (by omega) (freeAt_cuts hg1 hfH).1 WH
    (fun i => (hWH i).1) (fun i => (hWH i).2) hcnt

end SkewRestorationBash
