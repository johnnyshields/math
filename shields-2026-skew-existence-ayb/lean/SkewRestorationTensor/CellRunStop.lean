/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellRunStop.lean (cited tensor)
import SkewRestorationTensor.CellFreeRun
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.NoLaterRowsSource

/-! # Geometry of the first cell stop -/

namespace SkewRestorationTensor

open Matrix PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Operators
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows

/-- At a stop, the positive rows of the plain mate head are initial. -/
theorem stop_positive_rows {m w p k : ℕ} (D : EnterBoardData m w p) (h : StopAt D k) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m D.LH jtSeries) (k * p) (k * p) (w + 1) i j =
        Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) i j := by
  intro i hi j
  have hh := congrFun (congrFun h i) j
  simp only [devOf, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.zero_apply] at hh
  rw [coeffVec_one_eq_e0_data] at hh
  simp only [e0, Pi.single_eq_of_ne hi, zero_mul, sub_zero] at hh
  exact sub_eq_zero.mp hh

/-- The paired projection identity transfers the absence of later positive-row input to
one mate read when it is known for the other and for both source reads. -/
theorem noLaterRows_pair_transfer {m w p a : ℕ} (D : EnterBoardData m w p)
    (rF : NoLaterRows m w a D.LF)
    (rG : NoLaterRows m w a (antiT D.LF))
    (rH : NoLaterRows m w a D.LH) :
    NoLaterRows m w a (antiT D.LH) := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH hH0 D.hχ
    (exists_letter_derivation m) (exists_variation m)
  intro i l hi hj hl
  have he := congrArg (fun A => Operators.ext A i l) hsum
  rw [ext_add, ext_add, rF i l hi hj hl, rG i l hi hj hl, rH i l hi hj hl] at he
  simpa using he.symm

theorem noLaterRows_pair_transfer_reverse {m w p a : ℕ} (D : EnterBoardData m w p)
    (rF : NoLaterRows m w a D.LF)
    (rG : NoLaterRows m w a (antiT D.LF))
    (rK : NoLaterRows m w a (antiT D.LH)) :
    NoLaterRows m w a D.LH := by
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH hH0 D.hχ
    (exists_letter_derivation m) (exists_variation m)
  intro i l hi hj hl
  have he := congrArg (fun A => Operators.ext A i l) hsum
  rw [ext_add, ext_add, rF i l hi hj hl, rG i l hi hj hl, rK i l hi hj hl] at he
  simpa using he.symm

/-- Source and mate have initial positive rows in both readings at any stop. -/
theorem stop_positive_rows_both {m w p k : ℕ} (D : EnterBoardData m w p)
    (sP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m D.LF jtSeries) (k * p) (k * p) (w + 1) i j =
        Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) i j)
    (sM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT D.LF) jtSeries) (k * p) (k * p) (w + 1) i j =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j)
    (hs : StopAt D k) :
    (∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m D.LH jtSeries) (k * p) (k * p) (w + 1) i j =
        Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) i j) ∧
    (∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT D.LH) jtSeries) (k * p) (k * p) (w + 1) i j =
        Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) i j) := by
  refine ⟨stop_positive_rows D hs, ?_⟩
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH hH0 D.hχ
    (exists_letter_derivation m) (exists_variation m)
  intro i hi j
  have h1 := congrArg (fun A => Operators.blk A (k * p) (k * p) (w + 1) i j) hsum
  have h0 := congrArg (fun A => Operators.blk A 0 0 (w + 1) i j) hsum
  simp only [blk_add, Matrix.add_apply] at h1 h0
  rw [sP i hi j, sM i hi j, stop_positive_rows D hs i hi j] at h1
  linear_combination h0 - h1

/-- In the two-free-first cell setting the actual earliest cell start is a stop.
Both mate readings have initial positive rows and no later positive-row input there. -/
theorem cell_first_stop_geometry {r s p : ℕ} {P Q : Profile (r + 1)} (K : Profile s)
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells)
    (hS : P.schur = Q.schur) (e : Prof.span Q = Prof.span P)
    (hK : Prof.span K = p + χ.ω.width) (hwin : WindowsAgree p K.cells Q.cells)
    (hcells : AllLargeAreCells Q p χ.ω.width)
    (hlarge : ∃ a l, LargeComp Q p χ.ω.width a l)
    (hfree : ¬ ((∃ l, LargeComp Q p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp Q p χ.ω.width a l ∧ a + l = span χ.D - 1))
    (D : EnterBoardData (Prof.span P) χ.ω.width p)
    (hLF : D.LF = Prof.properPaddedInverse P) (hLH : D.LH = castBoard Q e) :
    ∃ k, 2 ≤ k ∧ k < span χ.D ∧
      (∀ j, 1 ≤ j → j < k →
        ¬ CoverHead Q p χ.ω.width j ∧ ¬ CoverHead Q p χ.ω.width (span χ.D - j)) ∧
      (CellStartY p χ.ω.width (k * p) D.LH ∨
        CellStartY p χ.ω.width (k * p) (antiT D.LH)) ∧
      FreeHeadCuts D.LH p χ.ω.width (span χ.D) (CoverHead Q p χ.ω.width) ∧
      IsCut D.LH (span χ.D * p) ∧
      (∀ x, rhoRow χ.ω.width (boardW (Prof.span P) D.LH jtSeries) ⬝ᵥ x = 0 →
        headT (Prof.span P) χ.ω.width p D.LH jtSeries *ᵥ x =
          headT (Prof.span P) χ.ω.width (span χ.D * p) D.LH jtSeries *ᵥ x) ∧
      (∀ x, rhoRow χ.ω.width (boardW (Prof.span P) D.LH jtSeries) ⬝ᵥ x = 0 →
        headT (Prof.span P) χ.ω.width p (antiT D.LH) jtSeries *ᵥ x =
          headT (Prof.span P) χ.ω.width (span χ.D * p) (antiT D.LH) jtSeries *ᵥ x) ∧
      StopAt D k ∧
      (∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ j : Fin (χ.ω.width + 1),
        Operators.blk (projOp (Prof.span P) D.LH jtSeries) (k * p) (k * p)
            (χ.ω.width + 1) i j =
          Operators.blk (projOp (Prof.span P) D.LH jtSeries) 0 0 (χ.ω.width + 1) i j) ∧
      (∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ j : Fin (χ.ω.width + 1),
        Operators.blk (projOp (Prof.span P) (antiT D.LH) jtSeries) (k * p) (k * p)
            (χ.ω.width + 1) i j =
          Operators.blk (projOp (Prof.span P) (antiT D.LH) jtSeries) 0 0 (χ.ω.width + 1) i j) ∧
      NoLaterRows (Prof.span P) χ.ω.width (k * p) D.LF ∧
      NoLaterRows (Prof.span P) χ.ω.width (k * p) (antiT D.LF) ∧
      NoLaterRows (Prof.span P) χ.ω.width (k * p) D.LH ∧
      NoLaterRows (Prof.span P) χ.ω.width (k * p) (antiT D.LH) := by
  obtain ⟨k, hk2, hkM, hbefore, hstart, hcuts, hcutM, hfirstP, hfirstM⟩ :=
    cell_free_first_observations K hχ hch hS e hK hwin hcells hlarge hfree
  have hstartD : CellStartY p χ.ω.width (k * p) D.LH ∨
      CellStartY p χ.ω.width (k * p) (antiT D.LH) := by
    rw [hLH]
    exact hstart
  obtain ⟨sP, sM⟩ := chart_source_rows_initial hχ hch P 0
    (SkewGluing.translate_zero).symm (j := k) (by omega) hkM
  have sPD : ∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ j : Fin (χ.ω.width + 1),
      Operators.blk (projOp (Prof.span P) D.LF jtSeries) (k * p) (k * p)
          (χ.ω.width + 1) i j =
        Operators.blk (projOp (Prof.span P) D.LF jtSeries) 0 0 (χ.ω.width + 1) i j := by
    rw [hLF]; exact sP
  have sMD : ∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ j : Fin (χ.ω.width + 1),
      Operators.blk (projOp (Prof.span P) (antiT D.LF) jtSeries) (k * p) (k * p)
          (χ.ω.width + 1) i j =
        Operators.blk (projOp (Prof.span P) (antiT D.LF) jtSeries) 0 0 (χ.ω.width + 1) i j := by
    rw [hLF]; exact sM
  have hs : StopAt D k := stopAt_of_starts_nw D (by have := D.hws; omega) sPD sMD hstartD
  obtain ⟨rP, rM⟩ := stop_positive_rows_both D sPD sMD hs
  obtain ⟨rF, rG⟩ := chart_source_noLaterRows hχ hch P 0
    (SkewGluing.translate_zero).symm (j := k) hkM
  rw [← hLF] at rF rG
  have rMate : NoLaterRows (Prof.span P) χ.ω.width (k * p) D.LH ∧
      NoLaterRows (Prof.span P) χ.ω.width (k * p) (antiT D.LH) := by
    rcases hstartD with h | h
    · have hh := noLaterRows_of_cellStartY h
      exact ⟨hh, noLaterRows_pair_transfer D rF rG hh⟩
    · have hh := noLaterRows_of_cellStartY h
      exact ⟨noLaterRows_pair_transfer_reverse D rF rG hh, hh⟩
  have hcutsD : FreeHeadCuts D.LH p χ.ω.width (span χ.D) (CoverHead Q p χ.ω.width) := by
    rw [hLH]; exact hcuts
  have hcutMD : IsCut D.LH (span χ.D * p) := by rw [hLH]; exact hcutM
  refine ⟨k, hk2, hkM, hbefore, hstartD, hcutsD, hcutMD, ?_, ?_, hs, rP, rM, rF, rG, rMate⟩
  · rw [hLH]; exact hfirstP
  · rw [hLH]; exact hfirstM

end SkewRestorationTensor
