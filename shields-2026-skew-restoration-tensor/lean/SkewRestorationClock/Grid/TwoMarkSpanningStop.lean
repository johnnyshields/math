/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSpanningStop.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeHeadAssemblyK
import SkewRestorationClock.Grid.FreeActionPairedDev
import SkewRestorationClock.Compensation.Comp2PairRunBoards
import SkewRestorationClock.Compensation.TwoMarkPairCaps
import SkewRestorationClock.Compensation.Comp2PairTurned
import SkewRestorationClock.Cell.NoLaterRowsCell

/-! A doubly free stop with either spanning corner supplies the last-column row comparison
in the spanning read and the later-row bounds in both reads. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Cell SkewRestorationClock.Compensation
  SkewRestorationClock.Domino

private theorem rowEq_of_headDev_zero {m p w j : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hdev : Cell.headDev L p w j = 0) : RowEq (pB m L (j * p) w) (pB m L 0 w) := by
  intro i hi k
  have h := (headDev_zero_iff_rows L p w j).mp hdev i (fun e => hi (congrArg Fin.val e)) k
  exact sub_eq_zero.mp (by simpa only [Matrix.sub_apply] using h)

/-- A spanning doubly free pair gives a stop before a covered head whenever it is met first.
The corner tests and cuts are at the same index `j` in the two reads. -/
theorem spanning_stop_rows_of_chart {r p j : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwω : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < χ.ω.width)
    (hj : 1 ≤ j) (hjM : j < span χ.D)
    (hwj : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (cP : IsCut (Prof.properPaddedInverse PH) (j * p))
    (cP' : IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)))
    (cM : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p))
    (cM' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)))
    (hz : ¬ BothCornersZeroAt PH p χ.ω.width j) :
    let m := Prof.span PH
    let w := χ.ω.width
    let L := Prof.properPaddedInverse PH
    NoLaterRows m w (j * p) L ∧ NoLaterRows m w (j * p) (antiT L) ∧
      (RowEq (pB m L (j * p) w) (pB m L 0 w) ∨
        RowEq (pB m (antiT L) (j * p) w) (pB m (antiT L) 0 w)) := by
  classical
  intro m w L
  refine ⟨noLaterRows_of_cut cP', noLaterRows_of_cut cM', ?_⟩
  have hFeq : PF.cells = translate 0 PF.cells := translate_zero.symm
  by_cases hp : blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0
  · right
    have hc : blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
      intro hm
      apply hz
      refine ⟨?_, ?_⟩
      · rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hwj cP cP']
        exact hp
      · rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hwj cM cM']
        exact hm
    obtain ⟨v, hv⟩ := rotate_mate_cells PH (show PH.cells = translate 0 PH.cells by rw [translate_zero])
    have hwinR : WindowsAgree p ω.rotate.E PH.rotate.cells := by
      have h := windowsAgree_translate_right (Y := ω.rotate.E)
        (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1 (-v)
        (windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin)
      rwa [hv, translate_translate_eq, neg_add_cancel, translate_zero] at h
    have hSR : PF.schur = PH.rotate.schur := by rw [Profile.schur_rotate]; exact hS
    have hcR : blk (Prof.properPaddedInverse PH.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 :=
      by rwa [blk_rotate]
    have hdev := native_pair_chart_free_prod_twoMark hχ hch PF PH.rotate hSR 0 hFeq
      (MarkedInner.isLegal_rotate hω) ((MarkedInner.period_rotate ω).trans hper) hwinR rfl
      ((MarkedInner.width_rotate ω).trans hwω) rfl hj hjM hw
      ((isCut_rotate_iff PH _).2 cM) ((isCut_rotate_iff PH _).2 cM')
      ((isCut_antiT_rotate PH _).2 cP) ((isCut_antiT_rotate PH _).2 cP') hcR
    rw [headDev_rotate] at hdev
    exact rowEq_of_headDev_zero _ hdev
  · left
    exact rowEq_of_headDev_zero _ (native_pair_chart_free_prod_twoMark hχ hch PF PH hS 0 hFeq
      hω hper hwin rfl hwω rfl hj hjM hw cP cP' cM cM' hp)

end SkewRestorationClock.Grid
