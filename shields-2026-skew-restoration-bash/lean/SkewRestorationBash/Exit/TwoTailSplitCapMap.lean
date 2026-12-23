/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitWindow
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# The actual cap at a width below the width of the grid

`ordinary_one_tail_actual_cap_window_map` for a cap of width `w` cut inside a grid that is longer
(`M * p ≤ N + 1`), with the three cuts the first interior pin uses.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField colPos colPos_cast rowPos rowPos_cast)

section CapMap

variable {w N : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "PMat" => Matrix Seat Seat PhysicalCoframeField
local notation "inc" => positiveRawEmbedding
local notation "Kphys" => PhysicalCoframeField

theorem tts_integral_raw_eval (w : ℕ) :
    (biasIntegralRaw w).map ordinaryPhysicalBiasEval = physicalRawMatrix (w + 1) := by
  let h : 0 + (w + 1) ≤ w + 1 := by simp
  have hf : strideWindow h = id := funext fun i => Fin.ext (Nat.zero_add i.val)
  have he := ordinary_physical_raw_window h
  rw [hf] at he
  exact he.symm

theorem tts_cap_only_bias_map {m : ℕ} (A : BiasBoard w m)
    (hA₀ : ∀ i, A.cols i ≠ 0) (B : OrdinaryGapBoard (rawBeforePole w)) (hz : 0 ∉ B.cols)
    (hr : Set.range A.rows = Set.range (capFlag B.rows))
    (hc : Set.range A.cols = Set.range (capFlag B.cols)) :
    (liveCapNormalized B.inverse hz).map inc =
      (⟨A, A, hA₀⟩ : BiasLocalRead w m m).normalizedHead ordinaryPhysicalBiasEval := by
  let T := physicalRawMatrix (w + 1)
  let r : Fin m ↪ Seat := ⟨A.rows, A.rows_strict.injective⟩
  let c : Fin m ↪ Seat := ⟨A.cols, A.cols_strict.injective⟩
  let BA := (A.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹
  let BB := B.inverse.map inc
  have hA : T.submatrix r c = A.integralMatrix.map ordinaryPhysicalBiasEval := by
    change (physicalRawMatrix (w + 1)).submatrix r c = _
    rw [← tts_integral_raw_eval]
    rfl
  have hu : IsUnit (A.integralMatrix.map ordinaryPhysicalBiasEval).det := by
    rw [show (A.integralMatrix.map ordinaryPhysicalBiasEval).det =
      ordinaryPhysicalBiasEval A.integralMatrix.det from (ordinaryPhysicalBiasEval.map_det _).symm,
      isUnit_iff_ne_zero]
    intro h
    have hz' : A.integralMatrix.det = 0 :=
      ordinary_physical_bias_eval_injective (h.trans ordinaryPhysicalBiasEval.map_zero.symm)
    exact A.integralMatrix_det_mod_two (by rw [hz', map_zero])
  have hBA : BA * T.submatrix r c = 1 := by
    rw [hA]
    exact Matrix.nonsing_inv_mul _ hu
  have hBB : T.submatrix (capFlag B.rows) (capFlag B.cols) * BB = 1 := by
    have h := congrArg (fun Q : Matrix (↥B.rows) (↥B.rows) Kphys => Q.map inc) B.raw_mul_inverse
    rw [Matrix.map_mul, Matrix.map_one inc (map_zero inc) (map_one inc)] at h
    change ((rawBeforePole w).map inc).submatrix (capFlag B.rows) (capFlag B.cols) * BB = 1 at h
    rw [one_tail_raw_before_pole_map] at h
    exact h
  have hP : A.embeddedInverse ordinaryPhysicalBiasEval =
      embeddedNegativeInverse (capFlag B.rows) (capFlag B.cols) BB := by
    change embeddedNegativeInverse r c BA = _
    exact embedded_inverse_eq_of_flag_ranges r c (capFlag B.rows) (capFlag B.cols)
      T BA BB hBA hBB hr hc
  rw [one_tail_normalized_physical_cap_map, ← hP]
  unfold BiasLocalRead.normalizedHead
  congr 1
  apply Units.ext
  change Shields.toeplitzLower
      (columnCoefficients (creationColumn
        (embeddedNegativeInverse (capFlag B.rows) (capFlag B.cols) BB) T (Pi.single 0 1))) _ =
    Shields.toeplitzLower (columnCoefficients (A.capCreation ordinaryPhysicalBiasEval)) _
  rw [← hP, BiasBoard.capCreation, tts_integral_raw_eval]

theorem tts_cap_window_map (D : NoTailRead N)
    {M p : ℕ} (hN : M * p ≤ N + 1) (hp : w < p) (hM : 2 ≤ M)
    (grid : TtsPinCuts D.diagram p w 1)
    (A : OneTailActualCap D.diagram w) :
    (liveCapNormalized A.physicalBoard.inverse A.no_zero).map inc = oneTailBand D p w 0 := by
  have hp₀ : 0 < p := by omega
  have hs : p ≤ M * p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ M by omega)
  have ha : 0 + (w + 1) ≤ N + 1 := by omega
  have hc : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    exact grid.1
  obtain ⟨m, _, L, hL, _, _⟩ :=
    tts_one_tail_local_read D hN hp (j := 1) (by decide) (by omega) grid
  let P := (cellProfile D.diagram).2
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  have hA := one_tail_original_cap_flag_ranges D A hc ha
  have hr : Set.range L.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact ((hL x).1.symm.trans (hA x).1).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hcol : Set.range L.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact ((hL x).2.symm.trans (hA x).2).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ y.property⟩
  rw [tts_cap_only_bias_map L.cap L.cap_no_zero A.physicalBoard A.no_zero hr hcol]
  have h0 : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) 0 := by
    intro i
    simp
  have hwc : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (w + 1) := by
    let B := profileBetaDiagram P
    intro i
    have hR := rowPos_cast B i
    have hC := colPos_cast B i
    change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hR
    change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hC
    rw [P.zeta_last, sub_zero] at hR hC
    change (r i).val < w + 1 ↔ (c i).val < w + 1
    rw [Int.ofNat_inj.mp ((whole_proper_row_int P D.top i).trans hR.symm),
      Int.ofNat_inj.mp ((whole_proper_col_int P D.top i).trans hC.symm)]
    exact hc i
  have ha0 : 0 * p + (w + 1) ≤ N + 1 := by simpa only [Nat.zero_mul] using ha
  have hW0 : oneTailBand D p w 0 = D.Q.submatrix (strideWindow ha0) (strideWindow ha0) :=
    dite_eq_left ha0
  have heW : strideWindow ha0 = strideWindow ha := by
    funext i
    apply Fin.ext
    change 0 * p + i.val = 0 + i.val
    rw [Nat.zero_mul]
  rw [hW0, heW]
  symm
  unfold NoTailRead.Q
  unfold emptyRibbonPhysicalQ
  exact ordinary_driver_window_of_whole_flags r c (wholeProperInverse P)
    (whole_proper_cols_ne_zero P D.top) 0 (whole_proper_inverse_laws P D.top).1
    (whole_proper_inverse_laws P D.top).2 ha ha hwc h0
    (by simpa only [Nat.zero_add] using hwc)
    (⟨L.cap, L.cap, L.cap_no_zero⟩ : BiasLocalRead w m m)
    (fun x => (hL x).1) (fun x => (hL x).2) (fun x => (hL x).1) (fun x => (hL x).2)

end CapMap

end SkewRestorationBash
