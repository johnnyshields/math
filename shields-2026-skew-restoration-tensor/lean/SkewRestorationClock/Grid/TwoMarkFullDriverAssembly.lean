/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkFullDriverAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.NoLaterRowsSource
import SkewRestorationClock.Compensation.TwoMarkRunFullMotion
import SkewRestorationClock.Grid.TwoMarkCoveredDriver
import SkewRestorationClock.Grid.TwoMarkNeutralCaps

/-!
# First drivers on the chart and its mate

For `eq:connection` and `eq:outgoing`, the source driver matrices are the exact linear
first-head outputs of the compensated input. The source strip bound gives their positive rows;
the mate instead uses native action on a cut head or the whole-interval kernel comparison.
-/

namespace SkewRestorationClock.Grid

open PowerSeries Matrix SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Words

section Output

variable {K : Type*} [Field K] {m p w : ℕ}

/-- The first output on `z^p [Wv]_{≤w}/W`, as a linear map of the low input `v`. -/
private noncomputable def fullDriverBlock (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (W : K⟦X⟧) (p w : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  blk (P * mulMat m W⁻¹) p p (w + 1) * mulMat w W

private theorem zmat_compensated (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (W : K⟦X⟧) (hwin : p + (w + 1) ≤ m + 1) (v : Fin (w + 1) → K) :
    Zmat P (bSeries W w v * W⁻¹) p (w + 1) =
      mulMat w (ofVec w (fullDriverBlock P W p w *ᵥ v)) := by
  have hdrive : drive P (bSeries W w v * W⁻¹) p =
      drive (P * mulMat m W⁻¹) (bSeries W w v) p := by
    unfold drive
    rw [← Matrix.mulVec_mulVec, mulMat_mulVec]
    rw [show W⁻¹ * ((X : K⟦X⟧) ^ p * bSeries W w v) = X ^ p * (bSeries W w v * W⁻¹)
      by ac_rfl]
  have hn : coeffVec w (bSeries W w v) = mulMat w W *ᵥ v := by
    calc
      coeffVec w (bSeries W w v) = coeffVec w (W * ofVec w v) := by
        funext i
        simp only [coeffVec_apply, bSeries, coeff_mk, if_pos (Nat.lt_succ_iff.mp i.2)]
      _ = mulMat w W *ᵥ v := by rw [← mulMat_mulVec, coeffVec_ofVec]
  calc
    _ = Zmat (P * mulMat m W⁻¹) (bSeries W w v) p (w + 1) := by unfold Zmat; rw [hdrive]
    _ = mulMat w (act (blk (P * mulMat m W⁻¹) p p (w + 1)) (bSeries W w v)) :=
      zmat_eq_act_blk_poly _ _ (fun _ hn' => coeff_bSeries_of_gt W w v hn') hwin
    _ = _ := by rw [act, hn, Matrix.mulVec_mulVec]; rfl

private theorem driver_block_rows {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hwin : p + (w + 1) ≤ m + 1)
    (hnl : NoLaterRows m w p L) :
    Cell.RowEq (fullDriverBlock (projOp m L jtSeries) W p w) (pB m L p w) := by
  have eq := block_mul_row (projOp m L jtSeries) (mulMat m W⁻¹) p p p (w + 1) hwin
    (by
      intro i j hi k hk
      rcases hk with hk | hk
      · rw [ext_mulMat, if_neg (by omega), mul_zero]
      · rw [hnl (p + i) k (by omega) (by have := i.2; omega) hk, zero_mul])
  have e := eq.mul_right' (mulMat w W)
  rw [blk_mulMat_diag _ hwin, Matrix.mul_assoc, mulMat_inv_mul hW, Matrix.mul_one] at e
  exact e

private theorem driver_block_eq_of_after_cut
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hwin : p + (w + 1) ≤ m + 1)
    (hc : IsCut L (p + (w + 1))) :
    fullDriverBlock (projOp m L jtSeries) W p w = pB m L p w := by
  have eq := block_mul (projOp m L jtSeries) (mulMat m W⁻¹) p p p (w + 1) hwin
    (by
      intro i j k hk
      rcases hk with hk | hk
      · rw [ext_mulMat, if_neg (by omega), mul_zero]
      · rw [ext_eq_zero_of_cutAt (cutAt_projOp_of_isCut L jtSeries hc)
          (by have := i.2; omega) hk, zero_mul])
  rw [fullDriverBlock, eq, blk_mulMat_diag _ hwin, Matrix.mul_assoc, mulMat_inv_mul hW,
    Matrix.mul_one]

end Output

/-- The full compensated driver on the source chart has exact first-head output matrices with
native positive rows. No source reference cut or comparison of source and mate gauges is needed. -/
theorem source_full_driver_of_chart {r p w M : ℕ} {PF : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hM : 1 < M)
    (hwin : p + (w + 1) ≤ Prof.span PF + 1) {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0) :
    let m := Prof.span PF
    let L := Prof.properPaddedInverse PF
    ∃ AF BF : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      InitialCap (pB m L 0 w) AF ∧ InitialCap (pB m (antiT L) 0 w) BF ∧
      ∀ v : Fin (w + 1) → LambdaField,
        let u := bSeries W w v * W⁻¹
        Zmat (projOp m L jtSeries) u p (w + 1) = mulMat w (ofVec w (AF *ᵥ v)) ∧
        Zmat (projOp m (antiT L) jtSeries) u p (w + 1) = mulMat w (ofVec w (BF *ᵥ v)) := by
  intro m L
  have h₁ : 1 < span χ.D := by rwa [hspD]
  have hnl := chart_source_noLaterRows ⟨hχ, hper⟩ hch PF 0 (by rw [SkewGluing.translate_zero]) h₁
  have hdev := source_headDev_zero hχ hper hch (j := 1) le_rfl h₁
  rw [hwid, one_mul] at hnl
  rw [hwid] at hdev
  obtain ⟨cF, hcF⟩ := firstRow_of_headDev L p w 1 hdev.1
  obtain ⟨cG, hcG⟩ := firstRow_of_headDev (antiT L) p w 1 hdev.2
  rw [one_mul] at hcF hcG
  have capF := initialCap_iff_rowEq.mp (initialCap_of_firstRow_diff hcF)
  have capG := initialCap_iff_rowEq.mp (initialCap_of_firstRow_diff hcG)
  refine ⟨fullDriverBlock (projOp m L jtSeries) W p w,
    fullDriverBlock (projOp m (antiT L) jtSeries) W p w,
    initialCap_iff_rowEq.mpr ((driver_block_rows hW hwin hnl.1).trans' capF),
    initialCap_iff_rowEq.mpr ((driver_block_rows hW hwin hnl.2).trans' capG), ?_⟩
  intro v
  exact ⟨zmat_compensated _ W hwin v, zmat_compensated _ W hwin v⟩

/-- The data used in one reading of `eq:connection`: free action at a cut head, or the kernel
comparison on a first whole with native action of the trial on the compensated numerator. -/
inductive FirstReadDriver {m w : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p M : ℕ) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop where
  | free (hcut : IsCut L (p + (w + 1)))
      (hact : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m L) ⬝ᵥ v = 0 →
        (pB m L p w - A) *ᵥ v = 0) : FirstReadDriver L p M A
  | covered {l : ℕ} {large : ℕ → ℕ → Prop}
      {LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {R R' : LambdaField⟦X⟧}
      (hPR : PrivateReturn jtSeries (unitU m L jtSeries) (unitU m LT jtSeries)
        (unitU m (antiT L) jtSeries) (unitU m (antiT LT) jtSeries) R R' L LT p w large)
      (hS : StripBounds (projOp m LT jtSeries)
        (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p w M)
      (hl : large 1 l) (hwin : p + (l * p + w + 1) ≤ m + 1) (hcut : IsCut L p)
      (hR : AgreeBelow p R 1) (hR'0 : constantCoeff R' = 1)
      (hR' : GriddedBelow p (l * p + w + 1) R')
      (hNative : ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m L) ⬝ᵥ v = 0 →
        blk (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p p (w + 1) *ᵥ
          coeffVec w (bSeries (bW m L) w v) = A *ᵥ v) : FirstReadDriver L p M A

/-- The principal neutral action at a free `J₁`, from its tied free action and the neutral cap table. -/
theorem first_read_driver_free_of_tied_action {r m p w M : ℕ} (PH : Profile (r + 1))
    (hspan : Prof.span PH = m) (hsp : M * p + w = Prof.span PH) (hpos : 0 < M * p)
    (c0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cM : IsCut (Prof.properPaddedInverse PH) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse PH) p)
    (c2 : IsCut (Prof.properPaddedInverse PH) (p + (w + 1)))
    (hwin : p + (w + 1) ≤ Prof.span PH + 1)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    {Z0 Z1 Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C0 I0 C1 I1 CZ IZ : Finset (Fin (w + 1))}
    (hZ0 : IsPaddedInverse (mulMat w jtSeries) Z0 C0 I0)
    (hf0 : (I0.image Fin.val, C0.image Fin.val) = slotHead cs s t R C 0 0)
    (hZ1 : IsPaddedInverse (mulMat w jtSeries) Z1 C1 I1)
    (hf1 : (I1.image Fin.val, C1.image Fin.val) = slotHead cs s t R C 1 1)
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hf : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 0 0 ∨
      (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1)
    (hact : FreeHeadActionTied PH p M 1 w) :
    FirstReadDriver (castBoard PH hspan) p M (projOpOf Z jtSeries (unitU m (castBoard PH hspan) jtSeries)) := by
  subst m
  change FirstReadDriver (Prof.properPaddedInverse PH) p M
    (projOpOf Z jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
  exact .free c2 (by
    simpa only [one_mul] using neutral_connection_of_tied_action (j := 1) PH hsp hpos c0 cM
      (by simpa only [one_mul] using c1) (by simpa only [one_mul] using c2)
      (by simpa only [one_mul] using hwin) hb hI hT hZ0 hf0 hZ1 hf1 hZ hf hact)

private theorem first_read_driver_action {m p w M : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hm : m = M * p + w) (hw : w < p)
    (hwin : p + (w + 1) ≤ m + 1) {A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hD : FirstReadDriver L p M A) (v : Fin (w + 1) → LambdaField)
    (hv : rhoRow w (bW m L) ⬝ᵥ v = 0) :
    Zmat (projOp m L jtSeries) (bSeries (bW m L) w v * (bW m L)⁻¹) p (w + 1) =
      mulMat w (ofVec w (A *ᵥ v)) := by
  obtain ⟨hL', h0', _⟩ := board_antiT hL h0 hlast
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have hW : constantCoeff (bW m L) ≠ 0 := by
    rw [bW, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hH hU) hU'
  cases hD with
  | free hc hact =>
      have h := hact v hv
      rw [Matrix.sub_mulVec, sub_eq_zero] at h
      rw [zmat_compensated _ _ hwin, driver_block_eq_of_after_cut hW hwin hc, h]
  | covered hPR hS hl hwhole hcut hR hR'0 hR' hNative =>
      have hv' : rhoRow w (wOf jtSeries (unitU m L jtSeries) (unitU m (antiT L) jtSeries)) ⬝ᵥ v = 0 := by
        simpa only [wOf, ← mul_assoc] using hv
      obtain ⟨_, h⟩ := first_covered_driver hm hw hPR hS hl hwhole hcut hR hR'0 hR' hH hU hU' A v hv'
        (by simpa only [wOf, ← mul_assoc] using hNative v hv)
      simpa only [projOp, wOf, ← mul_assoc, act, coeffVec_compensated_driver hW v] using h

private theorem driver_weight_turn {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : bW m (antiT L) = bW m L := by
  unfold bW
  rw [antiT_antiT]
  ac_rfl

/-- Join the actual chart outputs and the first-head data in the two readings of the mate. -/
theorem full_driver_agrees_of_chart {r p w M : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hM : 1 < M) (hw : w < p)
    (hm : Prof.span PF = M * p + w) (hspan : Prof.span PH = Prof.span PF)
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hP : FirstReadDriver (castBoard PH hspan) p M A)
    (hK : FirstReadDriver (antiT (castBoard PH hspan)) p M B) :
    FullDriverAgrees (Prof.properPaddedInverse PF) (castBoard PH hspan) p A B := by
  let L := castBoard PH hspan
  have hwin : p + (w + 1) ≤ Prof.span PF + 1 := by
    have hpm : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [one_mul] at hpm
    omega
  have hw0 : constantCoeff (bW (Prof.span PF) L) ≠ 0 := castBoard_weight_nonzero PH hspan
  obtain ⟨AF, BF, hAF, hBF, hF⟩ := source_full_driver_of_chart hχ hper hch hwid hspD hM hwin hw0
  obtain ⟨_, _, _, hL, h0, hlast, _, _⟩ := castBoardPair PH hspan
  obtain ⟨hL', h0', hlast'⟩ := board_antiT hL h0 hlast
  refine ⟨AF, BF, hAF, hBF, ?_⟩
  intro v hv
  obtain ⟨hf, hg⟩ := hF v
  have hv' : rhoRow w (bW (Prof.span PF) (antiT L)) ⬝ᵥ v = 0 := by
    rw [driver_weight_turn]; exact hv
  exact ⟨hf, hg, first_read_driver_action hL h0 hlast hm hw hwin hP v hv,
    by simpa only [driver_weight_turn] using first_read_driver_action hL' h0' hlast' hm hw hwin hK v hv'⟩

end SkewRestorationClock.Grid
