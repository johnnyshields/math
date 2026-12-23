/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnteringReads
import SkewRestorationBash.Exit.CellsFreeHeadModel
import SkewRestorationBash.Exit.CellsPredWindow
import SkewRestorationBash.Exit.CellsFrameNativeHeadsClosed

/-!
# The tangent-native identity of a read at a bounding grid

A read at a grid `t` that precedes a run is free at `t` or holds the end of the child that started at
`(t - 1) p`.  In both cases its head window, tested on a tangent `t_{d'} = e_{d'} - ρ_{d'} e_w` of the
gap row `ρ` of the cell product, is the native zero model tested on the same tangent:
`tangent_free_read` (the window is a native model, the one model differs from the zero model by the gap
generator, which kills the tangents) and `tangent_ending_read` (the window on the kernel of the input row
is the normalized terminal proper block, which is `PD.TbR`, and the terminal native model of the pair data
turns it into the zero model up to a rank-one term with the gap row).  `tangent_native_read` combines them
for a read with its `ReadNative` data.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- At a free grid whose words are the native one table, `headWin` is the native one model. -/
theorem headWin_eq_oneModel {D : Diagram} {n p w j : ℕ} (hj : 1 ≤ j) (hp : 0 < p)
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : j * p + 0 + (w + 1) ≤ n + 1) (N : H8NativeRead w)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hf : IsFreeGridHead D ((j - 1) * p) p (p + w))
    (h₀ : GridBoundaryReturn D ((j - 1) * p) (p + w) p)
    (h₁ : GridBoundaryReturn D ((j - 1) * p + p) (p + w) (w + 1))
    (hX : ∀ i : Fin (w + 1), (i ∈ N.one.rows ↔ Xw D (j * p + 0 + i.val : ℕ) = 1) ∧
      (i ∈ N.one.cols ↔ Yw D (j * p + 0 + i.val : ℕ) = 1)) :
    headWin hT p w j = N.oneModel := by
  have hqa : j * p + 0 = (j - 1) * p + p := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.succ_mul]
  have hq : 0 < j * p + 0 := by
    have := Nat.mul_pos (show 0 < j by omega) hp
    omega
  unfold headWin
  rw [cellsWin_pos hT hw]
  exact free_head_window_eq_model hqa hD hT hq hw N N.one hGauge hf h₀ h₁ hX

/-- **A read free at the grid `t` agrees with the native zero model on every tangent.**  Its words at
the head are the rows and columns of the native zero table or of the native one table; the two models
differ by a multiple of the gap generator, which kills every tangent. -/
theorem tangent_free_read {D : Diagram} {n p w t : ℕ} (hp : 0 < p) (hD : IsConnectedSkew D)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ht1 : 1 ≤ t)
    (hw : t * p + 0 + (w + 1) ≤ n + 1) (A : H8NativeRead w) (T : PowerSeries CohField)
    (hT0 : PowerSeries.coeff 0 T = 1) (cA : CohField)
    (hgap : A.oneModel - A.zeroModel = cA • h8CommonGap w T)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (A.gauge : PowerSeries CohField))
    (hfree : FreeAt D p w t)
    (hflags : (∀ i : Fin (w + 1),
        (i ∈ A.zero.rows ↔ Xw D (t * p + 0 + i.val : ℕ) = 1) ∧
        (i ∈ A.zero.cols ↔ Yw D (t * p + 0 + i.val : ℕ) = 1)) ∨
      (∀ i : Fin (w + 1),
        (i ∈ A.one.rows ↔ Xw D (t * p + 0 + i.val : ℕ) = 1) ∧
        (i ∈ A.one.cols ↔ Yw D (t * p + 0 + i.val : ℕ) = 1))) :
    ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        A.zeroModel *ᵥ tdVec w d' hd' (gapRow w T) := by
  intro d' hd' _
  obtain ⟨hf, h₀, h₁⟩ := hfree
  rcases hflags with hz | ho
  · rw [headWin_eq_zeroModel ht1 hp hD hT hw A hGauge hf h₀ h₁ hz]
  · rw [headWin_eq_oneModel ht1 hp hD hT hw A hGauge hf h₀ h₁ ho]
    have h1 : A.oneModel = A.zeroModel + cA • h8CommonGap w T := by
      rw [← hgap]; abel
    rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, commonGap_mulVec_td hd' T hT0]
    simp

/-- The cap gauge depends only on the coefficients through degree `w`. -/
theorem capSeriesGauge_congr_prefix {w : ℕ} (a b : (PowerSeries CohField)ˣ)
    (h : ∀ k ≤ w, PowerSeries.coeff k (a : PowerSeries CohField) =
      PowerSeries.coeff k (b : PowerSeries CohField)) :
    capSeriesGauge w a = capSeriesGauge w b := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (a : PowerSeries CohField)) (w + 1) i j =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (b : PowerSeries CohField)) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs
  · exact h _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))
  · rfl

set_option maxHeartbeats 1600000 in
/-- **A read holding the end of a child at the grid `t` agrees with the native zero model on every
tangent.**  The head window at the grid where the cell ends acts on the kernel of the input row as the
normalized terminal proper block of the cell; that block is `PD.TbR` (the tail field), and the terminal
native model of the pair data turns it into the native zero model of `A`, up to a rank-one term whose
row is the gap row, which kills the tangents. -/
theorem tangent_ending_read {η : MarkedInner} {D : Diagram} {n t : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ht1 : 1 ≤ t)
    {hw : (t - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (hwp : η.width < η.period.toNat)
    (AE : CentralOccupiedGridReceipt η (c := (t - 1) * η.period.toNat) (l := η.period.toNat) hT hw)
    (hk : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    {A B : H8NativeRead η.width}
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width A B (centralNativeCellProduct η))
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (A.gauge : PowerSeries CohField))
    (htail : AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤
          η.period.toNat + η.width + 1)) = PD.TbR.physicalInverse) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        A.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  intro d' hd' _
  have hct : (t - 1) * η.period.toNat + η.period.toNat = t * η.period.toNat := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp [Nat.succ_mul]
  have hρ : ∑ j : Fin (η.width + 1), PowerSeries.coeff (η.width - j.val)
      (centralNativeCellProduct η) *
        tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) j = 0 := by
    have h := congrFun (commonGap_mulVec_td hd' (centralNativeCellProduct η) hT0) 0
    have e : h8CommonGap η.width (centralNativeCellProduct η) =
        Matrix.vecMulVec (Pi.single 0 1 : Fin (η.width + 1) → CohField)
          (gapRow η.width (centralNativeCellProduct η)) := rfl
    rw [e] at h
    have e2 : ∀ j : Fin (η.width + 1), PowerSeries.coeff (η.width - j.val)
        (centralNativeCellProduct η) = gapRow η.width (centralNativeCellProduct η) j :=
      fun j => (gapRow_apply _ j).symm
    simp only [e2]
    simpa [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] using h
  have hwin : headWin hT η.period.toNat η.width t *ᵥ
        tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
      normalizedInverse (capSeriesGauge η.width A.gauge) PD.TbR.physicalInverse *ᵥ
        tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
    funext i
    have h := receipt_pred_window_ker AE hct hk
      (tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) hρ hwp i
    rw [htail] at h
    have hU : Units.map (powerSeriesToeplitz η.width).toMonoidHom
        (gridCoframeUnit (wholePhysicalCoframeCap (cellProfile D).2 hT)) =
        capSeriesGauge η.width A.gauge := by
      refine capSeriesGauge_congr_prefix _ _ fun k hk' => ?_
      rw [← hGauge k hk']
      show PowerSeries.coeff k (PowerSeries.mk
        (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients) = _
      rw [PowerSeries.coeff_mk]
    rw [hU] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hterm := h8_terminal_native_model (w := η.width) (g := B.gauge) (h := A.gauge)
    PD.TbR A.zero PD.hH PD.hcR PD.hhR PD.hrR PD.hcR'
  have hprod : (↑(A.gauge * B.gauge) : PowerSeries CohField) = centralNativeCellProduct η := PD.hT
  rw [hprod] at hterm
  have hz : A.zeroModel = normalizedInverse (capSeriesGauge η.width A.gauge)
      PD.TbR.physicalInverse + Matrix.vecMulVec
        ((normalizedInverse (capSeriesGauge η.width A.gauge) A.zero.physicalInverse).col
          (Fin.last η.width)) (gapRow η.width (centralNativeCellProduct η)) := hterm
  rw [hwin, hz, Matrix.add_mulVec, rankOne_mulVec_td hd' _ _ (gapRow_last _ hT0)]
  simp

/-- **The tangent-native identity of a read at the grid `t`.**  A read with its native data, free at
`t` with the flags of a native table or holding the end of a child that started at `(t - 1) p`, has the
head window of the native zero model of `A` on every tangent of the gap row of the cell product. -/
theorem tangent_native_read {η : MarkedInner} {X : Diagram} {A B : H8NativeRead η.width}
    {cA cB : CohField}
    {PD : PairBoardDataCorner (η.period.toNat + η.width) η.width A B (centralNativeCellProduct η)}
    (hR : ReadNative η X A B cA cB PD)
    (hgap : A.oneModel - A.zeroModel = cA • h8CommonGap η.width (centralNativeCellProduct η))
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) (hη : η.IsLegal)
    (hX : IsConnectedSkew X) {n t : ℕ} (hT : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ht1 : 1 ≤ t) (hk : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hcase :
      (FreeAt X η.period.toNat η.width t ∧
        ((∀ i : Fin (η.width + 1),
          (i ∈ A.zero.rows ↔ Xw X (t * η.period.toNat + 0 + i.val : ℕ) = 1) ∧
          (i ∈ A.zero.cols ↔ Yw X (t * η.period.toNat + 0 + i.val : ℕ) = 1)) ∨
        (∀ i : Fin (η.width + 1),
          (i ∈ A.one.rows ↔ Xw X (t * η.period.toNat + 0 + i.val : ℕ) = 1) ∧
          (i ∈ A.one.cols ↔ Yw X (t * η.period.toNat + 0 + i.val : ℕ) = 1)))) ∨
      (∃ (hw : (t - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
        (AE : CentralOccupiedGridReceipt η (c := (t - 1) * η.period.toNat)
          (l := η.period.toNat) hT hw), True)) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hT η.period.toNat η.width t *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        A.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    have := Int.toNat_of_nonneg hη.period_pos.le
    omega
  rcases hcase with ⟨hfree, hflags⟩ | ⟨hw, AE, -⟩
  · exact tangent_free_read hp hX hT ht1 hk A (centralNativeCellProduct η) hT0 cA hgap
      (hR.gauge hT).1 hfree hflags
  · exact tangent_ending_read hT ht1 hwp AE hk PD hT0 (hR.gauge hT).1 (hR.tail hT AE)

end SkewRestorationBash
