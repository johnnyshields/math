/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellReadCalibrations
import SkewRestorationBash.Exit.CellsRelaxedVector
import SkewRestorationBash.Exit.CellsCarriedFrames
import SkewRestorationBash.CentralOccupiedGrid
import SkewRestorationBash.Exit.CellsFreeHeadWords

/-!
# Calibration of an occupied read at a grid

A read of the original setting that has a placed child at `g p` (a start) or at `(g - 1) p` with no
child at `g p` (an ending) is calibrated by `start_read_calibration_at` or
`ending_read_calibration_of_head` at the receipt of that child
(`central_pure_cell_occupied_grid_receipt`).  The inputs that are facts about the native pair, the
initial-block law of the receipt and the reflection of its terminal block, are hypotheses; so is the
first grid's vector of the direction (`FirstGridVector`).
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

/-- **The first grid's vector of a direction.**  `b₁` is the native column `L₀ e_w` plus a multiple
`κ e₀` of the gap direction with `κ` omitting `h_S`, and the whole coframe has the affine shape in the
column `G b₁` with the pole of the mark.  For a free first grid the shape is
`ending_shape_of_first_free`; for a first grid that is a start it is the shape of that start. -/
def FirstGridVector {D : Diagram} {n : ℕ} (η : MarkedInner)
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N : H8NativeRead η.width)
    (b₁ : Fin (η.width + 1) → CohField) : Prop :=
  (∃ κ : CohField, κ ∈ centralOtherRaws (η.period.toNat + η.width) ∧
    b₁ = N.zeroModel *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) +
      κ • (Pi.single 0 1 : Fin (η.width + 1) → CohField)) ∧
  (∀ i, ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁) i ∈
        centralOtherRaws (η.period.toNat + η.width)) ∧
  (∀ k ≤ η.period.toNat + η.width, ∃ x e : CohField,
    x ∈ centralOtherRaws (η.period.toNat + η.width) ∧
    e ∈ centralOtherRaws (η.period.toNat + η.width) ∧
    (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x +
      topQuotientOf physicalLetters (chartBeta η.E) *
        (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
          ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
            Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁)
              ⟨k - η.period.toNat, by omega⟩ else 0) +
      (topQuotientOf physicalLetters (chartBeta η.E))⁻¹ * e)

/-- **A read with an occupied grid: the start at `g`.**  The receipt of the child placed at `g p` is
produced by `central_pure_cell_occupied_grid_receipt`; the initial-block law of that receipt is the
input `hlaw`. -/
theorem occupied_start_calibration {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C)) {n g : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hPlaced : PlacedPositiveComponent (chartBeta D) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (N O : H8NativeRead η.width) (cL cR : CohField)
    (hlaw : ∀ {hw : g * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := g * η.period.toNat) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cL cR)
    (b₁ : Fin (η.width + 1) → CohField) (hv : FirstGridVector η ht N b₁)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField)) :
    ∃ hfit : g * η.period.toNat + (η.width + 1) ≤ n + 1,
      FirstGridHeadCalibration (η.period.toNat + η.width)
        (cellStart (chartBeta D) (η.period.toNat + η.width) (g * η.period.toNat))
        ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
          (strideWindow hfit) (strideWindow hfit))
        N.zeroModel (h8CommonStart N O (centralNativeCellProduct η))
        (h8CommonGap η.width (centralNativeCellProduct η)) := by
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    have := Int.toNat_of_nonneg hη.period_pos.le
    omega
  obtain ⟨-, hw, ⟨A⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hdis hne hD hwhole ht
    (c := g * η.period.toNat) (l := η.width + 1) (Or.inl rfl) hPlaced
  refine ⟨by omega, ?_⟩
  obtain ⟨κ, hκ, hb⟩ := hv.1
  exact start_read_calibration_of_vector hp hwp hw A N O cL cR (hlaw A) b₁ κ hκ hb hGauge hv.2.1
    hv.2.2

/-- **A read with an occupied grid: the end of the child that started at `g - 1`.**  No child starts
at `g p`.  The ending receipt (`l = p`) is produced at `c = (g - 1) p`; its terminal proper block is
the reflected initial board of the pair data (`hTail`). -/
theorem occupied_end_calibration {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C)) {n g : ℕ}
    (hg1 : 1 ≤ g) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hPlaced : PlacedPositiveComponent (chartBeta D) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (hno : ¬ PlacedPositiveComponent (chartBeta D) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (N O : H8NativeRead η.width)
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width N O (centralNativeCellProduct η))
    (hTail : ∀ {hw : (g - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (AE : CentralOccupiedGridReceipt η (c := (g - 1) * η.period.toNat)
        (l := η.period.toNat) ht hw),
      AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
      PD.TbR.physicalInverse)
    (b₁ : Fin (η.width + 1) → CohField) (hv : FirstGridVector η ht N b₁)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hlow : ∀ k < η.period.toNat,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k ∈ letterField η.period.toNat) :
    ∃ hfit : g * η.period.toNat + (η.width + 1) ≤ n + 1,
      FirstGridHeadCalibration (η.period.toNat + η.width)
        (cellStart (chartBeta D) (η.period.toNat + η.width) (g * η.period.toNat))
        ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
          (strideWindow hfit) (strideWindow hfit))
        N.zeroModel (h8CommonStart N O (centralNativeCellProduct η))
        (h8CommonGap η.width (centralNativeCellProduct η)) := by
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    have := Int.toNat_of_nonneg hη.period_pos.le
    omega
  obtain ⟨-, hw, ⟨AE⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hdis hne hD hwhole ht
    (c := (g - 1) * η.period.toNat) (l := η.period.toNat) (Or.inr rfl) hPlaced
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have e : (k + 1) * η.period.toNat = (k + 1 - 1) * η.period.toNat + η.period.toNat := by
    simp [Nat.succ_mul]
  have hcount : cellStart (chartBeta D) (η.period.toNat + η.width)
      ((k + 1 - 1) * η.period.toNat + η.period.toNat) = 0 := by
    classical
    rw [← e]
    unfold cellStart
    simp [hno]
  have hfit : (k + 1) * η.period.toNat + (η.width + 1) ≤ n + 1 := by
    rw [e]; omega
  refine ⟨hfit, ?_⟩
  obtain ⟨κ, hκ, hb⟩ := hv.1
  have key := ending_read_calibration_of_pair hp hwp hw AE N O _ PD rfl hGauge (hTail AE) hcount
    hlow b₁ κ hκ hb hv.2.1 hv.2.2
  have hQ : (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
      (strideWindow (by omega : (k + 1 - 1) * η.period.toNat + η.period.toNat + (η.width + 1) ≤ n + 1))
      (strideWindow (by omega : (k + 1 - 1) * η.period.toNat + η.period.toNat + (η.width + 1) ≤ n + 1)) =
    (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
      (strideWindow hfit) (strideWindow hfit) := by
    ext i j
    simp only [Matrix.submatrix_apply, strideWindow]
    congr 1 <;> exact Fin.ext (by simp only []; omega)
  have hc : cellStart (chartBeta D) (η.period.toNat + η.width)
      ((k + 1 - 1) * η.period.toNat + η.period.toNat) =
      cellStart (chartBeta D) (η.period.toNat + η.width) ((k + 1) * η.period.toNat) := by
    rw [e]
  rw [hQ, hc] at key
  exact key

end
end SkewRestorationBash
