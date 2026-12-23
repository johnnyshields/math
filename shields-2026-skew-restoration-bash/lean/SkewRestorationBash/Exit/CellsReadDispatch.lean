/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsOccupiedDispatch

/-!
# Calibration of a source read and of an occupied read at a grid

`source_read_calibration` splits a source read `η.compose C` at a grid into free, start and ending;
`occupied_read_calibration` splits an occupied read into start and ending.  The free kind is
`free_read_calibration_of_mark`, the other two are `Exit.CellsOccupiedDispatch`.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

/-- **The calibration of a source read at a grid, in each of its three kinds.**  The source read
`X = η.compose C` is free at `g`, or a child starts at `g p`, or a child started at `(g - 1) p` and
none starts at `g p`. -/
theorem source_read_calibration {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C X : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hX : X = η.compose C)
    (hXc : IsConnectedSkew X) {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (N O : H8NativeRead η.width) (cL cR c : CohField)
    (hc : c ∈ centralOtherRaws (η.period.toNat + η.width))
    (hgap : N.oneModel - N.zeroModel = c • h8CommonGap η.width (centralNativeCellProduct η))
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N)
    (hlaw : ∀ {hw : g * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := g * η.period.toNat) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cL cR)
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width N O (centralNativeCellProduct η))
    (hTail : ∀ {hw : (g - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (AE : CentralOccupiedGridReceipt η (c := (g - 1) * η.period.toNat)
        (l := η.period.toNat) ht hw),
      AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
      PD.TbR.physicalInverse)
    (b₁ : Fin (η.width + 1) → CohField) (hv : FirstGridVector η ht N b₁)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hlow : ∀ k < η.period.toNat,
      (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients k ∈ letterField η.period.toNat)
    (hcase : FreeAt X η.period.toNat η.width g ∨
      PlacedPositiveComponent (chartBeta X) (g * η.period.toNat)
        (g * η.period.toNat + (η.period.toNat + η.width)) ∨
      (PlacedPositiveComponent (chartBeta X) ((g - 1) * η.period.toNat)
        ((g - 1) * η.period.toNat + (η.period.toNat + η.width)) ∧
       ¬ PlacedPositiveComponent (chartBeta X) (g * η.period.toNat)
        (g * η.period.toNat + (η.period.toNat + η.width)))) :
    FirstGridHeadCalibration (η.period.toNat + η.width)
      (cellStart (chartBeta X) (η.period.toNat + η.width) (g * η.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile X).2 ht).normalized.submatrix
        (strideWindow (by omega : g * η.period.toNat + (η.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * η.period.toNat + (η.width + 1) ≤ n + 1)))
      N.zeroModel (h8CommonStart N O (centralNativeCellProduct η))
      (h8CommonGap η.width (centralNativeCellProduct η)) := by
  have hwhole : cellSchur X = cellSchur (η.compose C) := by rw [hX]
  rcases hcase with hf | hs | ⟨he, hno⟩
  · exact free_read_calibration_of_mark hη hph hq hC hX rfl N O _ c hc hgap hZ hO hXc ht hg1 hgC
      hfit hGauge hf
  · obtain ⟨_, key⟩ := occupied_start_calibration hη.1 hq hC hC₂ hdis hne hXc hwhole ht hs N O cL cR
      hlaw b₁ hv hGauge
    exact key
  · obtain ⟨_, key⟩ := occupied_end_calibration hη.1 hq hC hC₂ hdis hne hXc hwhole hg1 ht he hno N O
      PD hTail b₁ hv hGauge hlow
    exact key

/-- **The calibration of an occupied read at a grid, in its two kinds.**  A child starts at `g p`, or
a child started at `(g - 1) p` and none starts at `g p`. -/
theorem occupied_read_calibration {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C)) {n g : ℕ}
    (hg1 : 1 ≤ g) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (N O : H8NativeRead η.width) (cL cR : CohField)
    (hlaw : ∀ {hw : g * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := g * η.period.toNat) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial N (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η) cL cR)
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
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k ∈ letterField η.period.toNat)
    (hcase : PlacedPositiveComponent (chartBeta D) (g * η.period.toNat)
        (g * η.period.toNat + (η.period.toNat + η.width)) ∨
      (PlacedPositiveComponent (chartBeta D) ((g - 1) * η.period.toNat)
        ((g - 1) * η.period.toNat + (η.period.toNat + η.width)) ∧
       ¬ PlacedPositiveComponent (chartBeta D) (g * η.period.toNat)
        (g * η.period.toNat + (η.period.toNat + η.width)))) :
    ∃ hfit : g * η.period.toNat + (η.width + 1) ≤ n + 1,
      FirstGridHeadCalibration (η.period.toNat + η.width)
        (cellStart (chartBeta D) (η.period.toNat + η.width) (g * η.period.toNat))
        ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
          (strideWindow hfit) (strideWindow hfit))
        N.zeroModel (h8CommonStart N O (centralNativeCellProduct η))
        (h8CommonGap η.width (centralNativeCellProduct η)) := by
  rcases hcase with hs | ⟨he, hno⟩
  · exact occupied_start_calibration hη hq hC hC₂ hdis hne hD hwhole ht hs N O cL cR hlaw b₁ hv
      hGauge
  · exact occupied_end_calibration hη hq hC hC₂ hdis hne hD hwhole hg1 ht he hno N O PD hTail b₁
      hv hGauge hlow

/-- **The calibration of the half-turned source read at a grid, in each of its three kinds.**  The
read `rotate (η.compose C)` is against the native read `O`, with the stencil of the pair `(N, O)`. -/
theorem rotate_source_read_calibration {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hXc : IsConnectedSkew (rotate (η.compose C))) {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (ht : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (N O : H8NativeRead η.width) (cN cO : CohField)
    (hNO : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hZ : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (hO : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (hlaw : ∀ {hw : g * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (A : CentralOccupiedGridReceipt η (c := g * η.period.toNat) (l := η.width + 1) ht hw),
      H8NativePairLaws (η.period.toNat + η.width)
        (nativeWithInitial O (A.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
          (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) N
        (centralNativeCellProduct η) cO cN)
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width O N (centralNativeCellProduct η))
    (hTail : ∀ {hw : (g - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
      (AE : CentralOccupiedGridReceipt η (c := (g - 1) * η.period.toNat)
        (l := η.period.toNat) ht hw),
      AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
      PD.TbR.physicalInverse)
    (b₁ : Fin (η.width + 1) → CohField) (hv : FirstGridVector η ht O b₁)
    (hGauge : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 ht).coefficients k =
        PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hlow : ∀ k < η.period.toNat,
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 ht).coefficients k ∈
        letterField η.period.toNat) :
    FirstGridHeadCalibration (η.period.toNat + η.width)
      (cellStart (chartBeta (rotate (η.compose C))) (η.period.toNat + η.width)
        (g * η.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 ht).normalized.submatrix
        (strideWindow (by omega : g * η.period.toNat + (η.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * η.period.toNat + (η.width + 1) ≤ n + 1)))
      O.zeroModel (h8CommonStart N O (centralNativeCellProduct η))
      (h8CommonGap η.width (centralNativeCellProduct η)) := by
  have hwhole : cellSchur (rotate (η.compose C)) = cellSchur (η.compose C) := cellSchur_rotate _
  by_cases hs : PlacedPositiveComponent (chartBeta (rotate (η.compose C))) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width))
  · obtain ⟨_, key⟩ := occupied_start_calibration hη.1 hq hC hC₂ hdis hne hXc hwhole ht hs O N cO cN
      hlaw b₁ hv hGauge
    rw [h8CommonStart_swap'] at key
    exact key
  by_cases he : PlacedPositiveComponent (chartBeta (rotate (η.compose C))) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width))
  · obtain ⟨_, key⟩ := occupied_end_calibration hη.1 hq hC hC₂ hdis hne hXc hwhole hg1 ht he hs O N
      PD hTail b₁ hv hGauge hlow
    rw [h8CommonStart_swap'] at key
    exact key
  · have hf : FreeAt (rotate (η.compose C)) η.period.toNat η.width g :=
      freeAt_of_no_start hη.1 hq hC hC₂ hdis hne (hη.1.isConnectedSkew_compose hC) rfl hg1 hgC
        (D := rotate (η.compose C)) (Or.inr (Or.inl rfl)) he hs
    exact rotate_source_free_calibration_at hη hph (by exact hq) hC N O (centralNativeCellProduct η) cN cO hNO hZ hO hXc ht hg1
      hgC hfit hGauge hf

end
end SkewRestorationBash
