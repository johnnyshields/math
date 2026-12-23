/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstStartData

/-!
# The first-start defect along `t_d`, from four occupied-grid receipts

For the mate, its half-turn, the source and its half-turn, each starting a full cell at the first
grid, the receipts give the four `FirstH8Start` structures with one common product
`T = centralNativeCellProduct η`.  With native reads `N`, `O` shared by the two parents and the
native pair laws, the four first-grid calibrations give the defect of the first heads along `t_d`
with valuation below one.
-/

open scoped Matrix WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf cohLetters)

theorem strideWindow_congr {N a a' d : ℕ} (e : a = a') (h : a + d ≤ N) (h' : a' + d ≤ N) :
    strideWindow h = strideWindow h' := by
  subst e; rfl

theorem cellStart_of_start {D : Diagram} {p S : ℕ}
    (h : PlacedPositiveComponent (chartBeta D) p (p + S)) : cellStart (chartBeta D) S p = 1 := by
  classical
  rw [cellStart, ite_eq_left h]


/-- A first-grid window in `cellsWin` form is the window at the offset `p`. -/
theorem headWin_one {D : Diagram} {n p w : ℕ} (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : p + (w + 1) ≤ n + 1) :
    headWin hT p w 1 = (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
      (strideWindow hw) (strideWindow hw) := by
  have h1 : 1 * p + 0 + (w + 1) ≤ n + 1 := by simpa using hw
  unfold headWin
  rw [cellsWin_pos hT h1]
  have e : 1 * p + 0 = p := by simp
  rw [strideWindow_congr e h1 hw]

theorem coeff_zero_T {D : Diagram} {n p w : ℕ} {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {N : H8NativeRead w} {T : PowerSeries CohField} (B : FirstH8Start D (p := p) ht N T)
    (hp : 0 < p) : PowerSeries.coeff 0 T = 1 := by
  rw [← B.cell.paired_product 0 hp, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  have h1 := B.forward_unit
  have h2 := B.backward_unit
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1 h2
  rw [h1, h2, one_mul]

/-- The first-start defect along `t_d`, modulo the maximal ideal, from four occupied-grid receipts
sharing the native reads `N`, `O`. -/
theorem two_start_hCs {η : MarkedInner} {F H : Diagram} {n : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pH : PlacedPositiveComponent (chartBeta H) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pF : PlacedPositiveComponent (chartBeta F) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate F)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AH : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFrT hw)
    (N O : H8NativeRead η.width) (cN cO : CohField)
    (hNative : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (iH : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AH.cell.window.proper.submatrix f f = N.initial)
    (iHr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AHr.cell.window.proper.submatrix f f = O.initial)
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AF.cell.window.proper.submatrix f f = N.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AFr.cell.window.proper.submatrix f f = O.initial)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (d : ℕ) (hd : d < η.width + 1) (i : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 := by
  have hw' : η.period.toNat + (η.width + 1) ≤ n + 1 := by omega
  obtain ⟨BH⟩ := firstH8Start_of_receipt hHT hp hw pH AH N iH
  obtain ⟨BHr⟩ := firstH8Start_of_receipt hHrT hp hw pHr AHr O iHr
  obtain ⟨BF⟩ := firstH8Start_of_receipt hFT hp hw pF AF N iF
  obtain ⟨BFr⟩ := firstH8Start_of_receipt hFrT hp hw pFr AFr O iFr
  have calH := original_first_start_h8_calibration hHT hp hwp hw' N O _ BH gH
    hNative.left_initial hNative.right_drive_omits
  have calHr := original_first_start_h8_calibration hHrT hp hwp hw' O N _ BHr gHr
    hNative.right_initial hNative.left_drive_omits
  have calF := original_first_start_h8_calibration hFT hp hwp hw' N O _ BF gF
    hNative.left_initial hNative.right_drive_omits
  have calFr := original_first_start_h8_calibration hFrT hp hwp hw' O N _ BFr gFr
    hNative.right_initial hNative.left_drive_omits
  rw [cellStart_of_start pH] at calH
  rw [cellStart_of_start pHr] at calHr
  rw [cellStart_of_start pF] at calF
  rw [cellStart_of_start pFr] at calFr
  have hρ : ∀ k : Fin (η.width + 1), centralInfinity (η.period.toNat + η.width)
      (PowerSeries.coeff (η.width - k.val) (centralNativeCellProduct η)) ≤ 1 := fun k =>
    central_infinity_other (firstStart_T_low BH hwp _ (Nat.sub_le _ _))
  have hD := two_start_defect_lt_one (centralInfinity (η.period.toNat + η.width)) rfl N O
    (centralNativeCellProduct η) (centralNativeCellProduct η) (coeff_zero_T BH hp)
    (fun _ _ => rfl) hρ _ _ _ _ calH calHr calF calFr d hd
  rw [← headWin_one hHT hw', ← headWin_one hHrT hw', ← headWin_one hFT hw',
    ← headWin_one hFrT hw'] at hD
  have hb : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by simpa using hw'
  exact defect_lt_one_of_pair _ _
    (cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hb) hD i

theorem fgc_congr {w S c : ℕ} {Q N₁ N₂ T₁ T₂ V : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    (h : FirstGridHeadCalibration S c Q N₁ T₁ V) (h1 : N₁ = N₂) (h2 : T₁ = T₂) :
    FirstGridHeadCalibration S c Q N₂ T₂ V := by
  rw [← h1, ← h2]; exact h

theorem commonStart_congr {w : ℕ} (N O N' O' : H8NativeRead w) (T : PowerSeries CohField)
    (hZ : N'.zeroModel = N.zeroModel) (hZ' : O'.zeroModel = O.zeroModel) :
    h8CommonStart N' O' T = h8CommonStart N O T := by
  unfold h8CommonStart; rw [hZ, hZ']

theorem commonStart_congr_swap {w : ℕ} (N O N' O' : H8NativeRead w) (T : PowerSeries CohField)
    (hZ : N'.zeroModel = N.zeroModel) (hZ' : O'.zeroModel = O.zeroModel) :
    h8CommonStart O' N' T = h8CommonStart N O T := by
  unfold h8CommonStart; rw [hZ, hZ', add_comm (O.zeroModel *ᵥ _) (N.zeroModel *ᵥ _)]

theorem two_start_defect_lt_one_split {w S : ℕ} (v : Valuation CohField ℤᵐ⁰) (hv : v = centralInfinity S)
    (N O N' O' : H8NativeRead w) (TH TF : PowerSeries CohField)
    (hZ : N'.zeroModel = N.zeroModel) (hZ' : O'.zeroModel = O.zeroModel)
    (h0H : PowerSeries.coeff 0 TH = 1)
    (hT : ∀ k ≤ w, PowerSeries.coeff k TH = PowerSeries.coeff k TF)
    (hρ : ∀ d : Fin (w + 1), v (PowerSeries.coeff (w - d.val) TH) ≤ 1)
    (QH QHr QF QFr : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hH : FirstGridHeadCalibration S 1 QH N.zeroModel (h8CommonStart N O TH) (h8CommonGap w TH))
    (hHr : FirstGridHeadCalibration S 1 QHr O.zeroModel (h8CommonStart O N TH) (h8CommonGap w TH))
    (hF : FirstGridHeadCalibration S 1 QF N'.zeroModel (h8CommonStart N' O' TF) (h8CommonGap w TF))
    (hFr : FirstGridHeadCalibration S 1 QFr O'.zeroModel (h8CommonStart O' N' TF)
      (h8CommonGap w TF))
    (d : ℕ) (hd : d < w + 1) (i : Fin (w + 1)) :
    v ((((QH - QHr) - (QF - QFr)) *ᵥ tdVec w d hd (gapRow w TH)) i) < 1 := by
  have hS := commonStart_congr N O N' O' TF hZ hZ'
  have hS' := commonStart_congr O N O' N' TF hZ' hZ
  exact two_start_defect_lt_one v hv N O TH TF h0H hT hρ QH QHr QF QFr hH hHr
    (fgc_congr hF hZ hS) (fgc_congr hFr hZ' hS') d hd i

/-- As `two_start_hCs`, with the native reads of the mate and of the source different in their initial
blocks: only the zero tables (and so the common start and gap) are shared, which is what the
calibrations use.  Each parent carries its own pair laws and its own initial table.

Inputs of the first-start entrance for general marks (everything else is proved here):
* (R) the four occupied-grid receipts and the placement of a full cell at the first grid in each of
  the four reads (supplied by `central_pure_cell_occupied_grid_receipt`).
* (P) equality of the zero tables of the two parents, `hZ`, `hZ'`.  The zero table is the native
  table with the ports erased (`nativeGridRowWord ω s t · 0 0`), so (P) holds when the carried mark
  has the source's case, `W`-words and phases; the straight and EMPTY marks derive their phases from
  `W`, general marks carry (P) as a hypothesis.
* (Q) the native pair laws of each parent (`H8NativePairLaws`): the gap identities
  `one − zero = c • gap`, the initial identities `G⁻¹ I G = zero − e₀ rev(…) B`, and the low
  coefficients.  They are the contact identity of the initial head with the two native tables and
  have no producer in the tree.
* (G) the four gauge-prefix equalities, supplied by `h8_original_gauge_prefix_of_shared_admission`
  from the synchronization of the heads.
The initial tables `N.initial` are not inputs: they may be taken to be the head of the child's proper
board, so `initial_read` holds by definition and (Q) is then a statement about the actual child. -/
theorem two_start_hCs_split {η : MarkedInner} {F H : Diagram} {n : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pH : PlacedPositiveComponent (chartBeta H) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pF : PlacedPositiveComponent (chartBeta F) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate F)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AH : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFrT hw)
    (N O N' O' : H8NativeRead η.width) (cN cO cN' cO' : CohField)
    (hZ : N'.zeroModel = N.zeroModel) (hZ' : O'.zeroModel = O.zeroModel)
    (hNative : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hNative' : H8NativePairLaws (η.period.toNat + η.width) N' O' (centralNativeCellProduct η) cN' cO')
    (iH : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AH.cell.window.proper.submatrix f f = N.initial)
    (iHr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AHr.cell.window.proper.submatrix f f = O.initial)
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AF.cell.window.proper.submatrix f f = N'.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AFr.cell.window.proper.submatrix f f = O'.initial)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField))
    (d : ℕ) (hd : d < η.width + 1) (i : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 := by
  have hw' : η.period.toNat + (η.width + 1) ≤ n + 1 := by omega
  obtain ⟨BH⟩ := firstH8Start_of_receipt hHT hp hw pH AH N iH
  obtain ⟨BHr⟩ := firstH8Start_of_receipt hHrT hp hw pHr AHr O iHr
  obtain ⟨BF⟩ := firstH8Start_of_receipt hFT hp hw pF AF N' iF
  obtain ⟨BFr⟩ := firstH8Start_of_receipt hFrT hp hw pFr AFr O' iFr
  have calH := original_first_start_h8_calibration hHT hp hwp hw' N O _ BH gH
    hNative.left_initial hNative.right_drive_omits
  have calHr := original_first_start_h8_calibration hHrT hp hwp hw' O N _ BHr gHr
    hNative.right_initial hNative.left_drive_omits
  have calF := original_first_start_h8_calibration hFT hp hwp hw' N' O' _ BF gF
    hNative'.left_initial hNative'.right_drive_omits
  have calFr := original_first_start_h8_calibration hFrT hp hwp hw' O' N' _ BFr gFr
    hNative'.right_initial hNative'.left_drive_omits
  rw [cellStart_of_start pH] at calH
  rw [cellStart_of_start pHr] at calHr
  rw [cellStart_of_start pF] at calF
  rw [cellStart_of_start pFr] at calFr
  have hρ : ∀ k : Fin (η.width + 1), centralInfinity (η.period.toNat + η.width)
      (PowerSeries.coeff (η.width - k.val) (centralNativeCellProduct η)) ≤ 1 := fun k =>
    central_infinity_other (firstStart_T_low BH hwp _ (Nat.sub_le _ _))
  have hD := two_start_defect_lt_one_split (centralInfinity (η.period.toNat + η.width)) rfl N O
    N' O' (centralNativeCellProduct η) (centralNativeCellProduct η) hZ hZ' (coeff_zero_T BH hp)
    (fun _ _ => rfl) hρ _ _ _ _ calH calHr calF calFr d hd
  rw [← headWin_one hHT hw', ← headWin_one hHrT hw', ← headWin_one hFT hw',
    ← headWin_one hFrT hw'] at hD
  have hb : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by simpa using hw'
  exact defect_lt_one_of_pair _ _
    (cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hb) hD i

/-- The crossed pairing, for the half-turn branch of the carried mark: the mate's child reads the
source's inner in the other frame, so the mate's lower read is paired with the source's half-turn.
The source reads `F`, `rotate F` carry the native reads `O`, `N` respectively. -/
theorem two_start_hCs_crossed {η : MarkedInner} {F H : Diagram} {n : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pH : PlacedPositiveComponent (chartBeta H) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pF : PlacedPositiveComponent (chartBeta F) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate F)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AH : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFrT hw)
    (N O : H8NativeRead η.width) (cN cO : CohField)
    (hNative : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (iH : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AH.cell.window.proper.submatrix f f = N.initial)
    (iHr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AHr.cell.window.proper.submatrix f f = O.initial)
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AF.cell.window.proper.submatrix f f = O.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AFr.cell.window.proper.submatrix f f = N.initial)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (d : ℕ) (hd : d < η.width + 1) (i : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 := by
  have hw' : η.period.toNat + (η.width + 1) ≤ n + 1 := by omega
  obtain ⟨BH⟩ := firstH8Start_of_receipt hHT hp hw pH AH N iH
  obtain ⟨BHr⟩ := firstH8Start_of_receipt hHrT hp hw pHr AHr O iHr
  obtain ⟨BF⟩ := firstH8Start_of_receipt hFT hp hw pF AF O iF
  obtain ⟨BFr⟩ := firstH8Start_of_receipt hFrT hp hw pFr AFr N iFr
  have calH := original_first_start_h8_calibration hHT hp hwp hw' N O _ BH gH
    hNative.left_initial hNative.right_drive_omits
  have calHr := original_first_start_h8_calibration hHrT hp hwp hw' O N _ BHr gHr
    hNative.right_initial hNative.left_drive_omits
  have calF := original_first_start_h8_calibration hFT hp hwp hw' O N _ BF gF
    hNative.right_initial hNative.left_drive_omits
  have calFr := original_first_start_h8_calibration hFrT hp hwp hw' N O _ BFr gFr
    hNative.left_initial hNative.right_drive_omits
  rw [cellStart_of_start pH] at calH
  rw [cellStart_of_start pHr] at calHr
  rw [cellStart_of_start pF] at calF
  rw [cellStart_of_start pFr] at calFr
  have hρ : ∀ k : Fin (η.width + 1), centralInfinity (η.period.toNat + η.width)
      (PowerSeries.coeff (η.width - k.val) (centralNativeCellProduct η)) ≤ 1 := fun k =>
    central_infinity_other (firstStart_T_low BH hwp _ (Nat.sub_le _ _))
  have hD := two_start_defect_lt_one (centralInfinity (η.period.toNat + η.width)) rfl N O
    (centralNativeCellProduct η) (centralNativeCellProduct η) (coeff_zero_T BH hp)
    (fun _ _ => rfl) hρ _ _ _ _ calH calHr calFr calF d hd
  rw [← headWin_one hHT hw', ← headWin_one hHrT hw', ← headWin_one hFrT hw',
    ← headWin_one hFT hw'] at hD
  have hb : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by simpa using hw'
  exact defect_lt_one_of_pair _ _
    ((cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hb).trans (add_comm _ _)) hD i

/-- The crossed pairing of `two_start_hCs_crossed` with separate parents' initial blocks (rotated
branch): the source reads `F`, `rotate F` carry `(O', N')`, `(N', O')`, and only the zero tables are
shared.  As `two_start_hCs_split`, only the zero tables (and so the common start and gap) are shared, which is what the
calibrations use.  Each parent carries its own pair laws and its own initial table.

Inputs of the first-start entrance for general marks (everything else is proved here):
* (R) the four occupied-grid receipts and the placement of a full cell at the first grid in each of
  the four reads (supplied by `central_pure_cell_occupied_grid_receipt`).
* (P) equality of the zero tables of the two parents, `hZ`, `hZ'`.  The zero table is the native
  table with the ports erased (`nativeGridRowWord ω s t · 0 0`), so (P) holds when the carried mark
  has the source's case, `W`-words and phases; the straight and EMPTY marks derive their phases from
  `W`, general marks carry (P) as a hypothesis.
* (Q) the native pair laws of each parent (`H8NativePairLaws`): the gap identities
  `one − zero = c • gap`, the initial identities `G⁻¹ I G = zero − e₀ rev(…) B`, and the low
  coefficients.  They are the contact identity of the initial head with the two native tables and
  have no producer in the tree.
* (G) the four gauge-prefix equalities, supplied by `h8_original_gauge_prefix_of_shared_admission`
  from the synchronization of the heads.
The initial tables `N.initial` are not inputs: they may be taken to be the head of the child's proper
board, so `initial_read` holds by definition and (Q) is then a statement about the actual child. -/
theorem two_start_hCs_split_crossed {η : MarkedInner} {F H : Diagram} {n : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (pH : PlacedPositiveComponent (chartBeta H) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pHr : PlacedPositiveComponent (chartBeta (rotate H)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pF : PlacedPositiveComponent (chartBeta F) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (pFr : PlacedPositiveComponent (chartBeta (rotate F)) η.period.toNat
      (η.period.toNat + (η.period.toNat + η.width)))
    (AH : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHT hw)
    (AHr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hHrT hw)
    (AF : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFT hw)
    (AFr : CentralOccupiedGridReceipt η (c := η.period.toNat) (l := η.width + 1) hFrT hw)
    (N O N' O' : H8NativeRead η.width) (cN cO cN' cO' : CohField)
    (hZ : N'.zeroModel = N.zeroModel) (hZ' : O'.zeroModel = O.zeroModel)
    (hNative : H8NativePairLaws (η.period.toNat + η.width) N O (centralNativeCellProduct η) cN cO)
    (hNative' : H8NativePairLaws (η.period.toNat + η.width) N' O' (centralNativeCellProduct η) cN' cO')
    (iH : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AH.cell.window.proper.submatrix f f = N.initial)
    (iHr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AHr.cell.window.proper.submatrix f f = O.initial)
    (iF : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AF.cell.window.proper.submatrix f f = O'.initial)
    (iFr : let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
        strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
      AFr.cell.window.proper.submatrix f f = N'.initial)
    (gH : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gHr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (O'.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (N'.gauge : PowerSeries CohField))
    (d : ℕ) (hd : d < η.width + 1) (i : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width)
      ((((headWin hHT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i)) < 1 := by
  have hw' : η.period.toNat + (η.width + 1) ≤ n + 1 := by omega
  obtain ⟨BH⟩ := firstH8Start_of_receipt hHT hp hw pH AH N iH
  obtain ⟨BHr⟩ := firstH8Start_of_receipt hHrT hp hw pHr AHr O iHr
  obtain ⟨BF⟩ := firstH8Start_of_receipt hFT hp hw pF AF O' iF
  obtain ⟨BFr⟩ := firstH8Start_of_receipt hFrT hp hw pFr AFr N' iFr
  have calH := original_first_start_h8_calibration hHT hp hwp hw' N O _ BH gH
    hNative.left_initial hNative.right_drive_omits
  have calHr := original_first_start_h8_calibration hHrT hp hwp hw' O N _ BHr gHr
    hNative.right_initial hNative.left_drive_omits
  have calF := original_first_start_h8_calibration hFT hp hwp hw' O' N' _ BF gF
    hNative'.right_initial hNative'.left_drive_omits
  have calFr := original_first_start_h8_calibration hFrT hp hwp hw' N' O' _ BFr gFr
    hNative'.left_initial hNative'.right_drive_omits
  rw [cellStart_of_start pH] at calH
  rw [cellStart_of_start pHr] at calHr
  rw [cellStart_of_start pF] at calF
  rw [cellStart_of_start pFr] at calFr
  have hρ : ∀ k : Fin (η.width + 1), centralInfinity (η.period.toNat + η.width)
      (PowerSeries.coeff (η.width - k.val) (centralNativeCellProduct η)) ≤ 1 := fun k =>
    central_infinity_other (firstStart_T_low BH hwp _ (Nat.sub_le _ _))
  have hD := two_start_defect_lt_one_split (centralInfinity (η.period.toNat + η.width)) rfl N O
    N' O' (centralNativeCellProduct η) (centralNativeCellProduct η) hZ hZ' (coeff_zero_T BH hp)
    (fun _ _ => rfl) hρ _ _ _ _ calH calHr calFr calF d hd
  rw [← headWin_one hHT hw', ← headWin_one hHrT hw', ← headWin_one hFrT hw',
    ← headWin_one hFT hw'] at hD
  have hb : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by simpa using hw'
  exact defect_lt_one_of_pair _ _
    ((cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hb).trans (add_comm _ _)) hD i

end SkewRestorationBash
