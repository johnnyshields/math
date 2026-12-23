import SkewRestorationBash.PureCellFirstFreeAdaptor
import SkewRestorationBash.Exit.CellsFreeHeadWords

/-!
# The singly-free head words at a grid

`single_free_head_words_of_laws` for the composite source `ω.compose D`, with the flags of the free
head turned into `CellsHeadWordsAt` by `cellsHeadWordsAt_of_tables`.  The three calibrations of the
opposite read and of the two source reads are hypotheses, to be supplied per read as a free, a start
or an ending calibration.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

local notation "PS" => PowerSeries CohField

/-- **The singly-free head words at a grid, from the native laws.**  `single_free_head_words_of_laws`
for the composite source `ω.compose D`, with the flags of the free head turned into
`CellsHeadWordsAt` by `cellsHeadWordsAt_of_tables`. -/
theorem cells_head_words_singly_free_at {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hp2 : 2 ≤ ω.period) {D H : Diagram} {n g : ℕ}
    (hD : IsConnectedSkew D) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose D) = cellSchur H) (hg1 : 1 ≤ g)
    (hFT : (cellProfile (ω.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (ω.compose D))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * ω.period.toNat + 0 + (ω.width + 1) ≤ n + 1)
    (hfH : FreeAt H ω.period.toNat ω.width g)
    (hcount : cellStart (chartBeta H) (ω.period.toNat + ω.width) (g * ω.period.toNat) +
        cellStart (chartBeta (rotate H)) (ω.period.toNat + ω.width) (g * ω.period.toNat) =
      cellStart (chartBeta (ω.compose D)) (ω.period.toNat + ω.width) (g * ω.period.toNat) +
        cellStart (chartBeta (rotate (ω.compose D))) (ω.period.toNat + ω.width)
          (g * ω.period.toNat))
    (L R : H8NativeRead ω.width) (T : PS) (cL cR : CohField) (hcL : cL ≠ 0)
    (hN : H8NativePairLaws (ω.period.toNat + ω.width) L R T cL cR)
    (hZ : NativeZeroTable ω s t L) (hO : NativeOneTable ω s t L)
    (hgs : ∀ k ≤ ω.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (L.gauge : PS))
    (hlow : ∀ k < ω.period.toNat, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k ∈
      SkewCoframeRigidity.FixedCap.letterField ω.period.toNat)
    (hModelOpp : FirstGridHeadCalibration (ω.period.toNat + ω.width)
      (cellStart (chartBeta (rotate H)) (ω.period.toNat + ω.width) (g * ω.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized.submatrix
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))) R.zeroModel
      (h8CommonStart L R T) (h8CommonGap ω.width T))
    (hModelF : FirstGridHeadCalibration (ω.period.toNat + ω.width)
      (cellStart (chartBeta (ω.compose D)) (ω.period.toNat + ω.width) (g * ω.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile (ω.compose D)).2 hFT).normalized.submatrix
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))) L.zeroModel
      (h8CommonStart L R T) (h8CommonGap ω.width T))
    (hModelFr : FirstGridHeadCalibration (ω.period.toNat + ω.width)
      (cellStart (chartBeta (rotate (ω.compose D))) (ω.period.toNat + ω.width)
        (g * ω.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile (rotate (ω.compose D))).2 hFrT).normalized.submatrix
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))) R.zeroModel
      (h8CommonStart L R T) (h8CommonGap ω.width T)) :
    CellsHeadWordsAt H ω s t g := by
  have hF := hω.1.isConnectedSkew_compose hD
  have hwp : ω.width < ω.period.toNat := by
    have h : (ω.width : ℤ) < ω.period := hω.1.2.2.1.2
    have := Int.toNat_of_nonneg hω.1.period_pos.le
    omega
  have hp0 : 0 < ω.period.toNat := by omega
  have hfl := single_free_head_words_of_laws hF hH hwhole hg1 hp0 hwp hfit hFT hFrT hHT hHrT hfH
    hcount L R T cL cR hcL hN hgs hlow hModelOpp hModelF hModelFr
  have hHS := SkewRibbonPeriod.span_eq_xi_zero hH
  have hspan : g * ω.period.toNat + ω.width ≤ span H := by
    have : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := by rw [hHS, hHT]
    have h2 : span H = n + 1 := by exact_mod_cast this
    omega
  exact cellsHeadWordsAt_of_tables hH hω hph hp2 hZ hO hspan hfl

end
end SkewRestorationBash
