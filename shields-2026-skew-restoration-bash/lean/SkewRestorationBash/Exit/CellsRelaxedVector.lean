/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellReadCalibrations

/-!
# The relaxed first-grid vector

The paper's first-grid vector is the native column `L₀ e_w` plus a multiple `κ e₀` of the gap
direction, with `κ` omitting `h_S`.  `vector_initial_form` turns that into the form `I e_w + μ e₀` of
the native initial law, and `start_read_calibration_of_vector` is `start_read_calibration_at` with it.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

local notation "PS" => PowerSeries CohField

/-- **The relaxed first-grid vector in the form of the native initial law.**  If
`b₁ = L₀ e_w + κ e₀` with `κ` omitting `h_S`, then `b₁ = I e_w + μ e₀` with `μ` omitting `h_S`, `I` the
normalized inverse of the initial block: the initial law subtracts the last entry of the drive row from
`e₀`. -/
theorem vector_initial_form {S w : ℕ} (N O : H8NativeRead w) (T : PowerSeries CohField)
    (cL cR : CohField) (hN : H8NativePairLaws S N O T cL cR) (b₁ : Fin (w + 1) → CohField)
    (κ : CohField) (hκ : κ ∈ centralOtherRaws S)
    (hb : b₁ = N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) +
      κ • (Pi.single 0 1 : Fin (w + 1) → CohField)) :
    ∃ μ : CohField, μ ∈ centralOtherRaws S ∧
      b₁ = normalizedInverse (capSeriesGauge w N.gauge) N.initial *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) + μ • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
  set r := (((O.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) ∘ Fin.rev) ᵥ*
    powerSeriesToeplitz w T) with hr
  refine ⟨κ + r (Fin.last w), (centralOtherRaws S).add_mem hκ hN.right_drive_omits, ?_⟩
  have hI := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    M *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) hN.left_initial
  simp only [Matrix.sub_mulVec] at hI
  have hvv : Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) r *ᵥ
      (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
      r (Fin.last w) • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
    funext i
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hI2 : normalizedInverse (capSeriesGauge w N.gauge) N.initial *ᵥ
      (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
      N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) -
        Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) r *ᵥ
          (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) := hI
  rw [hb, hI2, hvv, add_smul]
  abel

/-- **The calibration of a start at the grid `c`, with the relaxed first-grid vector.**
`start_read_calibration_at` with `b₁ = L₀ e_w + κ e₀` (`κ` omitting `h_S`) in place of the returned
head's column. -/
theorem start_read_calibration_of_vector {η : MarkedInner} {D : Diagram} {n c : ℕ}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (A : CentralOccupiedGridReceipt η (l := η.width + 1) ht hw)
    (N O : H8NativeRead η.width) (cL cR : CohField)
    (hN' : H8NativePairLaws (η.period.toNat + η.width)
      (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
      (centralNativeCellProduct η) cL cR)
    (b₁ : Fin (η.width + 1) → CohField) (κ : CohField)
    (hκ : κ ∈ centralOtherRaws (η.period.toNat + η.width))
    (hb : b₁ = N.zeroModel *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) +
      κ • (Pi.single 0 1 : Fin (η.width + 1) → CohField))
    (hGauge : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
        PowerSeries.coeff k (N.gauge : PS))
    (hbK : (FirstH8StartAt.ofReceiptInitial hp hw A N).ColumnOmits b₁)
    (hshape : (FirstH8StartAt.ofReceiptInitial hp hw A N).ShapeAt b₁) :
    FirstGridHeadCalibration (η.period.toNat + η.width)
      (cellStart (chartBeta D) (η.period.toNat + η.width) c)
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow (by omega : c + (η.width + 1) ≤ n + 1))
        (strideWindow (by omega : c + (η.width + 1) ≤ n + 1)))
      N.zeroModel (h8CommonStart (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O
        (centralNativeCellProduct η)) (h8CommonGap η.width (centralNativeCellProduct η)) := by
  obtain ⟨μ, hμ, hvec⟩ := vector_initial_form _ O (centralNativeCellProduct η) cL cR hN' b₁ κ hκ hb
  exact original_start_h8_calibration_at_first ht hp hwp (by omega)
    (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O _
    (FirstH8StartAt.ofReceiptInitial hp hw A N) b₁ μ hμ hvec hbK hshape hGauge hN'.left_initial
    hN'.right_drive_omits

end
end SkewRestorationBash
