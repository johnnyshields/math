import SkewRestorationBash.Exit.CellsSourceBits
import SkewRestorationBash.Exit.CellsGapScalar
import SkewRestorationBash.PureCellSinglyFreeWords
import SkewRestorationBash.PureCellH8StartOfReceipt
import SkewRestorationBash.PureCellH8StartAt
import SkewRestorationBash.PureCellH8EndingPair
import SkewRestorationBash.PureCellH8EndingShape

/-!
# Calibrations of the three kinds of read at a grid

A read of the original setting at the grid `g` is free, a start of a child at `g`, or the end of a
child that started at `g - 1`.  `free_read_calibration_of_mark` and `rotate_source_free_calibration_at`
calibrate the free reads of the source and of its half-turn; `start_read_calibration_at` a start,
from the receipt of its child and the returned head of the first grid; `ending_first_vector` and
`ending_read_calibration_of_head` an ending, from the pair data, the reflection of the initial block
and the same returned head.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

local notation "PS" => PowerSeries CohField


/-- **The calibration of a free source read, for any native read of the mark.**  The composite
`X = η.compose D'` is free at the grid `g`; the read `N` is native for `η` and has gap `c`. -/
theorem free_read_calibration_of_mark {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {D' X : Diagram} (hD' : IsConnectedSkew D')
    (hX : X = η.compose D') {g n w : ℕ} (hw : η.width = w) (N O : H8NativeRead w) (T : PS)
    (c : CohField) (hc : c ∈ centralOtherRaws (η.period.toNat + w))
    (hgap : N.oneModel - N.zeroModel = c • h8CommonGap w T)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N)
    (hF : IsConnectedSkew X) (ht : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hg1 : 1 ≤ g) (hgD : g < span D')
    (hfit : g * η.period.toNat + 0 + (w + 1) ≤ n + 1)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile X).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hf : FreeAt X η.period.toNat w g) :
    FirstGridHeadCalibration (η.period.toNat + w)
      (cellStart (chartBeta X) (η.period.toNat + w) (g * η.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile X).2 ht).normalized.submatrix
        (strideWindow (by omega : g * η.period.toNat + (w + 1) ≤ n + 1))
        (strideWindow (by omega : g * η.period.toNat + (w + 1) ≤ n + 1)))
      N.zeroModel (h8CommonStart N O T) (h8CommonGap w T) := by
  subst hX hw
  have hp : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hbit := source_bit_of_free hη hph hp2 hD' hg1 hgD hF hf
  have hWords := h8_native_words_at_of_compiler hη hph hp2 hD' hgD.le hbit N (fun bit => by
    cases bit
    · exact hZ
    · exact hO)
  exact original_free_h8_calibration_at hF ht hg1 hp hfit N O T c hc hgap hGauge hf hWords

theorem h8CommonStart_swap' {w : ℕ} (L R : H8NativeRead w) (T : PS) :
    h8CommonStart L R T = h8CommonStart R L T := by
  unfold h8CommonStart
  rw [add_comm (L.zeroModel *ᵥ _) (R.zeroModel *ᵥ _)]

/-- **The calibration of the free half-turned source read.**  The read `rotate (ω.compose D)` is the
composite of the rotated mark `ω.rotate` with the rotated outer, and is read against the right
native read `R`, whose gap scalar is `cR`. -/
theorem rotate_source_free_calibration_at {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hp2 : 2 ≤ ω.period) {D : Diagram} {n g : ℕ}
    (hD : IsConnectedSkew D) (L R : H8NativeRead ω.width) (T : PS) (cL cR : CohField)
    (hN : H8NativePairLaws (ω.period.toNat + ω.width) L R T cL cR)
    (hZ : NativeZeroTable ω.rotate (ω.widthZ - t) (ω.widthZ - s) R)
    (hO : NativeOneTable ω.rotate (ω.widthZ - t) (ω.widthZ - s) R)
    (hFr : IsConnectedSkew (rotate (ω.compose D)))
    (ht : (cellProfile (rotate (ω.compose D))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hg1 : 1 ≤ g) (hgD : g < span D)
    (hfit : g * ω.period.toNat + 0 + (ω.width + 1) ≤ n + 1)
    (hGauge : ∀ k ≤ ω.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (ω.compose D))).2 ht).coefficients k =
        PowerSeries.coeff k (R.gauge : PS))
    (hf : FreeAt (rotate (ω.compose D)) ω.period.toNat ω.width g) :
    FirstGridHeadCalibration (ω.period.toNat + ω.width)
      (cellStart (chartBeta (rotate (ω.compose D))) (ω.period.toNat + ω.width)
        (g * ω.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile (rotate (ω.compose D))).2 ht).normalized.submatrix
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1))
        (strideWindow (by omega : g * ω.period.toNat + (ω.width + 1) ≤ n + 1)))
      R.zeroModel (h8CommonStart L R T) (h8CommonGap ω.width T) := by
  have hwr : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
  have hDr : IsConnectedSkew (SkewGluing.rotate D) := isConnectedSkew_rotate hD
  have hphr : ω.rotate.IsPhases (ω.widthZ - t) (ω.widthZ - s) := hω.isPhases_rotate hph
  have hmain := free_read_calibration_of_mark hω.rotate hphr (by exact hp2) hDr
    (X := rotate (ω.compose D)) (MarkedInner.rotate_compose hD.2.1 ω).symm (g := g) (n := n) hwr R L T cR
    hN.right_scalar_omits hN.right_gap hZ hO hFr ht hg1 (by rwa [span_rotate]) (by exact hfit)
    hGauge hf
  rw [h8CommonStart_swap' R L T] at hmain
  exact hmain


set_option maxHeartbeats 800000 in
/-- **The calibration of a start at the grid `c`, from the receipt of its child.**  The native read
is `N` with its initial block replaced by that of the receipt (`nativeWithInitial`), whose pair laws
`hN'` give the native initial law and the drive bound.  The first grid's vector `b₁` is the column
`L_bit e_w` of the first grid's returned head (`hbit`), and `h8_first_vector_of_native` turns that
into `b₁ = I e_w + μ e₀`; `ColumnOmits` and `ShapeAt` are the shape of the whole coframe at the first
grid of the direction. -/
theorem start_read_calibration_at {η : MarkedInner} {D : Diagram} {n c : ℕ}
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
    (bit : Bool) (b₁ : Fin (η.width + 1) → CohField)
    (hbit : b₁ = (if bit then N.oneModel else N.zeroModel) *ᵥ
      (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField))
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
  obtain ⟨μ, hμ, hvec⟩ := h8_first_vector_of_native _ O (centralNativeCellProduct η) cL cR hN'
    hN'.left_initial hN'.right_drive_omits bit
  exact original_start_h8_calibration_at_first ht hp hwp (by omega)
    (nativeWithInitial N (A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)))) O _
    (FirstH8StartAt.ofReceiptInitial hp hw A N) b₁ μ hμ
    (by rw [hbit]; exact hvec) hbK hshape hGauge hN'.left_initial hN'.right_drive_omits

/-- **The first grid's vector of the ending read, from its returned head.**  If `b₁` is the column
`L_bit e_w` of the first grid's returned head, then `b₁ = L₀ e_w + μ e₀` with `μ` omitting `h_S`: the
native initial law subtracts the last entry of the drive row from `e₀`. -/
theorem ending_first_vector {S w : ℕ} (N O : H8NativeRead w) (T : PowerSeries CohField)
    (cL cR : CohField) (hN : H8NativePairLaws S N O T cL cR) (bit : Bool)
    (b₁ : Fin (w + 1) → CohField)
    (hbit : b₁ = (if bit then N.oneModel else N.zeroModel) *ᵥ
      (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) :
    ∃ μ : CohField, μ ∈ centralOtherRaws S ∧
      b₁ = N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) +
        μ • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
  obtain ⟨μ, hμ, hvec⟩ := h8_first_vector_of_native N O T cL cR hN hN.left_initial
    hN.right_drive_omits bit
  set r := (((O.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) ∘ Fin.rev) ᵥ*
    powerSeriesToeplitz w T) with hr
  refine ⟨μ - r (Fin.last w), (centralOtherRaws S).sub_mem hμ hN.right_drive_omits, ?_⟩
  have hI := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    M *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) hN.left_initial
  simp only [Matrix.sub_mulVec] at hI
  have hvv : Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) r *ᵥ
      (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
      r (Fin.last w) • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
    funext i
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hvec' : (if bit then N.oneModel else N.zeroModel) *ᵥ
      (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
      normalizedInverse (capSeriesGauge w N.gauge) N.initial *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) +
        μ • (Pi.single 0 1 : Fin (w + 1) → CohField) := hvec
  rw [hbit, hvec']
  have hI' : normalizedInverse (capSeriesGauge w N.gauge) N.initial *ᵥ
      (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
      N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) -
        r (Fin.last w) • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
    have hI2 : normalizedInverse (capSeriesGauge w N.gauge) N.initial *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) =
        N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) -
          Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) r *ᵥ
            (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) := hI
    rw [hI2, hvv]
  rw [hI', sub_smul]
  abel

/-- **The calibration of an ending read, from the returned head of the first grid.**
`ending_read_calibration_of_pair` with `b₁` the column `L_bit e_w` of the first grid's returned head
(`hbit`): the identification `b₁ = L₀ e_w + μ e₀` is derived (`ending_first_vector`) from the pair
laws of the pair data, and the shape of the whole coframe at the first grid is `hshape`, `hbK`
(`ending_shape_of_first_free` when that grid is free). -/
theorem ending_read_calibration_of_head {η : MarkedInner} {D : Diagram} {n c : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (AE : CentralOccupiedGridReceipt η (l := η.period.toNat) ht hw)
    (N O : H8NativeRead η.width) (T : PowerSeries CohField)
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width N O T)
    (hT : T = centralNativeCellProduct η)
    (hgauge : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hTail : AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
      PD.TbR.physicalInverse)
    (hcount : cellStart (chartBeta D) (η.period.toNat + η.width) (c + η.period.toNat) = 0)
    (hlow : ∀ k < η.period.toNat,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k ∈ letterField η.period.toNat)
    (bit : Bool) (b₁ : Fin (η.width + 1) → CohField)
    (hbit : b₁ = (if bit then N.oneModel else N.zeroModel) *ᵥ
      (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField))
    (hbK : ∀ i, ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁) i ∈
          centralOtherRaws (η.period.toNat + η.width))
    (hshape : ∀ k ≤ η.period.toNat + η.width, ∃ x e : CohField,
      x ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      e ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x +
        topQuotientOf physicalLetters (chartBeta η.E) *
          (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
            ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
              Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁)
                ⟨k - η.period.toNat, by omega⟩ else 0) +
        (topQuotientOf physicalLetters (chartBeta η.E))⁻¹ * e) :
    FirstGridHeadCalibration (η.period.toNat + η.width)
      (cellStart (chartBeta D) (η.period.toNat + η.width) (c + η.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow (by omega : c + η.period.toNat + (η.width + 1) ≤ n + 1))
        (strideWindow (by omega : c + η.period.toNat + (η.width + 1) ≤ n + 1)))
      N.zeroModel (h8CommonStart N O T) (h8CommonGap η.width T) := by
  obtain ⟨μ, hμ, hb₁⟩ := ending_first_vector N O T _ _ PD.laws bit b₁ hbit
  exact ending_read_calibration_of_pair hp hwp hw AE N O T PD hT hgauge hTail hcount hlow b₁ μ hμ
    hb₁ hbK hshape

end
end SkewRestorationBash
