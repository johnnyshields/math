/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8Assembly
import SkewRestorationBash.PureCellStartDiagonalAt

/-!
# The h8 calibration of a start at a general grid

`FirstH8Start` and `original_first_start_h8_calibration` with the start position `q` separated from
the period `p`.  The affine shape of the whole coframe in the start's own column is the hypothesis
`FirstH8StartAt.Shape`; at grid one it is proved from the start's own child.  The private helpers
of `PureCellH8Assembly` used here are restated locally.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (cellPhysicalCoframe profileBetaDiagram_connected)
open SkewCoframeRigidity.Coframe (CohField cohLetters colPos)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

local notation "PS" => PowerSeries CohField
local notation "Seat" w => Fin (w + 1)
local notation "HeadMat" w => Matrix (Seat w) (Seat w) CohField

private def h8SeatZero (w : ℕ) : Fin (w + 1) → CohField := Pi.single 0 1
private def h8SeatLast (w : ℕ) : Fin (w + 1) → CohField := Pi.single (Fin.last w) 1

private def h8WholeGaugeSeries {n : ℕ} (C : PhysicalCoframeCap n) : PSˣ :=
  normalizedSeriesUnit (PowerSeries.mk C.coefficients) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero)

private theorem h8_whole_gauge_series_coeff {n : ℕ} (C : PhysicalCoframeCap n) (k : ℕ) :
    PowerSeries.coeff k (h8WholeGaugeSeries C : PS) = C.coefficients k := by
  change PowerSeries.coeff k (PowerSeries.mk C.coefficients) = _
  rw [PowerSeries.coeff_mk]

private theorem h8_cap_gauge_prefix {w : ℕ} (a b : PSˣ)
    (h : ∀ k ≤ w, PowerSeries.coeff k (a : PS) = PowerSeries.coeff k (b : PS)) :
    capSeriesGauge w a = capSeriesGauge w b := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (a : PS)) (w + 1) i j =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (b : PS)) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs
  · exact h _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))
  · rfl


private theorem h8_low_letter_field {p S : ℕ} (h : p ≤ S) {a : CohField}
    (ha : a ∈ letterField p) : a ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ ha
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, ne_of_lt (lt_of_lt_of_le hk h), rfl⟩


/-- The actual bordered first start and its complete proper weak square.
The initial submatrix equality is the literal placement input, not a
Laurent congruence. The forward/backward tensor uses the true Schur pole. -/
structure FirstH8StartAt (D : Diagram) {n q p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (N : H8NativeRead w) (T : PS) where
  start : PlacedPositiveComponent (chartBeta D) q (q + (p + w))
  bound : q + (p + w + 1) ≤ n + 1
  chi : CohField
  cell : ActualGridCell (l := w + 1) (p := p) (q := q) (S := p + w) bound
    (wholePhysicalCoframeCap (cellProfile D).2 ht) T chi
  gamma : CohField
  chi_eq : chi = cohLetters (p + w) + gamma
  chi_nonzero : chi ≠ 0
  gamma_omits : gamma ∈ centralOtherRaws (p + w)
  numerator_omits : ∀ i j,
    coframeTensor (p + w) cell.forward cell.backward i j ∈ centralOtherRaws (p + w)
  forward_unit : PowerSeries.coeff 0 cell.forward = 1
  backward_unit : PowerSeries.coeff 0 cell.backward = 1
  properSize : ℕ
  rows : Fin properSize ↪ Fin (p + w + 1)
  cols : Fin properSize ↪ Fin (p + w + 1)
  inverse : Matrix (Fin properSize) (Fin properSize) CohField
  raw_mul_inv : (physicalRawMatrix (p + w + 1)).submatrix rows cols * inverse = 1
  inv_mul_raw : inverse * (physicalRawMatrix (p + w + 1)).submatrix rows cols = 1
  proper_cut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (w + 1)
  proper_read : cell.window.proper = embeddedNegativeInverse rows cols inverse
  initial_read :
    let f : Fin (w + 1) → Fin (p + w + 1) :=
      strideWindow (by omega : 0 + (w + 1) ≤ p + w + 1)
    cell.window.proper.submatrix f f = N.initial

/-- The affine shape of the whole coframe at the pole, in the column of the start's own bordered
window: at grid one it is derived from the start itself (`first_full_cell_own_head_affine`); at a
later start it is the side condition on the first grid of the direction. -/
def FirstH8StartAt.Shape {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8StartAt D (q := q) (p := p) ht N T) : Prop :=
  ∀ k ≤ p + w, ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧ e ∈ centralOtherRaws (p + w) ∧
    (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x + B.chi *
      (if h : p ≤ k ∧ k ≤ p + w then B.cell.window.proper ⟨k - p, by omega⟩ ⟨w, by omega⟩
        else 0) + B.chi⁻¹ * e

private theorem h8_start_proper_rows_omit_at {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8StartAt D (q := q) (p := p) ht N T) (hp : 0 < p)
    (i j : Fin (p + w + 1)) (hi : i.val ≤ w) :
    B.cell.window.proper i j ∈ centralOtherRaws (p + w) := by
  rw [B.proper_read]
  exact h8_low_letter_field (show w + 1 ≤ p + w by omega)
    (native_proper_anchor_lower_rows_low B.rows B.cols B.inverse B.raw_mul_inv
      B.inv_mul_raw B.proper_cut i j (Nat.lt_succ_of_le hi))

set_option maxHeartbeats 750000 in
-- Keep the three window dimensions explicit before applying the physical pole theorem.
private theorem h8_start_diagonal_error_at {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8StartAt D (q := q) (p := p) ht N T) (hp : 0 < p) (hwp : w < p)
    (hw : q + (w + 1) ≤ n + 1) (hshape : B.Shape) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 ht
    let A := h8WholeGaugeSeries C
    let f : Fin (w + 1) → Fin (p + w + 1) :=
      strideWindow (by omega : 0 + (w + 1) ≤ p + w + 1)
    let I := normalizedInverse (capSeriesGauge w A) (B.cell.window.proper.submatrix f f)
    let b := I *ᵥ h8SeatLast w
    let Q := C.normalized.submatrix (strideWindow hw) (strideWindow hw)
    ∀ i j : Seat w, centralInfinity (p + w) ((Q - (I - Matrix.vecMulVec (h8SeatZero w)
      ((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PS) * B.cell.backward)))) i j) < 1 := by
  have hL := (terminal_own_coframes_omit_anchor B.cell.forward B.cell.backward B.forward_unit
    B.backward_unit B.numerator_omits).2
  exact actual_start_diagonal_at ht hp hwp B.bound hw B.cell B.gamma
    B.chi_eq B.chi_nonzero B.gamma_omits (h8_start_proper_rows_omit_at B hp) B.numerator_omits hL
    hshape

private theorem h8_start_model_transport {S w : ℕ} (N O : H8NativeRead w) (T : PS)
    (Q I₀ C₀ : HeadMat w)
    (hI : I₀ = normalizedInverse (capSeriesGauge w N.gauge) N.initial)
    (hC : C₀ = powerSeriesToeplitz w T)
    (hInitial : normalizedInverse (capSeriesGauge w N.gauge) N.initial = N.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws S)
    (hErr : ∀ i j : Seat w, centralInfinity S
      ((Q - (I₀ - Matrix.vecMulVec (h8SeatZero w)
        (((I₀ *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* C₀))) i j) < 1) :
    FirstGridHeadCalibration S 1 Q N.zeroModel (h8CommonStart N O T) (h8CommonGap w T) := by
  rw [hI, hC] at hErr
  exact h8_first_start_calibration Q _ N.zeroModel _
    (O.zeroModel *ᵥ h8SeatLast w) hInitial hLow hErr

set_option maxHeartbeats 1100000 in
-- The ambient whole gauge, actual child border, and native width use different dimensions.
/-- Calibrate an actual starting first grid. The pole computation keeps the
whole gauge through the top raw. Its returned short product is shared with
its opposite direction by the actual synchronized product certificate. -/
theorem original_start_h8_calibration_at {D : Diagram} {n q p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hwp : w < p) (hw : q + (w + 1) ≤ n + 1)
    (N O : H8NativeRead w) (T : PS) (B : FirstH8StartAt D (q := q) (p := p) ht N T) (hshape : B.Shape)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hInitial : normalizedInverse (capSeriesGauge w N.gauge) N.initial = N.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws (p + w)) :
    FirstGridHeadCalibration (p + w) (cellStart (chartBeta D) (p + w) q)
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) N.zeroModel (h8CommonStart N O T) (h8CommonGap w T) := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  let A := h8WholeGaugeSeries C
  let S := p + w
  let Q := C.normalized.submatrix (strideWindow hw) (strideWindow hw)
  let Cshort : HeadMat w := powerSeriesToeplitz w T
  have hg : capSeriesGauge w A = capSeriesGauge w N.gauge :=
    h8_cap_gauge_prefix A N.gauge fun k hk => (h8_whole_gauge_series_coeff C k).trans (hGauge k hk)
  have hProd : powerSeriesToeplitz w ((A : PS) * B.cell.backward) = Cshort := by
    apply h8_short_product_of_actual_prefix (R := B.cell.forward)
    · intro k hk
      exact (h8_whole_gauge_series_coeff C k).trans (B.cell.own_prefix k (hk.trans_lt hwp))
    · intro k hk
      exact B.cell.paired_product k (hk.trans_lt hwp)
  have hErr := h8_start_diagonal_error_at B hp hwp hw hshape
  let f : Fin (w + 1) → Fin (S + 1) :=
    strideWindow (by change 0 + (w + 1) ≤ p + w + 1; omega)
  let I₀ := normalizedInverse (capSeriesGauge w A) (B.cell.window.proper.submatrix f f)
  let C₀ : HeadMat w := powerSeriesToeplitz w ((A : PS) * B.cell.backward)
  change ∀ i j : Seat w, centralInfinity S ((Q - (I₀ - Matrix.vecMulVec (h8SeatZero w)
    (((I₀ *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* C₀))) i j) < 1 at hErr
  have hI : I₀ = normalizedInverse (capSeriesGauge w N.gauge) N.initial := by
    have he : B.cell.window.proper.submatrix f f = N.initial := B.initial_read
    unfold I₀
    rw [hg, he]
  have hC : C₀ = powerSeriesToeplitz w T := hProd
  have hCal := h8_start_model_transport N O T Q I₀ C₀ hI hC hInitial hLow hErr
  have hc : cellStart (chartBeta D) S q = 1 := by
    classical
    have hh : PlacedPositiveComponent (chartBeta D) q (q + S) := B.start
    rw [cellStart, ite_eq_left hh]
  change FirstGridHeadCalibration S (cellStart (chartBeta D) S q)
    Q N.zeroModel (h8CommonStart N O T) (h8CommonGap w T)
  rw [hc]
  exact hCal



/-- Transport with the first grid's vector `b₁ ≡ I₀ e_w (mod e₀)`: the difference is a multiple of the
native gap row, absorbed in the `t • V` term of the calibration. -/
private theorem h8_start_model_transport_b {S w : ℕ} (N O : H8NativeRead w) (T : PS)
    (Q I₀ : HeadMat w) (b₁ : Fin (w + 1) → CohField) (μ : CohField) (hμ : μ ∈ centralOtherRaws S)
    (hI : I₀ = normalizedInverse (capSeriesGauge w N.gauge) N.initial)
    (hInitial : normalizedInverse (capSeriesGauge w N.gauge) N.initial = N.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws S)
    (hb₁ : b₁ = I₀ *ᵥ h8SeatLast w + μ • h8SeatZero w)
    (hErr : ∀ i j : Seat w, centralInfinity S
      ((Q - (I₀ - Matrix.vecMulVec (h8SeatZero w)
        ((b₁ ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T))) i j) < 1) :
    FirstGridHeadCalibration S 1 Q N.zeroModel (h8CommonStart N O T) (h8CommonGap w T) := by
  have hv : (h8SeatZero w ∘ Fin.rev) = h8SeatLast w := by
    funext i
    by_cases hi : i = Fin.last w
    · subst i
      simp [h8SeatZero, h8SeatLast]
    · have hn : i.rev ≠ 0 := fun he => hi (Fin.rev_injective (he.trans (Fin.rev_last w).symm))
      simp only [h8SeatZero, h8SeatLast, Function.comp_apply, Pi.single_eq_of_ne hn,
        Pi.single_eq_of_ne hi]
  have hrev : (b₁ ∘ Fin.rev) = ((I₀ *ᵥ h8SeatLast w) ∘ Fin.rev) + μ • h8SeatLast w := by
    funext i
    rw [hb₁, ← hv]
    simp
  have hrow : Matrix.vecMulVec (h8SeatZero w) ((b₁ ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T) =
      Matrix.vecMulVec (h8SeatZero w) (((I₀ *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T) + μ • h8CommonGap w T := by
    rw [hrev, Matrix.add_vecMul, Matrix.smul_vecMul]
    have hgap : h8CommonGap w T =
        Matrix.vecMulVec (h8SeatZero w) (h8SeatLast w ᵥ* powerSeriesToeplitz w T) := rfl
    rw [hgap]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_add, mul_left_comm]
  have hErr' : ∀ i j : Seat w, centralInfinity S
      (((Q + μ • h8CommonGap w T) - (I₀ - Matrix.vecMulVec (h8SeatZero w)
        (((I₀ *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T))) i j) < 1 := by
    intro i j
    have h := hErr i j
    have e : (Q + μ • h8CommonGap w T) - (I₀ - Matrix.vecMulVec (h8SeatZero w)
        (((I₀ *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)) =
        Q - (I₀ - Matrix.vecMulVec (h8SeatZero w) ((b₁ ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)) := by
      rw [hrow]
      abel
    rw [e]
    exact h
  obtain ⟨t, ht, hCal⟩ := h8_start_model_transport N O T (Q + μ • h8CommonGap w T) I₀
    (powerSeriesToeplitz w T) hI rfl hInitial hLow hErr'
  refine ⟨t - μ, (centralOtherRaws S).sub_mem ht hμ, fun i j => ?_⟩
  have h := hCal i j
  have e : ((Q + μ • h8CommonGap w T) - (N.zeroModel + ((1 : ℕ) : CohField) • h8CommonStart N O T +
      t • h8CommonGap w T)) = Q - (N.zeroModel + ((1 : ℕ) : CohField) • h8CommonStart N O T +
      (t - μ) • h8CommonGap w T) := by
    rw [sub_smul]
    abel
  rw [e] at h
  exact h


/-- The gauge column `G b₁` of the first grid's vector omits `h_S`. -/
def FirstH8StartAt.ColumnOmits {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (_B : FirstH8StartAt D (q := q) (p := p) ht N T) (b₁ : Fin (w + 1) → CohField) : Prop :=
  ∀ i, ((capSeriesGauge w (h8WholeGaugeSeries (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b₁) i ∈ centralOtherRaws (p + w)

/-- The affine shape of the whole coframe in the column `G b₁` of the first grid's vector. -/
def FirstH8StartAt.ShapeAt {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8StartAt D (q := q) (p := p) ht N T) (b₁ : Fin (w + 1) → CohField) : Prop :=
  ∀ k ≤ p + w, ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧ e ∈ centralOtherRaws (p + w) ∧
    (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x + B.chi *
      (if h : p ≤ k ∧ k ≤ p + w then
        ((capSeriesGauge w (h8WholeGaugeSeries (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
          Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b₁) ⟨k - p, by omega⟩ else 0) +
      B.chi⁻¹ * e

/-- The gauge of the whole through `w` is the window of the whole gauge at any offset. -/
theorem h8_whole_gauge_window {n q w : ℕ} (hw : q + (w + 1) ≤ n + 1) (C : PhysicalCoframeCap n) :
    (capSeriesGauge w (h8WholeGaugeSeries C) : HeadMat w) =
      (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
        (strideWindow hw) (strideWindow hw) :=
  h8_original_head_gauge hw C _ (fun k _ => (h8_whole_gauge_series_coeff C k).symm)

/-- **The calibration of a start at `q` with the first grid's vector.**  The whole-coframe shape and
the e₀-row correction use the vector `b₁` of the first grid of the direction, which the paper
identifies with the native one modulo `e₀`: `b₁ = I e_w + μ e₀`, `μ` omitting `h_S`. -/
theorem original_start_h8_calibration_at_first {D : Diagram} {n q p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hwp : w < p) (hw : q + (w + 1) ≤ n + 1)
    (N O : H8NativeRead w) (T : PS) (B : FirstH8StartAt D (q := q) (p := p) ht N T)
    (b₁ : Fin (w + 1) → CohField) (μ : CohField) (hμ : μ ∈ centralOtherRaws (p + w))
    (hb₁ : b₁ = normalizedInverse (capSeriesGauge w N.gauge) N.initial *ᵥ h8SeatLast w +
      μ • h8SeatZero w)
    (hbK : B.ColumnOmits b₁) (hshape : B.ShapeAt b₁)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hInitial : normalizedInverse (capSeriesGauge w N.gauge) N.initial = N.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws (p + w)) :
    FirstGridHeadCalibration (p + w) (cellStart (chartBeta D) (p + w) q)
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) N.zeroModel (h8CommonStart N O T) (h8CommonGap w T) := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  let A := h8WholeGaugeSeries C
  let S := p + w
  let Q := C.normalized.submatrix (strideWindow hw) (strideWindow hw)
  have hg : capSeriesGauge w A = capSeriesGauge w N.gauge :=
    h8_cap_gauge_prefix A N.gauge fun k hk => (h8_whole_gauge_series_coeff C k).trans (hGauge k hk)
  have hProd : powerSeriesToeplitz w ((A : PS) * B.cell.backward) = powerSeriesToeplitz w T := by
    apply h8_short_product_of_actual_prefix (R := B.cell.forward)
    · intro k hk
      exact (h8_whole_gauge_series_coeff C k).trans (B.cell.own_prefix k (hk.trans_lt hwp))
    · intro k hk
      exact B.cell.paired_product k (hk.trans_lt hwp)
  have hL := (terminal_own_coframes_omit_anchor B.cell.forward B.cell.backward B.forward_unit
    B.backward_unit B.numerator_omits).2
  have hErr := actual_start_diagonal_at_b ht hp hwp B.bound hw B.cell B.gamma
    B.chi_eq B.chi_nonzero B.gamma_omits (h8_start_proper_rows_omit_at B hp) B.numerator_omits hL
    b₁ hbK hshape
  let f : Fin (w + 1) → Fin (S + 1) :=
    strideWindow (by change 0 + (w + 1) ≤ p + w + 1; omega)
  let I₀ := normalizedInverse (capSeriesGauge w A) (B.cell.window.proper.submatrix f f)
  change ∀ i j : Seat w, centralInfinity S ((Q - (I₀ - Matrix.vecMulVec (h8SeatZero w)
    ((b₁ ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PS) * B.cell.backward)))) i j) < 1 at hErr
  have hI : I₀ = normalizedInverse (capSeriesGauge w N.gauge) N.initial := by
    have he : B.cell.window.proper.submatrix f f = N.initial := B.initial_read
    unfold I₀
    rw [hg, he]
  rw [hProd] at hErr
  have hCal := h8_start_model_transport_b N O T Q I₀ b₁ μ hμ hI hInitial hLow
    (by rw [hI]; exact hb₁) hErr
  have hc : cellStart (chartBeta D) S q = 1 := by
    classical
    have hh : PlacedPositiveComponent (chartBeta D) q (q + S) := B.start
    rw [cellStart, ite_eq_left hh]
  change FirstGridHeadCalibration S (cellStart (chartBeta D) S q)
    Q N.zeroModel (h8CommonStart N O T) (h8CommonGap w T)
  rw [hc]
  exact hCal


private theorem h8_vecMulVec_mulVec_last {w : ℕ} (u r : Fin (w + 1) → CohField) :
    Matrix.vecMulVec u r *ᵥ h8SeatLast w = r (Fin.last w) • u := by
  funext i
  simp [h8SeatLast, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]

/-- **The first grid's vector is the native column modulo `e₀`.**  For a first grid that is free with
native bit `bit`, `b₁ = L_bit e_w`; the start's own initial column differs from it by a multiple of
`e₀` omitting `h_S`: the native initial law moves `L_0 e_w` by the last entry of the row it subtracts,
and the bit-one table adds `c_L` times the native gap column. -/
theorem h8_first_vector_of_native {S w : ℕ} (L R : H8NativeRead w) (T : PS) (cL cR : CohField)
    (hN : H8NativePairLaws S L R T cL cR)
    (hInitial : normalizedInverse (capSeriesGauge w L.gauge) L.initial = L.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws S) (bit : Bool) :
    ∃ μ : CohField, μ ∈ centralOtherRaws S ∧
      (if bit then L.oneModel else L.zeroModel) *ᵥ h8SeatLast w =
        normalizedInverse (capSeriesGauge w L.gauge) L.initial *ᵥ h8SeatLast w +
          μ • h8SeatZero w := by
  have hI : normalizedInverse (capSeriesGauge w L.gauge) L.initial *ᵥ h8SeatLast w =
      L.zeroModel *ᵥ h8SeatLast w - (((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T) (Fin.last w) • h8SeatZero w := by
    rw [hInitial, Matrix.sub_mulVec, h8_vecMulVec_mulVec_last]
  have hgap : h8CommonGap w T *ᵥ h8SeatLast w =
      (h8SeatLast w ᵥ* powerSeriesToeplitz w T) (Fin.last w) • h8SeatZero w := by
    have hg : h8CommonGap w T =
        Matrix.vecMulVec (h8SeatZero w) (h8SeatLast w ᵥ* powerSeriesToeplitz w T) := rfl
    rw [hg]
    funext i
    simp [h8SeatLast, h8SeatZero, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  have hgapK : (h8SeatLast w ᵥ* powerSeriesToeplitz w T) (Fin.last w) ∈ centralOtherRaws S := by
    have := hN.gap_omits 0 (Fin.last w)
    have hg : h8CommonGap w T 0 (Fin.last w) =
        (h8SeatLast w ᵥ* powerSeriesToeplitz w T) (Fin.last w) := by
      change (Pi.single (0 : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) 0 *
        (h8SeatLast w ᵥ* powerSeriesToeplitz w T) (Fin.last w) = _
      simp
    rwa [hg] at this
  cases bit
  · refine ⟨(((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T) (Fin.last w),
      hLow, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [hI]
    abel
  · refine ⟨(((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T) (Fin.last w) +
      cL * (h8SeatLast w ᵥ* powerSeriesToeplitz w T) (Fin.last w),
      (centralOtherRaws S).add_mem hLow ((centralOtherRaws S).mul_mem hN.left_scalar_omits hgapK),
      ?_⟩
    have h1 : L.oneModel = L.zeroModel + cL • h8CommonGap w T := by
      rw [← hN.left_gap]; abel
    simp only [ite_true]
    rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, hgap, hI, add_smul, smul_smul]
    abel


/-- **The shape from the first free grid's coframe shift.**  The paper (`subsec:terminal-high-blocks-h4`):
``When grid 1 is free, the exact first-head spectrum states \(P_L-P_T=a_L\operatorname{rev}_w(L_{\rm own})\)
… Since their coefficients below \(p\) agree, through degree \(S\) one has \(\mathcal A-R=z^p\chi a_L\).''
With `a_L = G b₁` (`b₁ = G⁻¹ P_L e_w`) this is the hypothesis `hshift`, and the affine shape of the
whole coframe follows with `x = R_k` (the own forward coefficients omit `h_S`) and `e = 0`. -/
theorem FirstH8StartAt.shape_of_free_shift {D : Diagram} {n q p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8StartAt D (q := q) (p := p) ht N T) (b₁ : Fin (w + 1) → CohField)
    (hshift : ∀ k ≤ p + w,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
        PowerSeries.coeff k B.cell.forward + B.chi *
          (if h : p ≤ k ∧ k ≤ p + w then
            ((capSeriesGauge w (h8WholeGaugeSeries (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
              Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b₁) ⟨k - p, by omega⟩ else 0)) :
    ∀ k ≤ p + w, ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧
      e ∈ centralOtherRaws (p + w) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x + B.chi *
        (if h : p ≤ k ∧ k ≤ p + w then
          ((capSeriesGauge w (h8WholeGaugeSeries (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
            Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b₁) ⟨k - p, by omega⟩ else 0) +
        B.chi⁻¹ * e := by
  have hF := (terminal_own_coframes_omit_anchor B.cell.forward B.cell.backward B.forward_unit
    B.backward_unit B.numerator_omits).1
  intro k hk
  exact ⟨PowerSeries.coeff k B.cell.forward, 0, hF k hk, Subfield.zero_mem _, by
    rw [hshift k hk]; ring⟩

/-- A grid-one start is a start at `q = p`. -/
def FirstH8Start.toAt {D : Diagram} {n p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8Start D (p := p) ht N T) : FirstH8StartAt D (q := p) (p := p) ht N T :=
  { B with }

/-- **The shape is proved at grid one**, from the start's own child: the whole-coframe coefficients
below `p` are low letters (`whole_central_initial_coefficients_low`) and those from `p` on are the
child's own head (`first_full_cell_own_head_affine`).  At a later start it is the side condition on
the first grid of the direction. -/
theorem FirstH8Start.shape {D : Diagram} {n p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8Start D (p := p) ht N T) (hp : 0 < p) : B.toAt.Shape := by
  obtain ⟨_, _, _, _, _, ha, hb, _⟩ := B.start
  have hb' : HasPhysicalSquareCutBefore D (p + (p + w + 1)) := by
    change HasPhysicalSquareCutBefore D (p + (p + w) + 1) at hb
    simpa only [Nat.add_assoc] using hb
  have hl := whole_central_initial_coefficients_low ht ha
  have hL := (terminal_own_coframes_omit_anchor B.cell.forward B.cell.backward B.forward_unit
    B.backward_unit B.numerator_omits)
  intro k hk
  by_cases hkp : k < p
  · refine ⟨(wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k, 0, ?_,
      Subfield.zero_mem _, ?_⟩
    · apply Subfield.closure_mono _ (hl k hkp)
      rintro _ ⟨l, hl', rfl⟩
      exact ⟨l, ne_of_lt ((show l < p from hl').trans_le (Nat.le_add_right p w)), rfl⟩
    · simp [Nat.not_le_of_lt hkp]
  · have hko : k - p ≤ w := by omega
    obtain ⟨x, e, hx, he, hs⟩ := first_full_cell_own_head_affine ht hp B.bound ha hb' B.cell.window
      B.gamma B.chi_eq B.chi_nonzero B.gamma_omits (h8_start_proper_rows_omit_at B.toAt hp)
      B.numerator_omits (k - p) hko
    have hkn : p + (k - p) = k := by omega
    rw [hkn] at hs
    have hk' : p ≤ k ∧ k ≤ p + w := ⟨Nat.le_of_not_gt hkp, hk⟩
    exact ⟨x, e, hx, he, by rw [dite_eq_left hk']; exact hs⟩

end

end SkewRestorationBash
