/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellNativeH8
import SkewRestorationBash.CentralNativeDiagonals
import SkewRestorationBash.UniformSharedHeads

/-!
# Original first-grid H8 assembly

Use the actual free flags or the actual bordered start in each directed
reading. The long pole uses the whole moving gauge; only its earned short
model is rewritten in the common native product gauge. The output is the
literal first free head, not the restoration of the complete chart.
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

/-- The native tables in one directed reading. The initial proper matrix
is raw, and the two free tables keep their physical row and column lists. -/
structure H8NativeRead (w : ℕ) where
  gauge : PSˣ
  initial : HeadMat w
  zero : OrdinaryGapBoard (physicalRawMatrix (w + 1))
  one : OrdinaryGapBoard (physicalRawMatrix (w + 1))

/-- The normalized native zero table in its actual directed low gauge. -/
def H8NativeRead.zeroModel {w : ℕ} (D : H8NativeRead w) : HeadMat w :=
  normalizedInverse (capSeriesGauge w D.gauge) D.zero.physicalInverse

/-- The normalized native one table in the same directed low gauge. -/
def H8NativeRead.oneModel {w : ℕ} (D : H8NativeRead w) : HeadMat w :=
  normalizedInverse (capSeriesGauge w D.gauge) D.one.physicalInverse

/-- The complete common short starting correction; interchanging the two
native directions does not change it. -/
def h8CommonStart {w : ℕ} (L R : H8NativeRead w) (T : PS) : HeadMat w :=
  -Matrix.vecMulVec (h8SeatZero w)
    (((L.zeroModel *ᵥ h8SeatLast w + R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
      powerSeriesToeplitz w T)

/-- The normalized native gap generator, with its full terminal input. -/
def h8CommonGap (w : ℕ) (T : PS) : HeadMat w :=
  Matrix.vecMulVec (h8SeatZero w) (h8SeatLast w ᵥ* powerSeriesToeplitz w T)

private theorem h8_common_start_swap {w : ℕ} (L R : H8NativeRead w) (T : PS) :
    h8CommonStart L R T = h8CommonStart R L T := by
  unfold h8CommonStart
  rw [add_comm (L.zeroModel *ᵥ h8SeatLast w) (R.zeroModel *ᵥ h8SeatLast w)]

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

/-- Restrict the genuine whole gauge using only its common degree-`w`
prefix. This identifies the entire finite unit, including its inverse, not
merely one column of the gauge. -/
theorem h8_original_head_gauge {n q w : ℕ} (hw : q + (w + 1) ≤ n + 1)
    (C : PhysicalCoframeCap n) (g : PSˣ)
    (h : ∀ k ≤ w, C.coefficients k = PowerSeries.coeff k (g : PS)) :
    (capSeriesGauge w g : HeadMat w) =
      (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).submatrix
        (strideWindow hw) (strideWindow hw) := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PS)) (w + 1) i j =
    Shields.toeplitzLower C.coefficients (n + 1) (strideWindow hw i) (strideWindow hw j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  change _ = (if q + j.val ≤ q + i.val then C.coefficients (q + i.val - (q + j.val)) else 0)
  by_cases hj : j.val ≤ i.val
  · rw [ite_eq_left hj, ite_eq_left (Nat.add_le_add_left hj q),
      show q + i.val - (q + j.val) = i.val - j.val by omega]
    exact (h _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))).symm
  · rw [ite_eq_right hj, ite_eq_right (show ¬ q + j.val ≤ q + i.val by omega)]

private theorem h8_low_letter_field {p S : ℕ} (h : p ≤ S) {a : CohField}
    (ha : a ∈ letterField p) : a ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ ha
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, ne_of_lt (lt_of_lt_of_le hk h), rfl⟩

/-- The actual bordered first start and its complete proper weak square.
The initial submatrix equality is the literal placement input, not a
Laurent congruence. The forward/backward tensor uses the true Schur pole. -/
structure FirstH8Start (D : Diagram) {n p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (N : H8NativeRead w) (T : PS) where
  start : PlacedPositiveComponent (chartBeta D) p (p + (p + w))
  bound : p + (p + w + 1) ≤ n + 1
  chi : CohField
  cell : ActualGridCell (l := w + 1) (p := p) bound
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

private theorem h8_start_proper_rows_omit {D : Diagram} {n p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8Start D (p := p) ht N T) (hp : 0 < p)
    (i j : Fin (p + w + 1)) (hi : i.val ≤ w) :
    B.cell.window.proper i j ∈ centralOtherRaws (p + w) := by
  rw [B.proper_read]
  exact h8_low_letter_field (show w + 1 ≤ p + w by omega)
    (native_proper_anchor_lower_rows_low B.rows B.cols B.inverse B.raw_mul_inv
      B.inv_mul_raw B.proper_cut i j (Nat.lt_succ_of_le hi))

set_option maxHeartbeats 750000 in
-- Keep the three window dimensions explicit before applying the physical pole theorem.
private theorem h8_start_diagonal_error {D : Diagram} {n p w : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w} {T : PS}
    (B : FirstH8Start D (p := p) ht N T) (hp : 0 < p) (hwp : w < p)
    (hw : p + (w + 1) ≤ n + 1) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 ht
    let A := h8WholeGaugeSeries C
    let f : Fin (w + 1) → Fin (p + w + 1) :=
      strideWindow (by omega : 0 + (w + 1) ≤ p + w + 1)
    let I := normalizedInverse (capSeriesGauge w A) (B.cell.window.proper.submatrix f f)
    let b := I *ᵥ h8SeatLast w
    let Q := C.normalized.submatrix (strideWindow hw) (strideWindow hw)
    ∀ i j : Seat w, centralInfinity (p + w) ((Q - (I - Matrix.vecMulVec (h8SeatZero w)
      ((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w ((A : PS) * B.cell.backward)))) i j) < 1 := by
  have hStart := B.start
  obtain ⟨_, _, _, _, _, ha, hb, _⟩ := hStart
  have ha' : HasPhysicalSquareCutBefore D p := ha
  have hb' : HasPhysicalSquareCutBefore D (p + (p + w + 1)) := by
    change HasPhysicalSquareCutBefore D (p + (p + w) + 1) at hb
    simpa only [Nat.add_assoc] using hb
  have hL := (terminal_own_coframes_omit_anchor B.cell.forward B.cell.backward B.forward_unit
    B.backward_unit B.numerator_omits).2
  exact actual_first_full_start_diagonal ht hp hwp B.bound hw ha' hb' B.cell B.gamma
    B.chi_eq B.chi_nonzero B.gamma_omits (h8_start_proper_rows_omit B hp) B.numerator_omits hL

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
theorem original_first_start_h8_calibration {D : Diagram} {n p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hwp : w < p) (hw : p + (w + 1) ≤ n + 1)
    (N O : H8NativeRead w) (T : PS) (B : FirstH8Start D (p := p) ht N T)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hInitial : normalizedInverse (capSeriesGauge w N.gauge) N.initial = N.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws (p + w)) :
    FirstGridHeadCalibration (p + w) (cellStart (chartBeta D) (p + w) p)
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
  have hErr := h8_start_diagonal_error B hp hwp hw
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
  have hc : cellStart (chartBeta D) S p = 1 := by
    classical
    have hh : PlacedPositiveComponent (chartBeta D) p (p + S) := B.start
    rw [cellStart, ite_eq_left hh]
  change FirstGridHeadCalibration S (cellStart (chartBeta D) S p)
    Q N.zeroModel (h8CommonStart N O T) (h8CommonGap w T)
  rw [hc]
  exact hCal

/-- Equality of the closed words of the selected literal native free table
and the original grid in this directed parent. The Boolean selects the
native table, not an independently chosen local gauge. -/
def H8FirstNativeWords (D : Diagram) (p : ℕ) {w : ℕ} (N : H8NativeRead w) : Prop :=
  ∃ bit : Bool, let W := if bit then N.one else N.zero
    ∀ i : Seat w, (i ∈ W.rows ↔ Xw D (p + i.val : ℕ) = 1) ∧
      (i ∈ W.cols ↔ Yw D (p + i.val : ℕ) = 1)

private theorem h8_first_zero_origin_window {n p w : ℕ}
    (ha : 0 + p + (w + 1) ≤ n + 1) (hb : p + (w + 1) ≤ n + 1) :
    strideWindow ha = strideWindow hb := by
  funext i
  apply Fin.ext
  change 0 + p + i.val = p + i.val
  rw [Nat.zero_add]

private theorem h8_first_free_count_zero {D : Diagram} {p S : ℕ}
    (h : IsFreeGridHead D 0 p S) : cellStart (chartBeta D) S p = 0 := by
  classical
  have hn : ¬ PlacedPositiveComponent (chartBeta D) p (p + S) := by
    simpa only [Nat.zero_add] using h.2
  simp [cellStart, hn]

set_option maxHeartbeats 850000 in
-- The complete native flags are transferred to the dependent original square witness.
/-- Calibrate a free first grid from its closed native word. The two cuts
are actual, and the flag bridge identifies the whole weak table before the
native coefficient is used. -/
theorem original_first_free_h8_calibration {D : Diagram} {n p w : ℕ}
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hw : p + (w + 1) ≤ n + 1)
    (N O : H8NativeRead w) (T : PS) (c : CohField) (hc : c ∈ centralOtherRaws (p + w))
    (hgap : N.oneModel - N.zeroModel = c • h8CommonGap w T)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hf : IsFreeGridHead D 0 p (p + w))
    (h₀ : GridBoundaryReturn D 0 (p + w) p)
    (h₁ : GridBoundaryReturn D p (p + w) (w + 1))
    (hWords : H8FirstNativeWords D p N) :
    FirstGridHeadCalibration (p + w) (cellStart (chartBeta D) (p + w) p)
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) N.zeroModel
      (h8CommonStart N O T) (h8CommonGap w T) := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  let G := capSeriesGauge w N.gauge
  have hw₀ : 0 + p + (w + 1) ≤ n + 1 := by simpa only [Nat.zero_add] using hw
  have h₁' : GridBoundaryReturn D (0 + p) (p + w) (w + 1) := by
    simpa only [Nat.zero_add] using h₁
  obtain ⟨ha, hb, W, U, hrows, hcols, hGauge', hQ⟩ :=
    original_free_head_weak_board ht hw₀ hf h₀ h₁'
  have he := h8_first_zero_origin_window hw₀ hw
  rw [he] at hGauge' hQ
  have hU : U = G := by
    apply Units.ext
    exact hGauge'.trans (h8_original_head_gauge hw C N.gauge hGauge).symm
  rw [hU] at hQ
  obtain ⟨bit, hwNative⟩ := hWords
  let V := if bit then N.one else N.zero
  have hcutWord := original_head_cut_flags_closed_words hD ht
    (show 0 < 0 + p by simpa only [Nat.zero_add] using hp) hw₀ ha hb
  have hCut (i : Seat w) : (i ∈ W.rows ↔ Xw D (p + i.val : ℕ) = 1) ∧
      (i ∈ W.cols ↔ Yw D (p + i.val : ℕ) = 1) := by
    have h := hcutWord i
    rw [hrows, hcols]
    simpa only [Nat.zero_add] using h
  have hVrows : W.rows = V.rows :=
    Finset.ext (fun i => (hCut i).1.trans ((hwNative i).1.symm))
  have hVcols : W.cols = V.cols :=
    Finset.ext (fun i => (hCut i).2.trans ((hwNative i).2.symm))
  have hFlags : (W.rows = N.zero.rows ∧ W.cols = N.zero.cols) ∨
      (W.rows = N.one.rows ∧ W.cols = N.one.cols) := by
    cases bit
    · exact Or.inl ⟨hVrows, hVcols⟩
    · exact Or.inr ⟨hVrows, hVcols⟩
  have h := first_source_native_calibration N.zero N.one W G (h8CommonStart N O T)
    (h8CommonGap w T) c hc hgap hFlags
  rw [h8_first_free_count_zero hf, hQ]
  exact h

/-- Actual first-grid entrances, before taking the Laurent part. A first
grid cannot be the end of a preceding high component. The free source
case requires its literal closed words, and the start case requires its
original bordered cell. -/
inductive H8FirstReadAt (D : Diagram) {n p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N : H8NativeRead w) (T : PS) : Prop
  | free (h : IsFreeGridHead D 0 p (p + w))
      (h₀ : GridBoundaryReturn D 0 (p + w) p)
      (h₁ : GridBoundaryReturn D p (p + w) (w + 1))
      (words : H8FirstNativeWords D p N)
  | start (cell : FirstH8Start D (p := p) ht N T)

/-- Consume either actual first-grid entrance. The equality of the native
initial block is not used to calibrate a free read. -/
theorem H8FirstReadAt.calibration {D : Diagram} {n p w : ℕ}
    (hD : IsConnectedSkew D) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hwp : w < p) (hw : p + (w + 1) ≤ n + 1)
    (N O : H8NativeRead w) (T : PS) (c : CohField) (hc : c ∈ centralOtherRaws (p + w))
    (hgap : N.oneModel - N.zeroModel = c • h8CommonGap w T)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PS))
    (hInitial : normalizedInverse (capSeriesGauge w N.gauge) N.initial = N.zeroModel -
      Matrix.vecMulVec (h8SeatZero w) (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
        powerSeriesToeplitz w T))
    (hLow : (((O.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
      (Fin.last w) ∈ centralOtherRaws (p + w))
    (read : H8FirstReadAt D (p := p) ht N T) :
    FirstGridHeadCalibration (p + w) (cellStart (chartBeta D) (p + w) p)
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw)) N.zeroModel (h8CommonStart N O T) (h8CommonGap w T) := by
  cases read with
  | free h h₀ h₁ words =>
    exact original_first_free_h8_calibration hD ht hp hw N O T c hc hgap hGauge h h₀ h₁ words
  | start cell =>
    exact original_first_start_h8_calibration ht hp hwp hw N O T cell hGauge hInitial hLow

/-- The oriented admitted child and a genuine parent cut compare the actual
short coframes. Whole equality alone does not supply this receipt. -/
theorem h8_original_gauge_prefix_of_shared_admission
    {D E Z : Diagram} {n p w : ℕ} (hD : IsConnectedSkew D)
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hwp : w < p) (hw : w ≤ n) (hCut : HasPhysicalSquareCutBefore D p)
    (hShared : ∀ k ≤ w, (cellPhysicalCoframe E).coeff k = (cellPhysicalCoframe Z).coeff k)
    (hSync : ∀ k < p, (cellPhysicalCoframe Z).coeff k = (cellCoframeBeforeCut D p).coeff k)
    (g : PSˣ) (hg : capSeriesGauge w g = markedHeadGauge E w) :
    ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (g : PS) := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P ht
  have hDZ (k : ℕ) (hk : k ≤ w) :
      (cellPhysicalCoframe Z).coeff k = (cellPhysicalCoframe D).coeff k := by
    have h := physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected P) hCut
      (hk.trans_lt hwp)
    exact (hSync k (hk.trans_lt hwp)).trans h.symm
  have hN : capSeriesGauge w g = markedHeadGauge D w :=
    hg.trans ((marked_head_gauge_eq hShared).trans (marked_head_gauge_eq hDZ))
  have hM : (capSeriesGauge w g : HeadMat w) =
      Shields.toeplitzLower (wholeCreationCoefficients P ht) (w + 1) := by
    rw [hN]
    exact marked_head_gauge_eq_creation hD ht hw
  intro k hk
  let j : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le (hk.trans hw)⟩
  let i : Seat w := ⟨k, Nat.lt_succ_of_le hk⟩
  have hco := congrFun (retained_coefficients_eq_creation P ht) j.val
  rw [truncated_coefficient_fin] at hco
  change (Shields.toeplitzLower C.coefficients (n + 1) *ᵥ Pi.single 0 1) j = _ at hco
  rw [toeplitz_lower_mulVec_first] at hco
  have he := congrArg (fun A : HeadMat w => A i 0) hM
  change Shields.toeplitzLower (fun l => PowerSeries.coeff l (g : PS)) (w + 1) i 0 =
    Shields.toeplitzLower (wholeCreationCoefficients P ht) (w + 1) i 0 at he
  simp only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero] at he
  exact hco.trans he.symm

/-- A first-grid read has a true square cut before the grid. A full start
uses its own exterior cut, never a cut through its bordered matrix. -/
theorem H8FirstReadAt.first_cut {D : Diagram} {n p w : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (N : H8NativeRead w) (T : PS) (read : H8FirstReadAt D (p := p) ht N T) :
    HasPhysicalSquareCutBefore D p := by
  cases read with
  | free h h₀ h₁ _ =>
    have h₁' : GridBoundaryReturn D (0 + p) (p + w) (w + 1) := by
      simpa only [Nat.zero_add] using h₁
    simpa only [Nat.zero_add] using (free_head_both_true_cuts h h₀ h₁').1
  | start cell =>
    obtain ⟨_, _, _, _, _, h, _, _⟩ := cell.start
    exact h

/-- Both native choices are the port compiler's literal local tables. At
grid one the actual free bit is shared by the two coarse words. -/
theorem h8_first_native_words_of_compiler
    {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ} (hPhase : ω.IsPhases s t)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    (hBit : Xw D 1 = Yw D 1) (N : H8NativeRead ω.width)
    (hTable : ∀ bit : Bool, let W := if bit then N.one else N.zero
      ∀ i : Seat ω.width,
        (i ∈ W.rows ↔ nativeGridRowWord ω s t i.val bit.toNat bit.toNat = 1) ∧
        (i ∈ W.cols ↔ nativeGridColWord ω s t i.val bit.toNat bit.toNat = 1)) :
    H8FirstNativeWords (ω.compose D) ω.period.toNat N := by
  have hspan : (1 : ℤ) ≤ span D := by exact_mod_cast (span_pos hD)
  have hExact (i : Seat ω.width) :
      Xw (ω.compose D) (ω.period.toNat + i.val : ℕ) =
        nativeGridRowWord ω s t i.val (Xw D 1) (Yw D 1) ∧
      Yw (ω.compose D) (ω.period.toNat + i.val : ℕ) =
        nativeGridColWord ω s t i.val (Xw D 1) (Yw D 1) := by
    have hwi : (i.val : ℤ) ≤ ω.widthZ := by
      change (i.val : ℤ) ≤ (ω.width : ℤ)
      exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have h := native_grid_all_closed_words hω hPhase hp hD
      (j := 1) (x := i.val) (by decide) hspan (by omega) hwi
    simpa only [one_mul, Nat.cast_add, Int.toNat_of_nonneg hω.1.period_pos.le] using h
  have hNative (bit : Bool) (hX : Xw D 1 = (bit.toNat : ℤ)) :
      let W := if bit then N.one else N.zero
      ∀ i : Seat ω.width,
        (i ∈ W.rows ↔ Xw (ω.compose D) (ω.period.toNat + i.val : ℕ) = 1) ∧
        (i ∈ W.cols ↔ Yw (ω.compose D) (ω.period.toNat + i.val : ℕ) = 1) := by
    dsimp only
    intro i
    have hY := hBit.symm.trans hX
    have h := hExact i
    rw [hX, hY] at h
    rw [h.1, h.2]
    exact hTable bit i
  rcases Xw_bit hD (by decide : (0 : ℤ) ≤ 1) hspan with hz | ho
  · exact ⟨false, hNative false hz⟩
  · exact ⟨true, hNative true ho⟩

/-- Native matrix inputs to H8 in both directions, before ambient
projection. The initial identities and both gap identities have their
literal terminal and reflected producers in `PureCellNativeH8`. -/
structure H8NativePairLaws (S : ℕ) {w : ℕ} (L R : H8NativeRead w) (T : PS)
    (cL cR : CohField) : Prop where
  left_gap : L.oneModel - L.zeroModel = cL • h8CommonGap w T
  right_gap : R.oneModel - R.zeroModel = cR • h8CommonGap w T
  left_scalar_omits : cL ∈ centralOtherRaws S
  right_scalar_omits : cR ∈ centralOtherRaws S
  zero_omits : ∀ i j, L.zeroModel i j ∈ centralOtherRaws S
  gap_omits : ∀ i j, h8CommonGap w T i j ∈ centralOtherRaws S
  left_initial : normalizedInverse (capSeriesGauge w L.gauge) L.initial = L.zeroModel -
    Matrix.vecMulVec (h8SeatZero w) (((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
      powerSeriesToeplitz w T)
  right_initial : normalizedInverse (capSeriesGauge w R.gauge) R.initial = R.zeroModel -
    Matrix.vecMulVec (h8SeatZero w) (((L.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ*
      powerSeriesToeplitz w T)
  left_drive_omits : (((L.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
    (Fin.last w) ∈ centralOtherRaws S
  right_drive_omits : (((R.zeroModel *ᵥ h8SeatLast w) ∘ Fin.rev) ᵥ* powerSeriesToeplitz w T)
    (Fin.last w) ∈ centralOtherRaws S

/-- Synchronization at the four genuine initial cuts. The source uses its
own child and the mate uses its admitted child through `p-1`; the two
children need only share their shorter head prefixes. -/
structure H8PairedCapSynchronization (F H E Z : Diagram) (p : ℕ) : Prop where
  source : ∀ k < p, (cellPhysicalCoframe E).coeff k = (cellCoframeBeforeCut F p).coeff k
  source_turn : ∀ k < p,
    (cellPhysicalCoframe (rotate E)).coeff k = (cellCoframeBeforeCut (rotate F) p).coeff k
  mate : ∀ k < p, (cellPhysicalCoframe Z).coeff k = (cellCoframeBeforeCut H p).coeff k
  mate_turn : ∀ k < p,
    (cellPhysicalCoframe (rotate Z)).coeff k = (cellCoframeBeforeCut (rotate H) p).coeff k

set_option maxHeartbeats 1300000 in
-- The actual source, its turn, and the actual reflected start have distinct dependent borders.
/-- Original singly-free return at grid one. Both source calibrations
and the mate's opposite starting calibration are constructed here,
using the shared admitted head and the same unchanged ambient pair.
The conclusion returns both literal local flag sets of the free head. -/
theorem original_first_single_free_h8_assembly {F H E Z : Diagram} {n p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hp : 0 < p) (hwp : w < p) (hw : p + (w + 1) ≤ n + 1)
    (htF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htFr : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hf : IsFreeGridHead H 0 p (p + w))
    (h₀ : GridBoundaryReturn H 0 (p + w) p) (h₁ : GridBoundaryReturn H p (p + w) (w + 1))
    (hCount : cellStart (chartBeta H) (p + w) p + cellStart (chartBeta (rotate H)) (p + w) p =
      cellStart (chartBeta F) (p + w) p + cellStart (chartBeta (rotate F)) (p + w) p)
    (L R : H8NativeRead w) (T : PS) (cL cR : CohField) (hc : cL ≠ 0)
    (hNative : H8NativePairLaws (p + w) L R T cL cR)
    (hGaugeL : capSeriesGauge w L.gauge = markedHeadGauge E w)
    (hGaugeR : capSeriesGauge w R.gauge = markedHeadGauge (rotate E) w)
    (hShared : ∀ k ≤ w, (cellPhysicalCoframe E).coeff k = (cellPhysicalCoframe Z).coeff k ∧
      (cellPhysicalCoframe (rotate E)).coeff k = (cellPhysicalCoframe (rotate Z)).coeff k)
    (hSync : H8PairedCapSynchronization F H E Z p)
    (f : H8FirstReadAt F (p := p) htF L T) (fr : H8FirstReadAt (rotate F) (p := p) htFr R T)
    (hr : FirstH8Start (rotate H) (p := p) htHr R T) :
    let rows := wholeProperRows (cellProfile H).2 htH
    let cols := wholeProperCols (cellProfile H).2 htH
    ∃ (ha : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (0 + p))
      (hb : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val)
        (0 + p + (w + 1))),
      let legs := centralBandEmbeddings rows cols ha hb
      (Finset.univ.map legs.1 = L.zero.rows ∧ Finset.univ.map legs.2 = L.zero.cols) ∨
        (Finset.univ.map legs.1 = L.one.rows ∧ Finset.univ.map legs.2 = L.one.cols) := by
  have hW : w ≤ n := by omega
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have cutF := H8FirstReadAt.first_cut htF L T f
  have cutFr := H8FirstReadAt.first_cut htFr R T fr
  have cutHr := H8FirstReadAt.first_cut htHr R T (H8FirstReadAt.start hr)
  have h₁' : GridBoundaryReturn H (0 + p) (p + w) (w + 1) := by
    simpa only [Nat.zero_add] using h₁
  have cutH : HasPhysicalSquareCutBefore H p := by
    simpa only [Nat.zero_add] using (free_head_both_true_cuts hf h₀ h₁').1
  have gaugeF := h8_original_gauge_prefix_of_shared_admission hF htF hwp hW cutF
    (fun _ _ => rfl) hSync.source L.gauge hGaugeL
  have gaugeFr := h8_original_gauge_prefix_of_shared_admission hFr htFr hwp hW cutFr
    (fun _ _ => rfl) hSync.source_turn R.gauge hGaugeR
  have gaugeH := h8_original_gauge_prefix_of_shared_admission hH htH hwp hW cutH
    (fun k hk => (hShared k hk).1) hSync.mate L.gauge hGaugeL
  have gaugeHr := h8_original_gauge_prefix_of_shared_admission hHr htHr hwp hW cutHr
    (fun k hk => (hShared k hk).2) hSync.mate_turn R.gauge hGaugeR
  have mF := H8FirstReadAt.calibration hF htF hp hwp hw L R T cL
    hNative.left_scalar_omits hNative.left_gap gaugeF hNative.left_initial
    hNative.right_drive_omits f
  have mFr := H8FirstReadAt.calibration hFr htFr hp hwp hw R L T cR
    hNative.right_scalar_omits hNative.right_gap gaugeFr hNative.right_initial
    hNative.left_drive_omits fr
  have mHr := original_first_start_h8_calibration htHr hp hwp hw R L T hr gaugeHr
    hNative.right_initial hNative.left_drive_omits
  rw [h8_common_start_swap R L T] at mFr mHr
  have hn : ¬ IsFreeGridHead (rotate H) 0 p (p + w) := fun h =>
    ((by simpa only [Nat.zero_add] using h.2 :
      ¬ PlacedPositiveComponent (chartBeta (rotate H)) p (p + (p + w)))) hr.start
  exact original_first_single_free_native_flags hF hH hWhole hw hwp (Nat.le_add_right p w)
    htF htFr htH htHr hf hn h₀ h₁ hCount L.zero L.one (capSeriesGauge w L.gauge) R.zeroModel
    (h8CommonStart L R T) (h8CommonGap w T)
    (h8_original_head_gauge hw _ L.gauge gaugeH) cL hc hNative.left_gap
    hNative.zero_omits hNative.gap_omits mHr mF mFr

private theorem h8_no_initial_start (D : Diagram) (S : ℕ) :
    cellStart (chartBeta D) S 0 = 0 := by
  classical
  have hn : ¬ PlacedPositiveComponent (chartBeta D) 0 (0 + S) := by
    rintro ⟨m, E, _, hEn, _, _, _, e, _, hcol⟩
    have h := hcol (Fin.last m)
    have he : E.col (Fin.last m) = 0 := hEn
    have hpos := SkewCoframeRigidity.Coframe.colPos_pos (chartBeta D) (e (Fin.last m)).val
    omega
  have hn' : ¬ PlacedPositiveComponent (chartBeta D) 0 S := by simpa only [Nat.zero_add] using hn
  rw [cellStart, Nat.zero_add, ite_eq_right hn']

/-- The separate double-first-free entrance. The original mirror count,
with the impossible start at zero removed, forces both source reads to
be free. The complete paired diagonal equality supplies no individual
native flags by itself. -/
theorem original_first_double_free_h8_entrance {F H : Diagram} {n p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hp : 0 < p) (hw : p + (w + 1) ≤ n + 1)
    (htF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htFr : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hf : IsFreeGridHead H 0 p (p + w)) (hr : IsFreeGridHead (rotate H) 0 p (p + w))
    (h₀ : GridBoundaryReturn H 0 (p + w) p ∧ GridBoundaryReturn (rotate H) 0 (p + w) p)
    (h₁ : GridBoundaryReturn H p (p + w) (w + 1) ∧
      GridBoundaryReturn (rotate H) p (p + w) (w + 1))
    (hCount : cellStart (chartBeta H) (p + w) p + cellStart (chartBeta (rotate H)) (p + w) p =
      cellStart (chartBeta F) (p + w) p + cellStart (chartBeta (rotate F)) (p + w) p) :
    let Q := fun (D : Diagram) (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) =>
      (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow hw) (strideWindow hw)
    IsFreeGridHead F 0 p (p + w) ∧ IsFreeGridHead (rotate F) 0 p (p + w) ∧
      (HasPhysicalSquareCutBefore H p ∧ HasPhysicalSquareCutBefore (rotate H) p) ∧
      (HasPhysicalSquareCutBefore H (p + w + 1) ∧
        HasPhysicalSquareCutBefore (rotate H) (p + w + 1)) ∧
      Q H htH + Q (rotate H) htHr = Q F htF + Q (rotate F) htFr := by
  have hprev : cellStart (chartBeta H) (p + w) 0 + cellStart (chartBeta (rotate H)) (p + w) 0 =
      cellStart (chartBeta F) (p + w) 0 + cellStart (chartBeta (rotate F)) (p + w) 0 := by
    simp only [h8_no_initial_start, Nat.zero_add]
  have hcur : cellStart (chartBeta H) (p + w) (0 + p) +
      cellStart (chartBeta (rotate H)) (p + w) (0 + p) =
      cellStart (chartBeta F) (p + w) (0 + p) +
        cellStart (chartBeta (rotate F)) (p + w) (0 + p) := by
    simpa only [Nat.zero_add] using hCount
  have h₁' : GridBoundaryReturn H (0 + p) (p + w) (w + 1) ∧
      GridBoundaryReturn (rotate H) (0 + p) (p + w) (w + 1) := by
    simpa only [Nat.zero_add] using h₁
  obtain ⟨hfreeF, hfreeFr, _, _⟩ := original_pair_double_free_entrance
    (original_pair_free_count hp (Nat.le_add_right p w) hprev hcur) hf hr h₀ h₁'
  obtain ⟨hL, hR⟩ := first_double_free_true_cuts hf hr h₀ h₁
  exact ⟨hfreeF, hfreeFr, hL, hR, original_head_diagonal_pair hF hH hWhole
    hw htF htFr htH htHr⟩

end

end SkewRestorationBash
