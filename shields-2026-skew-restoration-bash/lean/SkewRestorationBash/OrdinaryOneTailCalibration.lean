/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRestorationBash.OrdinaryBalancedCalibration
import SkewRestorationBash.OrdinaryBalancedSpanning
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Physical cap calibration at the first live pole

For a one-tail source the two true caps need not separately return as
Schur classes or occupy the original contacts. The inclusive live tensor
reads their two centered creation solves; the full inverse trace then
exhausts each actual flag list. The weighted cap trace reads the distance
between the two recovered contact labels without a determinant-log
comparison (`subsec:asymmetric-bit-allocations-e10`,
`subsec:asymmetric-bit-allocations-e13`).
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohRing CohField cohLetters physInclude seriesOf
  colPos colPos_cast rowPos rowPos_cast)
open SkewRibbonPeriod (betaX betaY)

local notation "Kphys" => PhysicalCoframeField

section Weight

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat Kphys

/-- The weight of the complete retained flags, including any common units. -/
def oneTailFlagWeight (R C : Finset Seat) : ℤ :=
  (∑ i ∈ R, (i.val : ℤ)) - ∑ i ∈ C, (i.val : ℤ)

private noncomputable def transposeCap {T : Mat} (B : OrdinaryGapBoard T) :
    OrdinaryGapBoard T.transpose where
  rows := B.cols
  cols := B.rows
  inverse := B.inverse.transpose
  raw_mul_inverse := by
    have h := congrArg Matrix.transpose B.inverse_mul_raw
    simpa only [Matrix.transpose_mul, Matrix.transpose_submatrix, Matrix.transpose_one] using h
  inverse_mul_raw := by
    have h := congrArg Matrix.transpose B.raw_mul_inverse
    simpa only [Matrix.transpose_mul, Matrix.transpose_submatrix, Matrix.transpose_one] using h

private theorem transpose_cap_inverse {T : Mat} (B : OrdinaryGapBoard T) :
    (transposeCap B).physicalInverse = B.physicalInverse.transpose := by
  let R := (1 : Mat).submatrix (capFlag B.rows) id
  let C := (1 : Mat).submatrix (capFlag B.cols) id
  change -(R.transpose * B.inverse.transpose * C) = (-(C.transpose * B.inverse * R)).transpose
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private theorem cap_row_contraction_diagonal {T : Mat} (B : OrdinaryGapBoard T) (i : Seat) :
    (T * B.physicalInverse) i i = if i ∈ B.rows then -1 else 0 := by
  by_cases hi : i ∈ B.rows
  · rw [ite_eq_left hi, B.row_equation hi, Matrix.one_apply_eq]
  · rw [ite_eq_right hi, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [B.input_absent hi, mul_zero]

private theorem cap_col_contraction_diagonal {T : Mat} (B : OrdinaryGapBoard T) (i : Seat) :
    (B.physicalInverse * T) i i = if i ∈ B.cols then -1 else 0 := by
  have h := cap_row_contraction_diagonal (transposeCap B) i
  change (T.transpose * (transposeCap B).physicalInverse) i i =
    (if i ∈ B.cols then -1 else 0) at h
  rw [transpose_cap_inverse B, ← Matrix.transpose_mul, Matrix.transpose_apply] at h
  exact h

private noncomputable def seatDegree (w : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) Kphys :=
  Matrix.diagonal fun i => (i.val : Kphys)

/-- The degree commutator of the full tied raw, as one finite lower
Toeplitz matrix. Its zero shift is exactly zero. -/
noncomputable def oneTailWeightedRaw (w : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) Kphys :=
  Shields.toeplitzLower (fun k => (k : Kphys) * physicalCoframeLetters k) (w + 1)

private theorem one_tail_weighted_raw_commutator (w : ℕ) :
    oneTailWeightedRaw w = seatDegree w * rawBeforePole w - rawBeforePole w * seatDegree w := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply, seatDegree, Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold oneTailWeightedRaw rawBeforePole
  by_cases hj : j.val ≤ i.val
  · simp only [Shields.toeplitzLower_apply, ite_eq_left hj]
    rw [Nat.cast_sub hj]
    ring
  · simp only [Shields.toeplitzLower_apply, ite_eq_right hj, mul_zero, zero_mul, sub_self]

private theorem one_tail_trace_with_seat_degree (A : Mat) (S : Finset Seat)
    (h : ∀ i, A i i = if i ∈ S then -1 else 0) :
    Matrix.trace (A * seatDegree w) = -(∑ i ∈ S, (i.val : Kphys)) := by
  classical
  have hs : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
  calc
    _ = ∑ i : Seat, if i ∈ S then -(i.val : Kphys) else 0 := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, seatDegree, Matrix.mul_diagonal, h, ite_mul,
        neg_one_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_filter, hs, Finset.sum_neg_distrib]

private theorem one_tail_toeplitz_commutes (a b : ℕ → Kphys) :
    Commute (Shields.toeplitzLower a (w + 1)) (Shields.toeplitzLower b (w + 1)) := by
  have map (c : ℕ → Kphys) : powerSeriesToeplitz w (seriesOf c) =
      Shields.toeplitzLower c (w + 1) := by
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (seriesOf c)) (w + 1) = _
    congr 1
    funext k
    exact PowerSeries.coeff_mk k c
  rw [← map a, ← map b]
  exact (Commute.all (seriesOf a) (seriesOf b)).map (powerSeriesToeplitz w)

/-- Contract the actual cap with the weighted physical raw. Both inverse
laws are used: the left contraction reads the retained rows and the right
contraction reads the independently retained columns. -/
theorem one_tail_weighted_actual_cap_trace (B : OrdinaryGapBoard (rawBeforePole w))
    (hz : 0 ∉ B.cols) :
    Matrix.trace (liveCapNormalized B.inverse hz * oneTailWeightedRaw w) =
      -(oneTailFlagWeight B.rows B.cols : Kphys) := by
  let T := rawBeforePole w
  let P := B.physicalInverse
  let D := seatDegree w
  have hc : (0 : Seat) ∉ Set.range (capFlag B.cols) := by
    rintro ⟨q, hq⟩
    exact hz (hq ▸ q.property)
  let G := physicalCapGauge T (capFlag B.rows) (capFlag B.cols) B.inverse hc
  have hcomm : Commute (G : Mat) (oneTailWeightedRaw w) := by
    change Commute (Shields.toeplitzLower _ (w + 1))
      (Shields.toeplitzLower (fun k => (k : Kphys) * physicalCoframeLetters k) (w + 1))
    exact one_tail_toeplitz_commutes _ _
  have hr : Matrix.trace ((T * P) * D) = -(∑ i ∈ B.rows, (i.val : Kphys)) :=
    one_tail_trace_with_seat_degree _ _ (cap_row_contraction_diagonal B)
  have hcol : Matrix.trace ((P * T) * D) = -(∑ i ∈ B.cols, (i.val : Kphys)) :=
    one_tail_trace_with_seat_degree _ _ (cap_col_contraction_diagonal B)
  have hturn : Matrix.trace (P * (D * T)) = Matrix.trace ((T * P) * D) := by
    calc
      _ = Matrix.trace ((P * D) * T) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (T * (P * D)) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc]
  change Matrix.trace (normalizedInverse G P * oneTailWeightedRaw w) = _
  rw [trace_normalized_inverse_mul G P _ hcomm, one_tail_weighted_raw_commutator]
  change Matrix.trace (P * (D * T - T * D)) = _
  rw [Matrix.mul_sub, Matrix.trace_sub, hturn, ← Matrix.mul_assoc P T D, hr, hcol]
  simp only [oneTailFlagWeight, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
  ring

/-- The original full paired cap equality preserves the integer sum of
both actual cap weights, not an individual cap weight or cap class. -/
theorem ordinary_one_tail_paired_cap_weights
    (F₁ F₂ H₁ H₂ : OrdinaryGapBoard (rawBeforePole w))
    (zf₁ : 0 ∉ F₁.cols) (zf₂ : 0 ∉ F₂.cols) (zh₁ : 0 ∉ H₁.cols) (zh₂ : 0 ∉ H₂.cols)
    (hEq : liveCapNormalized H₁.inverse zh₁ + liveCapNormalized H₂.inverse zh₂ =
      liveCapNormalized F₁.inverse zf₁ + liveCapNormalized F₂.inverse zf₂) :
    oneTailFlagWeight H₁.rows H₁.cols + oneTailFlagWeight H₂.rows H₂.cols =
      oneTailFlagWeight F₁.rows F₁.cols + oneTailFlagWeight F₂.rows F₂.cols := by
  have h := congrArg (fun Q : Mat => Matrix.trace (Q * oneTailWeightedRaw w)) hEq
  simp only [Matrix.add_mul, Matrix.trace_add] at h
  rw [one_tail_weighted_actual_cap_trace H₁ zh₁, one_tail_weighted_actual_cap_trace H₂ zh₂,
    one_tail_weighted_actual_cap_trace F₁ zf₁, one_tail_weighted_actual_cap_trace F₂ zf₂] at h
  have e : (oneTailFlagWeight H₁.rows H₁.cols : Kphys) +
      (oneTailFlagWeight H₂.rows H₂.cols : Kphys) =
      (oneTailFlagWeight F₁.rows F₁.cols : Kphys) +
      (oneTailFlagWeight F₂.rows F₂.cols : Kphys) := by linear_combination -h
  exact_mod_cast e

/-- Both complete absolute flag lists of an actual connected marked diagram
in its own directed band. The common coordinates retain both names. -/
structure OneTailClosedFlags (D : Diagram) (w : ℕ) where
  rows : Finset (Fin (w + 1))
  cols : Finset (Fin (w + 1))
  row_labels : rows.image (fun i => (i.val : ℤ)) = betaX D
  col_labels : cols.image (fun i => (i.val : ℤ)) = betaY D

private theorem beta_x_zero_free_weight {D : Diagram} (hD : IsConnectedSkew D) :
    (∑ i ∈ betaX D, i) - (∑ i ∈ betaY D, i) = (D.card : ℤ) := by
  let P := (cellProfile D).2
  change (∑ i ∈ Finset.univ.image P.xi, i) - (∑ i ∈ Finset.univ.image P.zeta, i) = _
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h),
    Finset.sum_image (fun a _ b _ h => P.zeta_strictAnti.injective h),
    ← Finset.sum_sub_distrib, SkewRibbonPeriod.card_eq_sum_rows hD, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => P.xi_sub_zeta i

private theorem seat_label_injective : Function.Injective (fun i : Seat => (i.val : ℤ)) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

/-- The weight of a full connected mark is its occupied area; no flag
after an extreme deletion is used to compute that area. -/
theorem OneTailClosedFlags.weight_eq_area {D : Diagram} (A : OneTailClosedFlags D w)
    (hD : IsConnectedSkew D) : oneTailFlagWeight A.rows A.cols = (D.card : ℤ) := by
  have hR : (∑ i ∈ A.rows, (i.val : ℤ)) = ∑ i ∈ betaX D, i := by
    rw [← A.row_labels, Finset.sum_image (fun a _ b _ h => seat_label_injective h)]
  have hC : (∑ i ∈ A.cols, (i.val : ℤ)) = ∑ i ∈ betaY D, i := by
    rw [← A.col_labels, Finset.sum_image (fun a _ b _ h => seat_label_injective h)]
  rw [oneTailFlagWeight, hR, hC]
  exact beta_x_zero_free_weight hD

private theorem OneTailClosedFlags.zero_mem_cols {D : Diagram} (A : OneTailClosedFlags D w) :
    (0 : Seat) ∈ A.cols := by
  have hz : (0 : ℤ) ∈ betaY D := by
    change (0 : ℤ) ∈ Finset.univ.image (cellProfile D).2.zeta
    exact Finset.mem_image.mpr ⟨Fin.last (cellProfile D).1, Finset.mem_univ _,
      (cellProfile D).2.zeta_last⟩
  rw [← A.col_labels] at hz
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hz
  have hi₀ : i = 0 := Fin.ext (Int.ofNat_inj.mp e)
  exact hi₀ ▸ hi

/-- A true cap with both literal deletions from its own full live mark. -/
def OneTailClosedFlags.OmitsRow {D : Diagram} (A : OneTailClosedFlags D w)
    (C : OrdinaryGapBoard (rawBeforePole w)) (s : Seat) : Prop :=
  s ∈ A.rows ∧ C.rows = A.rows.erase s ∧ C.cols = A.cols.erase 0

/-- Deleting the exterior column leaves no output at seat zero. -/
theorem OneTailClosedFlags.OmitsRow.no_zero {D : Diagram} {A : OneTailClosedFlags D w}
    {C : OrdinaryGapBoard (rawBeforePole w)} {s : Seat} (h : A.OmitsRow C s) : 0 ∉ C.cols := by
  rw [h.2.2]
  simp

private theorem OneTailClosedFlags.OmitsRow.weight {D : Diagram} {A : OneTailClosedFlags D w}
    {C : OrdinaryGapBoard (rawBeforePole w)} {s : Seat} (h : A.OmitsRow C s)
    (hD : IsConnectedSkew D) : oneTailFlagWeight C.rows C.cols = (D.card : ℤ) - s.val := by
  have hr := Finset.sum_erase_add A.rows (fun i : Seat => (i.val : ℤ)) h.1
  have hc := Finset.sum_erase_add A.cols (fun i : Seat => (i.val : ℤ)) A.zero_mem_cols
  have hA := A.weight_eq_area hD
  rw [h.2.1, h.2.2]
  unfold oneTailFlagWeight at *
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hc
  omega

/-- The actual contact separation at a one-tail source. The turned row
coordinate `b` reads the forward column omission at `w-b`. The paired
sum can also accommodate a split allocation; no cap Schur equality on
either individual cap is used. -/
theorem ordinary_one_tail_contacts_of_literal_caps {W U : Diagram}
    (hW : IsConnectedSkew W) (hU : IsConnectedSkew U) (hwhole : cellSchur W = cellSchur U)
    (FW : OneTailClosedFlags W w) (FW' : OneTailClosedFlags (rotate W) w)
    (HW : OneTailClosedFlags U w) (HW' : OneTailClosedFlags (rotate U) w)
    (F₁ F₂ H₁ H₂ : OrdinaryGapBoard (rawBeforePole w)) (s a b : Seat)
    (hs : 0 < s.val) (hf₁ : FW.OmitsRow F₁ s) (hf₂ : FW'.OmitsRow F₂ (Fin.last w))
    (hh₁ : HW.OmitsRow H₁ a) (hh₂ : HW'.OmitsRow H₂ b)
    (hPair : liveCapNormalized H₁.inverse hh₁.no_zero + liveCapNormalized H₂.inverse hh₂.no_zero =
      liveCapNormalized F₁.inverse hf₁.no_zero + liveCapNormalized F₂.inverse hf₂.no_zero) :
    (a.val : ℤ) - ((w : ℤ) - b.val) = s.val ∧
      0 ≤ (w : ℤ) - b.val ∧ (w : ℤ) - b.val < a.val ∧ (a.val : ℤ) ≤ w := by
  have hweight := ordinary_one_tail_paired_cap_weights F₁ F₂ H₁ H₂
    hf₁.no_zero hf₂.no_zero hh₁.no_zero hh₂.no_zero hPair
  rw [hf₁.weight hW, hf₂.weight (isConnectedSkew_rotate hW), hh₁.weight hU,
    hh₂.weight (isConnectedSkew_rotate hU), SkewGluing.Chart.card_rotate U,
    SkewGluing.Chart.card_rotate W, Fin.val_last] at hweight
  have he := SkewAreaInduction.card_eq_of_cellSchur_eq hW hU hwhole
  have ha := a.isLt
  have hb := b.isLt
  omega

end Weight

section ActualCap

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "iLow" => algebraMap Low Kphys
private noncomputable abbrev oneTailBeta (D : Diagram) := profileBetaDiagram (cellProfile D).2
local notation "Beta[" D "]" => oneTailBeta D

/-- Direct reindexing of the two actual retained flag lists at a true
inclusive first cut. A cap inverse or an evaluated coframe is not data. -/
structure OneTailActualCap (D : Diagram) (w : ℕ) where
  rows : Finset (Fin (w + 1))
  cols : Finset (Fin (w + 1))
  rowEquiv : MarkedCapSeat D w ≃ ↥rows
  colEquiv : MarkedCapSeat D w ≃ ↥cols
  row_position : ∀ i, (rowEquiv i).val.val = rowPos Beta[D] i.val
  col_position : ∀ i, (colEquiv i).val.val = colPos Beta[D] i.val

private noncomputable def imageSeatEquiv {I : Type*} [Fintype I]
    (f : I → Seat) (hf : Function.Injective f) :
    I ≃ ↥(Finset.univ.image f) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ e => hf (congrArg Subtype.val e), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩

/-- Read the full actual cap from its original proper flags at the physical
cut. There is a distinct reindexing for each of the row and column lists. -/
noncomputable def OneTailActualCap.ofCut (D : Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) : OneTailActualCap D w := by
  let r (i : MarkedCapSeat D w) : Fin (w + 1) :=
    ⟨rowPos Beta[D] i.val, i.property⟩
  let c (i : MarkedCapSeat D w) : Fin (w + 1) :=
    ⟨colPos Beta[D] i.val, (hc i.val).mp i.property⟩
  have hr : Function.Injective r :=
    fun _ _ e => Subtype.ext
      ((SkewCoframeRigidity.Coframe.rowPos_injective Beta[D]) (congrArg Fin.val e))
  have hcol : Function.Injective c :=
    fun _ _ e => Subtype.ext
      ((SkewCoframeRigidity.Coframe.colPos_injective Beta[D]) (congrArg Fin.val e))
  exact ⟨_, _, imageSeatEquiv r hr, imageSeatEquiv c hcol, fun _ => rfl, fun _ => rfl⟩

/-- The actual cap excludes the true exterior column zero in either own read. -/
theorem OneTailActualCap.no_zero {D : Diagram} (A : OneTailActualCap D w) : 0 ∉ A.cols := by
  intro h
  let j := A.colEquiv.symm ⟨0, h⟩
  have e := A.col_position j
  have hj : A.colEquiv j = ⟨0, h⟩ := A.colEquiv.apply_symm_apply _
  rw [hj, Fin.val_zero] at e
  exact (ne_of_gt (SkewCoframeRigidity.Coframe.colPos_pos Beta[D] j.val)) e.symm

private noncomputable def OneTailActualCap.lowerRaw {D : Diagram} (A : OneTailActualCap D w) :
    Matrix (↥A.rows) (↥A.cols) Low :=
  (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
    (capFlag A.rows) (capFlag A.cols)

private theorem one_tail_lower_raw_reindex {D : Diagram} (A : OneTailActualCap D w) :
    A.lowerRaw.submatrix A.rowEquiv A.colEquiv = markedCapLowerMatrix D w := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)
      (A.rowEquiv i).val (A.colEquiv j).val =
    markedCapLowerRaw w ((rowPos Beta[D] i.val : ℤ) - colPos Beta[D] j.val)
  rw [Shields.toeplitzLower_apply, A.row_position, A.col_position]
  by_cases he : colPos Beta[D] j.val ≤ rowPos Beta[D] i.val
  · rw [ite_eq_left he]
    change markedCapLowerRaw w ((rowPos Beta[D] i.val - colPos Beta[D] j.val : ℕ) : ℤ) = _
    rw [Nat.cast_sub he]
  · let d : ℤ := (rowPos Beta[D] i.val : ℤ) - colPos Beta[D] j.val
    have hneg : d < 0 := by dsimp only [d]; omega
    rw [ite_eq_right he]
    change (0 : Low) = markedCapLowerRaw w d
    unfold markedCapLowerRaw
    rw [dite_eq_right (show ¬ (0 < d ∧ d < w) by omega), ite_eq_right (ne_of_lt hneg)]

private theorem one_tail_lower_raw_reindex_back {D : Diagram} (A : OneTailActualCap D w) :
    A.lowerRaw = (markedCapLowerMatrix D w).submatrix A.rowEquiv.symm A.colEquiv.symm := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun Q : Matrix (MarkedCapSeat D w) (MarkedCapSeat D w) Low =>
    Q (A.rowEquiv.symm i) (A.colEquiv.symm j)) (one_tail_lower_raw_reindex A)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using h

/-- The original cap inverse already exists in the lower field; the
retained proper matrix contains no occurrence of the transversal raw. -/
noncomputable def OneTailActualCap.lowerInverse {D : Diagram} (A : OneTailActualCap D w) :
    Matrix (↥A.cols) (↥A.rows) Low :=
  (markedCapLowerMatrix D w)⁻¹.submatrix A.colEquiv.symm A.rowEquiv.symm

theorem OneTailActualCap.lower_inverse_laws {D : Diagram} (A : OneTailActualCap D w) :
    A.lowerRaw * A.lowerInverse = 1 ∧ A.lowerInverse * A.lowerRaw = 1 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (retained_lower_matrix_isUnit D w)
  rw [OneTailActualCap.lowerInverse, one_tail_lower_raw_reindex_back A]
  constructor
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ h, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ h, Matrix.submatrix_one_equiv]

private theorem one_tail_cap_raw_before_pole {D : Diagram} (A : OneTailActualCap D w) :
    (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) = A.lowerRaw.map iLow := by
  change (Shields.toeplitzLower physicalCoframeLetters (w + 1)).submatrix
    (capFlag A.rows) (capFlag A.cols) = _
  rw [← affine_head_raw_maps_to_physical]
  apply Matrix.ext
  intro i j
  change markedCapRawEval w (affineHeadRaw w (livePhysicalLowerLetters w) i.val j.val) =
    iLow (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i.val j.val)
  have hj : 0 < j.val.val := by
    apply Nat.pos_of_ne_zero
    intro h
    exact A.no_zero ((Fin.ext h : j.val = 0) ▸ j.property)
  change markedCapRawEval w (if j.val.val ≤ i.val.val then
    (if i.val.val - j.val.val = w then X else
      C (livePhysicalLowerLetters w (i.val.val - j.val.val))) else 0) =
    iLow (if j.val.val ≤ i.val.val then
      livePhysicalLowerLetters w (i.val.val - j.val.val) else 0)
  by_cases h : j.val.val ≤ i.val.val
  · have hi := i.val.isLt
    have hn : i.val.val - j.val.val ≠ w := by omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right hn]
    exact Polynomial.aeval_C (physicalCoframeLetters w)
      (livePhysicalLowerLetters w (i.val.val - j.val.val))
  · rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero]

/-- The actual cap as a physical field square on the same two flag lists. -/
noncomputable def OneTailActualCap.physicalBoard {D : Diagram} (A : OneTailActualCap D w) :
    OrdinaryGapBoard (rawBeforePole w) where
  rows := A.rows
  cols := A.cols
  inverse := A.lowerInverse.map iLow
  raw_mul_inverse := by
    change (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) *
      A.lowerInverse.map iLow = 1
    rw [one_tail_cap_raw_before_pole A, ← Matrix.map_mul, A.lower_inverse_laws.1]
    exact Matrix.map_one iLow (map_zero iLow) (map_one iLow)
  inverse_mul_raw := by
    change A.lowerInverse.map iLow *
      (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) = 1
    rw [one_tail_cap_raw_before_pole A, ← Matrix.map_mul, A.lower_inverse_laws.2]
    exact Matrix.map_one iLow (map_zero iLow) (map_one iLow)

private theorem one_tail_cap_creation_reindex {K : Type*} [Field K]
    {D : Diagram} (A : OneTailActualCap D w) (e : Low →+* K)
    (T : Matrix Seat Seat K) (i : Seat) :
    let v (j : MarkedCapSeat D w) := T (A.rowEquiv j).val 0
    creationColumn
        (embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols) (A.lowerInverse.map e))
        T (Pi.single 0 1) i =
      (if i.val = 0 then 1 else 0) -
        ∑ j : MarkedCapSeat D w, if i.val = colPos Beta[D] j.val then
          (((markedCapLowerMatrix D w)⁻¹).map e *ᵥ v) j else 0 := by
  intro v
  let e₀ : Seat → K := Pi.single 0 1
  let R := (1 : Matrix Seat Seat K).submatrix (capFlag A.rows) id
  let C := ((1 : Matrix Seat Seat K).submatrix (capFlag A.cols) id).transpose
  let B := A.lowerInverse.map e
  let z (j : ↥A.rows) := T j.val 0
  have hR : R *ᵥ (T *ᵥ e₀) = z := by
    rw [show e₀ = Pi.single 0 1 from rfl, Matrix.mulVec_single_one]
    funext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j.val]
    · change (1 : Matrix Seat Seat K) j.val j.val * T j.val 0 = T j.val 0
      rw [Matrix.one_apply_eq, one_mul]
    · intro k _ hk
      change (1 : Matrix Seat Seat K) j.val k * T k 0 = 0
      rw [Matrix.one_apply_ne hk.symm, zero_mul]
    · simp
  have hCol (j : ↥A.cols) : C i j = if i = j.val then 1 else 0 := by
    change (1 : Matrix Seat Seat K) j.val i = _
    by_cases h : i = j.val
    · rw [h, Matrix.one_apply_eq, ite_eq_left rfl]
    · rw [Matrix.one_apply_ne (Ne.symm h), ite_eq_right h]
  have hCoef (j : MarkedCapSeat D w) :
      (B *ᵥ z) (A.colEquiv j) = (((markedCapLowerMatrix D w)⁻¹).map e *ᵥ v) j := by
    change (∑ k : ↥A.rows, B (A.colEquiv j) k * z k) =
      ∑ k : MarkedCapSeat D w, (((markedCapLowerMatrix D w)⁻¹).map e) j k * v k
    rw [← A.rowEquiv.sum_comp (fun k : ↥A.rows => B (A.colEquiv j) k * z k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [B, OneTailActualCap.lowerInverse, Matrix.map_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, z, v]
  change (e₀ + (-(C * B * R)) *ᵥ (T *ᵥ e₀)) i = _
  simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, hR]
  rw [← sub_eq_add_neg, Matrix.mulVec, dotProduct, ← A.colEquiv.sum_comp]
  simp only [hCol, hCoef, ite_mul, one_mul, zero_mul, e₀, Pi.single_apply,
    Fin.ext_iff, Fin.val_zero, A.col_position]

private theorem one_tail_affine_col_at_center (α : Low) (r : Seat) :
    ((affineHeadRaw w (livePhysicalLowerLetters w)).map (evalRingHom α)) r 0 =
      if r.val = w then α else markedCapLowerRaw w (r.val : ℤ) := by
  change (if (0 : Seat).val ≤ r.val then
      (if r.val - (0 : Seat).val = w then X else
        C (livePhysicalLowerLetters w (r.val - (0 : Seat).val))) else 0).eval α = _
  rw [ite_eq_left (show (0 : Seat).val ≤ r.val from Nat.zero_le _)]
  change (if r.val = w then X else C (livePhysicalLowerLetters w r.val)).eval α = _
  by_cases h : r.val = w
  · rw [ite_eq_left h, eval_X, ite_eq_left h]
  · rw [ite_eq_right h, eval_C, livePhysicalLowerLetters, ite_eq_right h]

/-- The lower-field cap series used in live polarization is exactly the
centered solve of the original capped whole. This also pays the coefficient
at the inclusive top seat in either actual orientation. -/
theorem ordinary_one_tail_cap_gauge_residue_eq_center {D : Diagram}
    (A : OneTailActualCap D w) (α : Low) (i : Seat) :
    PowerSeries.coeff i.val (liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries Low) = (directedMarkedCapCenter D w α).coeff i.val := by
  let T := (affineHeadRaw w (livePhysicalLowerLetters w)).map (evalRingHom α)
  have h := live_cap_gauge_coeff_map (evalRingHom α) (livePhysicalLowerLetters w)
    A.lowerInverse A.no_zero i
  have hm : ((A.lowerInverse.map (C : Low →+* Low[X])).map (evalRingHom α)) =
      A.lowerInverse.map (RingHom.id Low) := by
    apply Matrix.ext
    intro a b
    change (C (A.lowerInverse a b)).eval α = A.lowerInverse a b
    exact eval_C
  rw [hm] at h
  change PowerSeries.coeff i.val (liveCapGaugeResidue α A.lowerInverse A.no_zero :
    PowerSeries Low) = _ at h
  rw [h, one_tail_cap_creation_reindex A (RingHom.id Low) T i]
  have hinput : (fun k : MarkedCapSeat D w => T (A.rowEquiv k).val 0) =
      (fun k : MarkedCapSeat D w => if rowPos Beta[D] k.val = w then α else
        markedCapLowerRaw w (rowPos Beta[D] k.val : ℤ)) := by
    funext k
    change ((affineHeadRaw w (livePhysicalLowerLetters w)).map (evalRingHom α))
      (A.rowEquiv k).val 0 = _
    rw [one_tail_affine_col_at_center, A.row_position]
  rw [hinput]
  change _ = (1 + ∑ j : MarkedCapSeat D w,
      monomial (colPos Beta[D] j.val)
        (-((markedCapLowerMatrix D w)⁻¹ *ᵥ (fun k : MarkedCapSeat D w =>
          if rowPos Beta[D] k.val = w then α else
            markedCapLowerRaw w (rowPos Beta[D] k.val : ℤ))) j)).coeff i.val
  have hId : ((markedCapLowerMatrix D w)⁻¹).map (RingHom.id Low) =
      (markedCapLowerMatrix D w)⁻¹ := by
    apply Matrix.ext
    intro a b
    rfl
  simp only [hId, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, ← Finset.sum_neg_distrib, neg_ite, neg_zero, sub_eq_add_neg, eq_comm]

private theorem one_tail_cap_input_reindex {D : Diagram} (A : OneTailActualCap D w) :
    (fun j : MarkedCapSeat D w => rawBeforePole w (A.rowEquiv j).val 0) =
      SkewCoframeRigidity.Coframe.topVecOf physicalCoframeLetters Beta[D] ∘ Subtype.val := by
  funext j
  unfold rawBeforePole
  rw [Shields.toeplitzLower_apply, Fin.val_zero, ite_eq_left (Nat.zero_le _),
    Nat.sub_zero, A.row_position]
  change physicalCoframeLetters (rowPos Beta[D] j.val) =
    SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
      ((Beta[D]).row j.val.succ - (Beta[D]).col (Fin.last _))
  rw [← rowPos_cast, SkewCoframeRigidity.Coframe.letterOf_natCast]

private noncomputable abbrev physicalRetainedCap (D : Diagram) (w : ℕ) :
    Matrix (MarkedCapSeat D w) (MarkedCapSeat D w) Kphys :=
  Matrix.toSquareBlockProp
    (SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters Beta[D])
    (fun j => rowPos Beta[D] j < w + 1)

private theorem one_tail_lower_inverse_map (D : Diagram) (w : ℕ) :
    ((markedCapLowerMatrix D w)⁻¹).map
      (algebraMap (markedCapLowerField w) PhysicalCoframeField) =
        (physicalRetainedCap D w)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  let f := algebraMap (markedCapLowerField w) PhysicalCoframeField
  have hS : physicalRetainedCap D w = (markedCapLowerMatrix D w).map f :=
    (marked_cap_matrix_map D w).symm
  rw [hS, ← Matrix.map_mul, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (retained_lower_matrix_isUnit D w))]
  exact Matrix.map_one f (map_zero f) (map_one f)

private theorem one_tail_placed_cap_coefficient {I K : Type*} [Fintype I] [Field K]
    (pos : I → ℕ) (v : I → K) (n : ℕ) :
    (1 + ∑ j : I, C (-(v j)) * X ^ pos j).coeff n =
      (if n = 0 then 1 else 0) - ∑ j : I, if n = pos j then v j else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    ← Finset.sum_neg_distrib, neg_ite, neg_zero, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
-- Align the physical and polynomial cap identities after reindexing their square solves.
/-- Exact complete creation coefficients over the physical pole field,
before specialization. This is the first-cap creation input of the
cap-built live and zero references. -/
theorem ordinary_one_tail_actual_cap_creation {D : Diagram} (A : OneTailActualCap D w)
    (i : Seat) :
    (directedMarkedCap D w).coeff i.val =
      creationColumn A.physicalBoard.physicalInverse (rawBeforePole w) (Pi.single 0 1) i := by
  change _ = creationColumn
    (embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols) (A.lowerInverse.map iLow))
    (rawBeforePole w) (Pi.single 0 1) i
  rw [one_tail_cap_creation_reindex A iLow, one_tail_cap_input_reindex A,
    one_tail_lower_inverse_map D w]
  exact one_tail_placed_cap_coefficient (fun j : MarkedCapSeat D w => colPos Beta[D] j.val)
    ((physicalRetainedCap D w)⁻¹ *ᵥ
      (SkewCoframeRigidity.Coframe.topVecOf physicalCoframeLetters Beta[D] ∘ Subtype.val)) i.val

end ActualCap

section FixedUnit

variable {w N : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "PMat" => Matrix Seat Seat Kphys
local notation "CMat" => Matrix Seat Seat CohField
local notation "inc" => positiveRawEmbedding

private theorem one_tail_positive_raw_letter (k : ℕ) :
    inc (physicalCoframeLetters k) = physicalLetters k := by
  by_cases hk : k = 0
  · subst k
    rw [physicalCoframeLetters_zero, map_one]
    rfl
  let j : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
  have hj : hPos k = MvPolynomial.X j := hPos_pnat j
  rw [physicalCoframeLetters, hj]
  unfold positiveRawEmbedding
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap CohRing CohField (physInclude (MvPolynomial.X j)) = physicalLetters k
  rw [show physInclude (MvPolynomial.X j) = MvPolynomial.X (j : ℕ)
      from MvPolynomial.rename_X _ _, physicalLetters, ite_eq_right hk]
  rfl

/-- The inclusion into the driver's field fixes the unit and identifies
each positive raw literally. This is the fixed-unit inclusion, not the
map that divides coherent letters by the homogeneous unit. -/
theorem one_tail_raw_before_pole_map (w : ℕ) :
    (rawBeforePole w).map positiveRawEmbedding = physicalRawMatrix (w + 1) := by
  apply Matrix.ext
  intro i j
  unfold rawBeforePole physicalRawMatrix
  rw [Matrix.map_apply, Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, ite_eq_left h, one_tail_positive_raw_letter]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

private theorem one_tail_cap_range_zero {C : Finset Seat} (hz : 0 ∉ C) :
    (0 : Seat) ∉ Set.range (capFlag C) := by
  rintro ⟨j, hj⟩
  exact hz (hj ▸ j.property)

/-- Map the genuine physical cap calculation to the same gauged inverse
in the driver field. This maps the complete own creation solve, not only
the original inverse or its top row. -/
theorem one_tail_normalized_physical_cap_map (B : OrdinaryGapBoard (rawBeforePole w))
    (hz : 0 ∉ B.cols) :
    (liveCapNormalized B.inverse hz).map positiveRawEmbedding =
      normalizedInverse
        (physicalCapGauge (physicalRawMatrix (w + 1)) (capFlag B.rows) (capFlag B.cols)
          (B.inverse.map inc) (one_tail_cap_range_zero hz))
        (embeddedNegativeInverse (capFlag B.rows) (capFlag B.cols) (B.inverse.map inc)) := by
  let r := capFlag B.rows
  let c := capFlag B.cols
  let B' := B.inverse.map inc
  let T := physicalRawMatrix (w + 1)
  let P' := embeddedNegativeInverse r c B'
  let G := physicalCapGauge (rawBeforePole w) r c B.inverse (one_tail_cap_range_zero hz)
  let G' := physicalCapGauge T r c B' (one_tail_cap_range_zero hz)
  let g := creationColumn B.physicalInverse (rawBeforePole w) (Pi.single 0 1)
  let g' := creationColumn P' T (Pi.single 0 1)
  have hg : inc ∘ g = g' := by
    have h := live_cap_creation_map inc (rawBeforePole w) r c B.inverse
    rwa [one_tail_raw_before_pole_map] at h
  let unitMap : PMat →* CMat := (positiveRawEmbedding.mapMatrix : PMat →+* CMat).toMonoidHom
  have hG : Units.map unitMap G = G' := by
    apply Units.ext
    change (Shields.toeplitzLower (columnCoefficients g) (w + 1)).map inc =
      Shields.toeplitzLower (columnCoefficients g') (w + 1)
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    by_cases hij : j.val ≤ i.val
    · let k : Seat := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
      rw [ite_eq_left hij, ite_eq_left hij]
      change inc (columnCoefficients g k.val) = columnCoefficients g' k.val
      have hc := congrFun hg k
      change inc (g k) = g' k at hc
      simpa only [columnCoefficients, dite_eq_left k.isLt] using hc
    · rw [ite_eq_right hij, ite_eq_right hij, map_zero]
  have hG' : ((G : PMat).map inc) = (G' : CMat) :=
    congrArg (fun U : CMatˣ => (U : CMat)) hG
  have hGi : ((↑G⁻¹ : PMat).map inc) = (↑G'⁻¹ : CMat) := by
    change (↑(Units.map unitMap G⁻¹) : CMat) = _
    rw [map_inv, hG]
  change (normalizedInverse G B.physicalInverse).map inc = normalizedInverse G' P'
  unfold normalizedInverse
  rw [Matrix.map_mul, Matrix.map_mul, hG', hGi]
  congr 2
  exact live_cap_embedded_map inc r c B.inverse

private theorem one_tail_integral_raw_eval (w : ℕ) :
    (biasIntegralRaw w).map ordinaryPhysicalBiasEval = physicalRawMatrix (w + 1) := by
  let h : 0 + (w + 1) ≤ w + 1 := by simp
  have hf : strideWindow h = id := funext fun i => Fin.ext (Nat.zero_add i.val)
  have he := ordinary_physical_raw_window h
  rw [hf] at he
  exact he.symm

private theorem one_tail_cap_only_bias_map {m : ℕ} (A : BiasBoard w m)
    (hA₀ : ∀ i, A.cols i ≠ 0) (B : OrdinaryGapBoard (rawBeforePole w)) (hz : 0 ∉ B.cols)
    (hr : Set.range A.rows = Set.range (capFlag B.rows))
    (hc : Set.range A.cols = Set.range (capFlag B.cols)) :
    (liveCapNormalized B.inverse hz).map inc =
      (⟨A, A, hA₀⟩ : BiasLocalRead w m m).normalizedHead ordinaryPhysicalBiasEval := by
  let T := physicalRawMatrix (w + 1)
  let r : Fin m ↪ Seat := ⟨A.rows, A.rows_strict.injective⟩
  let c : Fin m ↪ Seat := ⟨A.cols, A.cols_strict.injective⟩
  let BA := (A.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹
  let BB := B.inverse.map inc
  have hA : T.submatrix r c = A.integralMatrix.map ordinaryPhysicalBiasEval := by
    change (physicalRawMatrix (w + 1)).submatrix r c = _
    rw [← one_tail_integral_raw_eval]
    rfl
  have hu : IsUnit (A.integralMatrix.map ordinaryPhysicalBiasEval).det := by
    rw [show (A.integralMatrix.map ordinaryPhysicalBiasEval).det =
      ordinaryPhysicalBiasEval A.integralMatrix.det from (ordinaryPhysicalBiasEval.map_det _).symm,
      isUnit_iff_ne_zero]
    intro h
    have hz' : A.integralMatrix.det = 0 :=
      ordinary_physical_bias_eval_injective (h.trans ordinaryPhysicalBiasEval.map_zero.symm)
    exact A.integralMatrix_det_mod_two (by rw [hz', map_zero])
  have hBA : BA * T.submatrix r c = 1 := by
    rw [hA]
    exact Matrix.nonsing_inv_mul _ hu
  have hBB : T.submatrix (capFlag B.rows) (capFlag B.cols) * BB = 1 := by
    have h := congrArg (fun Q : Matrix (↥B.rows) (↥B.rows) Kphys => Q.map inc) B.raw_mul_inverse
    rw [Matrix.map_mul, Matrix.map_one inc (map_zero inc) (map_one inc)] at h
    change ((rawBeforePole w).map inc).submatrix (capFlag B.rows) (capFlag B.cols) * BB = 1 at h
    rw [one_tail_raw_before_pole_map] at h
    exact h
  have hP : A.embeddedInverse ordinaryPhysicalBiasEval =
      embeddedNegativeInverse (capFlag B.rows) (capFlag B.cols) BB := by
    change embeddedNegativeInverse r c BA = _
    exact embedded_inverse_eq_of_flag_ranges r c (capFlag B.rows) (capFlag B.cols)
      T BA BB hBA hBB hr hc
  rw [one_tail_normalized_physical_cap_map, ← hP]
  unfold BiasLocalRead.normalizedHead
  congr 1
  apply Units.ext
  change Shields.toeplitzLower
      (columnCoefficients (creationColumn
        (embeddedNegativeInverse (capFlag B.rows) (capFlag B.cols) BB) T (Pi.single 0 1))) _ =
    Shields.toeplitzLower (columnCoefficients (A.capCreation ordinaryPhysicalBiasEval)) _
  rw [← hP, BiasBoard.capCreation, one_tail_integral_raw_eval]

/-- The actual compact cap seats are precisely the retained original
whole flags inside its inclusive first window. -/
theorem one_tail_original_cap_flag_ranges (D : NoTailRead N) (A : OneTailActualCap D.diagram w)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1) :
    let P := (cellProfile D.diagram).2
    ∀ x : Seat,
      (strideWindow ha x ∈ Set.range (wholeProperRows P D.top) ↔ x ∈ A.rows) ∧
      (strideWindow ha x ∈ Set.range (wholeProperCols P D.top) ↔ x ∈ A.cols) := by
  intro P x
  let B := profileBetaDiagram P
  let R := wholeProperRows P D.top
  let C := wholeProperCols P D.top
  have rpos (i : Fin (cellProfile D.diagram).1) : (R i).val = rowPos B i := by
    have h := rowPos_cast B i
    change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact Int.ofNat_inj.mp ((whole_proper_row_int P D.top i).trans h.symm)
  have cpos (i : Fin (cellProfile D.diagram).1) : (C i).val = colPos B i := by
    have h := colPos_cast B i
    change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact Int.ofNat_inj.mp ((whole_proper_col_int P D.top i).trans h.symm)
  have atlas (S : Finset Seat) (Z : Fin (cellProfile D.diagram).1 → Fin (N + 1))
      (E : MarkedCapSeat D.diagram w ≃ ↥S)
      (hseat : ∀ i, (E i).val.val = (Z i.val).val)
      (hcut : ∀ i, rowPos B i < w + 1 ↔ (Z i).val < w + 1) :
      strideWindow ha x ∈ Set.range Z ↔ x ∈ S := by
    constructor
    · rintro ⟨i, hi⟩
      have e := congrArg Fin.val hi
      change (Z i).val = 0 + x.val at e
      rw [Nat.zero_add] at e
      let z : MarkedCapSeat D.diagram w := ⟨i, (hcut i).mpr (e.symm ▸ x.isLt)⟩
      have he : (E z).val = x := Fin.ext ((hseat z).trans e)
      exact he ▸ (E z).property
    · intro hx
      let i := E.symm ⟨x, hx⟩
      have he := hseat i
      rw [show E i = ⟨x, hx⟩ from E.apply_symm_apply _] at he
      refine ⟨i.val, Fin.ext ?_⟩
      change (Z i.val).val = 0 + x.val
      rw [Nat.zero_add]
      exact he.symm
  exact ⟨atlas A.rows R A.rowEquiv
    (fun i => (A.row_position i).trans (rpos i.val).symm)
    (fun i => by rw [rpos]),
    atlas A.cols C A.colEquiv
      (fun i => (A.col_position i).trans (cpos i.val).symm)
      (fun i => by rw [cpos]; exact hc i)⟩

/-- The two original fields give the same complete first marked window
when the lower-field square is the actual cut cap. The compact board
comes from the original matched flags, not from an arbitrary coequal cap. -/
theorem ordinary_one_tail_actual_cap_window_map (D : NoTailRead N)
    {M p : ℕ} (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (grid : OrdinaryRibbonGridCuts D.diagram M p w)
    (A : OneTailActualCap D.diagram w) :
    (liveCapNormalized A.physicalBoard.inverse A.no_zero).map inc = oneTailBand D p w 0 := by
  have hp₀ : 0 < p := by omega
  have hs : p ≤ M * p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ M by omega)
  have ha : 0 + (w + 1) ≤ N + 1 := by omega
  have hc : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using grid.2 0 (by omega)
  obtain ⟨m, _, L, hL, _, _⟩ :=
    ordinary_one_tail_actual_local_read D hN hp grid (j := 1) (by decide) (by omega)
  let P := (cellProfile D.diagram).2
  let r := wholeProperRows P D.top
  let c := wholeProperCols P D.top
  have hA := one_tail_original_cap_flag_ranges D A hc ha
  have hr : Set.range L.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact ((hL x).1.symm.trans (hA x).1).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hcol : Set.range L.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact ((hL x).2.symm.trans (hA x).2).trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ y.property⟩
  rw [one_tail_cap_only_bias_map L.cap L.cap_no_zero A.physicalBoard A.no_zero hr hcol]
  have h0 : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) 0 := by
    intro i
    simp
  have hwc : HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) (w + 1) := by
    let B := profileBetaDiagram P
    intro i
    have hR := rowPos_cast B i
    have hC := colPos_cast B i
    change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hR
    change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hC
    rw [P.zeta_last, sub_zero] at hR hC
    change (r i).val < w + 1 ↔ (c i).val < w + 1
    rw [Int.ofNat_inj.mp ((whole_proper_row_int P D.top i).trans hR.symm),
      Int.ofNat_inj.mp ((whole_proper_col_int P D.top i).trans hC.symm)]
    exact hc i
  have ha0 : 0 * p + (w + 1) ≤ N + 1 := by simpa only [Nat.zero_mul] using ha
  have hW0 : oneTailBand D p w 0 = D.Q.submatrix (strideWindow ha0) (strideWindow ha0) :=
    dite_eq_left ha0
  have heW : strideWindow ha0 = strideWindow ha := by
    funext i
    apply Fin.ext
    change 0 * p + i.val = 0 + i.val
    rw [Nat.zero_mul]
  rw [hW0, heW]
  symm
  unfold NoTailRead.Q
  unfold emptyRibbonPhysicalQ
  exact ordinary_driver_window_of_whole_flags r c (wholeProperInverse P)
    (whole_proper_cols_ne_zero P D.top) 0 (whole_proper_inverse_laws P D.top).1
    (whole_proper_inverse_laws P D.top).2 ha ha hwc h0
    (by simpa only [Nat.zero_add] using hwc)
    (⟨L.cap, L.cap, L.cap_no_zero⟩ : BiasLocalRead w m m)
    (fun x => (hL x).1) (fun x => (hL x).2) (fun x => (hL x).1) (fun x => (hL x).2)

/-- The intact paired identity restricts to the two actual cap matrices in
the physical pole field. Injectivity of the fixed-unit raw inclusion is
used after identifying all four genuine normalized windows. -/
theorem ordinary_one_tail_original_true_cap_pair {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    {M p : ℕ} (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (f : OrdinaryRibbonGridCuts F M p w) (f' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (h : OrdinaryRibbonGridCuts H M p w) (h' : OrdinaryRibbonGridCuts (rotate H) M p w)
    (F₁ : OneTailActualCap F w) (F₂ : OneTailActualCap (rotate F) w)
    (H₁ : OneTailActualCap H w) (H₂ : OneTailActualCap (rotate H) w) :
    liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero =
      liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
        liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero := by
  have hPair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp
    (j := 0) (by omega)
  let fwd := oneTailOriginalRead F hF hNF
  let mate := oneTailOriginalRead H hH hNH
  have hm := ordinary_one_tail_actual_cap_window_map (mate false) hN hp hM h H₁
  have hmo := ordinary_one_tail_actual_cap_window_map (mate true) hN hp hM h' H₂
  have hf := ordinary_one_tail_actual_cap_window_map (fwd false) hN hp hM f F₁
  have hfo := ordinary_one_tail_actual_cap_window_map (fwd true) hN hp hM f' F₂
  have he :
      ((liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero) : PMat).map inc =
      ((liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
        liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero) : PMat).map inc := by
    simp only [Matrix.map_add positiveRawEmbedding (map_add positiveRawEmbedding)]
    exact (congrArg₂ (· + ·) hm hmo).trans (hPair.trans (congrArg₂ (· + ·) hf hfo).symm)
  apply Matrix.ext
  intro i j
  exact positiveRawEmbedding.injective (congrArg (fun Q : CMat => Q i j) he)

end FixedUnit

section FirstPole

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet span)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "PMat" => Matrix Seat Seat Kphys
local notation "iLow" => algebraMap Low Kphys

private theorem affine_cap_eval_center (α : Low) (R d : Polynomial Low) :
    (ordinaryRawCoframe α R d).map (evalRingHom α) = R := by
  have hC : (evalRingHom α).comp (C : Low →+* Low[X]) = RingHom.id Low := by
    apply RingHom.ext
    intro f
    exact eval_C
  have hX : (evalRingHom α) (X : Low[X]) = α := eval_X
  simp only [ordinaryRawCoframe, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
    Polynomial.map_C, hC, Polynomial.map_id, hX]
  ring

private theorem one_tail_physical_proper_det {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) :
    (SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters D).det ≠ 0 := by
  have h : physicalEmbed.mapMatrix
      (SkewCoframeRigidity.Coframe.properMatrixOf physicalCoframeLetters D) =
      SkewCoframeRigidity.Coframe.properMatrixOf
        SkewCoframeRigidity.UnitCase.normLetters D := by
    rw [← SkewCoframeRigidity.Coframe.properMatrixOf_map]
    exact congrArg (fun h => SkewCoframeRigidity.Coframe.properMatrixOf h D)
      (funext physicalEmbed_letter)
  intro hh
  have he := congrArg Matrix.det h
  rw [← RingHom.map_det, hh, map_zero] at he
  exact SkewCoframeRigidity.UnitCase.properDet_normLetters_ne_zero hD he.symm

private theorem one_tail_mark_beta_width {W : Diagram} (hW : IsConnectedSkew W) :
    span (profileBetaDiagram (cellProfile W).2) = SkewGluing.span W := by
  obtain ⟨v, hv⟩ := hW.exists_translate_cells
  rw [profileBetaDiagram_span]
  conv_rhs => rw [hv, SkewGluing.span_translate]

/-- At the selected first live Schur root the original cap with one
literal omitted row solves the full intrinsic source coframe on its
retained rows. The terminal row need not be the omitted one. -/
theorem ordinary_one_tail_source_center_at_live_root {F W : Diagram}
    (A : OneTailActualCap F w) (hW : IsConnectedSkew W) (hw : SkewGluing.span W = w)
    (α : Low)
    (hα : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile W).2) = physicalCoframeLetters w - iLow α)
    (hr : A.rows.map Fin.valEmbedding ⊆ insert w (rowSet (profileBetaDiagram (cellProfile W).2)))
    (hc : colSet (profileBetaDiagram (cellProfile W).2) ⊆ A.cols.map Fin.valEmbedding)
    (i : Seat) :
    iLow (PowerSeries.coeff i.val (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS)) =
      (cellPhysicalCoframe W).coeff i.val := by
  let D := profileBetaDiagram (cellProfile W).2
  have hD : D.Connected := profileBetaDiagram_connected _
  have hDw : span D = w := (one_tail_mark_beta_width hW).trans hw
  have h := ordinary_source_creation_at_pole_of_flag_subsets D hDw α
    (one_tail_physical_proper_det hD) hα A.physicalBoard.inverse A.no_zero
    A.physicalBoard.raw_mul_inverse A.physicalBoard.inverse_mul_raw hr hc
  exact (live_cap_residue_coeff α A.lowerInverse A.no_zero i).trans (congrFun h i)

private theorem one_tail_intrinsic_equal_through_width {W U : Diagram}
    (hW : IsConnectedSkew W) (hU : IsConnectedSkew U)
    (hEq : cellSchur W = cellSchur U) (hw : 0 < w)
    (hWw : SkewGluing.span W = w) (hUw : SkewGluing.span U = w) :
    ∀ k ≤ w, (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k =
      (cellPhysicalCoframe U * cellPhysicalCoframe (rotate U)).coeff k := by
  have hW' := no_tail_intrinsic_coframe_pair W hW
  have hU' := no_tail_intrinsic_coframe_pair U hU
  have hP : (w : ℤ) = (cellProfile W).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hW, hWw]
  have hQ : (w : ℤ) = (cellProfile U).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hUw]
  have hschur : (cellProfile W).2.schur = (cellProfile U).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hW, cellSchur_of_isConnectedSkew hU] using hEq
  simpa only [hW'.1, hW'.2, hU'.1, hU'.2] using
    profile_whole_product_inclusive (cellProfile W).2 (cellProfile U).2 hw hP hQ hschur

/-- The original two literal source cap solves and a full coequal marked
occurrence give the reference product for polarization. This transports
only the inclusive intrinsic product of the two marked occurrences,
not individual coframes of coequal marks. -/
theorem ordinary_one_tail_source_product_of_live_root {F W U : Diagram}
    (hW : IsConnectedSkew W) (hU : IsConnectedSkew U) (hEq : cellSchur W = cellSchur U)
    (hw : 0 < w) (hWw : SkewGluing.span W = w) (hUw : SkewGluing.span U = w)
    (α : Low) (A : OneTailActualCap F w) (B : OneTailActualCap (rotate F) w)
    (hα : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile W).2) = physicalCoframeLetters w - iLow α)
    (hα' : SkewCoframeRigidity.Coframe.topQuotientOf physicalCoframeLetters
      (profileBetaDiagram (cellProfile (rotate W)).2) = physicalCoframeLetters w - iLow α)
    (hr : A.rows.map Fin.valEmbedding ⊆ insert w (rowSet (profileBetaDiagram (cellProfile W).2)))
    (hr' : B.rows.map Fin.valEmbedding ⊆
      insert w (rowSet (profileBetaDiagram (cellProfile (rotate W)).2)))
    (hc : colSet (profileBetaDiagram (cellProfile W).2) ⊆ A.cols.map Fin.valEmbedding)
    (hc' : colSet (profileBetaDiagram (cellProfile (rotate W)).2) ⊆ B.cols.map Fin.valEmbedding)
    (R : Bool → PS)
    (hRf : ∀ i : Seat,
      iLow (PowerSeries.coeff i.val (R false)) = (cellPhysicalCoframe U).coeff i.val)
    (hRr : ∀ i : Seat, iLow (PowerSeries.coeff i.val (R true)) =
      (cellPhysicalCoframe (rotate U)).coeff i.val) :
    PowerSeries.trunc (w + 1) ((liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) *
      (liveCapGaugeResidue α B.lowerInverse B.no_zero : PS)) =
      PowerSeries.trunc (w + 1) (R false * R true) := by
  have hWr : SkewGluing.span (rotate W) = w := span_rotate.trans hWw
  have hA := ordinary_one_tail_source_center_at_live_root A hW hWw α hα hr hc
  have hB := ordinary_one_tail_source_center_at_live_root B
    (isConnectedSkew_rotate hW) hWr α hα' hr' hc'
  have pair_coeff {X Y : Polynomial Kphys} {a b : PS}
      (hx : ∀ i : Seat, iLow (PowerSeries.coeff i.val a) = X.coeff i.val)
      (hy : ∀ i : Seat, iLow (PowerSeries.coeff i.val b) = Y.coeff i.val)
      (k : ℕ) (hk : k ≤ w) :
      iLow (PowerSeries.coeff k (a * b)) = (X * Y).coeff k := by
    rw [PowerSeries.coeff_mul, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl ?_
    intro q hq
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [map_mul]
    exact congrArg₂ (· * ·) (hx (⟨q.1, by omega⟩ : Seat)) (hy (⟨q.2, by omega⟩ : Seat))
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    apply (algebraMap Low Kphys).injective
    rw [pair_coeff hA hB k (Nat.lt_succ_iff.mp hk),
      pair_coeff hRf hRr k (Nat.lt_succ_iff.mp hk)]
    exact one_tail_intrinsic_equal_through_width hW hU hEq hw hWw hUw k (Nat.lt_succ_iff.mp hk)
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

/-- Compute the numerical paired cap rank from the original native
column lists. Complete coequality of the connected live marks transports
the full mark rank, not an equality of true cap flag sets. -/
theorem ordinary_one_tail_source_rank_of_literal_cols {F W U : Diagram}
    (hW : IsConnectedSkew W) (hU : IsConnectedSkew U) (hEq : cellSchur W = cellSchur U)
    (A : OneTailActualCap F w) (B : OneTailActualCap (rotate F) w)
    (hA : A.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile W).2))
    (hB : B.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile (rotate W)).2)) :
    A.cols.card + B.cols.card = (cellProfile U).1 + (cellProfile U).1 := by
  have hA' := congrArg Finset.card hA
  have hB' := congrArg Finset.card hB
  rw [Finset.card_map, SkewCoframeRigidity.Coframe.card_colSet] at hA' hB'
  have hr := cellProfile_fst_eq_of_cellSchur_eq hW hU hEq
  rw [hA', hB', cellProfile_rotate hW, hr]

private theorem one_tail_center_product_matches_lower_gauges {F H : Diagram}
    (A : OneTailActualCap F w) (B : OneTailActualCap H w) (α : Low) (k : ℕ) (hk : k ≤ w) :
    PowerSeries.coeff k ((liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) *
      (liveCapGaugeResidue α B.lowerInverse B.no_zero : PS)) =
      (directedMarkedCapCenter F w α * directedMarkedCapCenter H w α).coeff k := by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro q hq
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  exact congrArg₂ (· * ·)
    (ordinary_one_tail_cap_gauge_residue_eq_center A α (⟨q.1, by omega⟩ : Seat))
    (ordinary_one_tail_cap_gauge_residue_eq_center B α (⟨q.2, by omega⟩ : Seat))

/-- Evaluate the inclusive original true cap product at the common live
root. The four actual cap centers become the four actual lower-field
gauges, with no equality of the individual cap factors. -/
theorem ordinary_one_tail_first_pole_product {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (α : markedCapLowerField χ.ω.width)
    (A : OneTailActualCap F χ.ω.width) (B : OneTailActualCap (rotate F) χ.ω.width)
    (C' : OneTailActualCap H χ.ω.width) (D : OneTailActualCap (rotate H) χ.ω.width) :
    let w := χ.ω.width
    let g (G : Diagram) (C : OneTailActualCap G w) : PowerSeries (markedCapLowerField w) :=
      liveCapGaugeResidue α C.lowerInverse C.no_zero
    PowerSeries.trunc (w + 1) (g F A * g (rotate F) B) =
      PowerSeries.trunc (w + 1) (g H C' * g (rotate H) D) := by
  intro w g
  have hp := ordinary_one_tail_original_cap_product hχ hW hHH hI hH hs hph hshort α
  dsimp only at hp
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    change PowerSeries.coeff k ((liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α B.lowerInverse B.no_zero : PowerSeries (markedCapLowerField w))) =
      PowerSeries.coeff k ((liveCapGaugeResidue α C'.lowerInverse C'.no_zero :
      PowerSeries (markedCapLowerField w)) *
        (liveCapGaugeResidue α D.lowerInverse D.no_zero : PowerSeries (markedCapLowerField w)))
    rw [one_tail_center_product_matches_lower_gauges A B α k (Nat.lt_succ_iff.mp hk),
      one_tail_center_product_matches_lower_gauges C' D α k (Nat.lt_succ_iff.mp hk)]
    have he := congrArg (Polynomial.evalRingHom α) (hp.2.1 k (Nat.lt_succ_iff.mp hk))
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
      affine_cap_eval_center, affine_cap_eval_center, affine_cap_eval_center,
      affine_cap_eval_center] at he
    exact he
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

/-- Read both literal one-tail cap lists from one allocated live tensor.
The first-window rank observation and the centered product are on the
unchanged originals; the supplied source intrinsic product can come
from a coequal live mark without supplying either individual source
cap gauge. The cleared head tensor hypotheses are the actual allocated
single-pole receipts, not assumed cap flag equalities. -/
theorem ordinary_one_tail_live_flags_of_single_tensor {F H : Diagram} {χ : Chart} {r : ℕ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s : ℤ} (hph : χ.ω.IsPhases s 0)
    (hshort : s < χ.ω.widthZ)
    (α : markedCapLowerField χ.ω.width)
    (source : ∀ σ : Bool, OneTailActualCap (if σ then rotate F else F) χ.ω.width)
    (mate : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) χ.ω.width)
    (hRank : (source false).cols.card + (source true).cols.card = r + r)
    (U : Bool → BetaDiagram (r + 1))
    (hU : ∀ σ, (U σ).Connected)
    (hUw : ∀ σ, span (U σ) = χ.ω.width)
    (R : Bool → PowerSeries (markedCapLowerField χ.ω.width))
    (S : PowerSeries (markedCapLowerField χ.ω.width)) (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (χ.ω.width + 1)), algebraMap (markedCapLowerField χ.ω.width)
      Kphys (PowerSeries.coeff i.val (R σ)) = (physicalCoframe (U σ)).coeff i.val)
    (hRef : PowerSeries.trunc (χ.ω.width + 1)
      ((liveCapGaugeResidue α (source false).lowerInverse (source false).no_zero :
        PowerSeries (markedCapLowerField χ.ω.width)) *
        (liveCapGaugeResidue α (source true).lowerInverse (source true).no_zero :
          PowerSeries (markedCapLowerField χ.ω.width))) =
      PowerSeries.trunc (χ.ω.width + 1) (R false * R true))
    (Fpair : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (Hhead : Bool → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) Kphys)
    (hPair : Fpair = Hhead false + Hhead true)
    (σ : Bool) (V : PowerSeries (markedCapLowerField χ.ω.width))
    (hV : PowerSeries.constantCoeff V = 1)
    (hFρ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α Fpair
      (-coframeTensor χ.ω.width 1 S))
    (hHρ : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Hhead σ)
      (-coframeTensor χ.ω.width
        ((↑(liveCapGaugeResidue α (mate σ).lowerInverse (mate σ).no_zero)⁻¹ :
          PowerSeries (markedCapLowerField χ.ω.width)) * R σ) V))
    (hOther : HasClearedLiveMatrix (markedCapRawEval χ.ω.width) α (Hhead (!σ)) 0) :
    ∀ τ, (mate τ).cols.map Fin.valEmbedding = colSet (U τ) ∧
      ∃ a ∈ insert χ.ω.width (rowSet (U τ)),
        a ∉ (mate τ).rows.map Fin.valEmbedding ∧
        (mate τ).rows.map Fin.valEmbedding = (insert χ.ω.width (rowSet (U τ))).erase a := by
  obtain ⟨hM, hw, hp, hFspan, hHspan, sf, sfr, sh, shr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let w := χ.ω.width
  let M := SkewGluing.span χ.D
  let p := χ.ω.period.toNat
  let N := M * p + w - 1
  have hN : N + 1 = M * p + w := by dsimp only [N, w, M, p]; omega
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs (hFspan.trans hN.symm)
    (hHspan.trans hN.symm) hN hp hM sf sfr sh shr
    (source false) (source true) (mate false) (mate true)
  have hpole := ordinary_one_tail_first_pole_product hχ hW hHH hI hH hs hph hshort α
    (source false) (source true) (mate false) (mate true)
  dsimp only at hpole
  have hTrace := trace_paired_live_caps (fun τ => (source τ).physicalBoard.inverse)
    (fun τ => (source τ).no_zero) (fun τ => (source τ).physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized (source false).physicalBoard.inverse
      (source false).no_zero + liveCapNormalized (source true).physicalBoard.inverse
      (source true).no_zero) * rawBeforePole w) =
    (((source false).cols.card + (source true).cols.card : ℕ) : Kphys) at hTrace
  rw [← hm, hRank] at hTrace
  exact live_cap_assembly hw U hU hUw α (fun τ => (mate τ).rows) (fun τ => (mate τ).cols)
    (fun τ => (mate τ).lowerInverse) (fun τ => (mate τ).no_zero)
    (fun τ => (mate τ).lower_inverse_laws.1) (fun τ => (mate τ).lower_inverse_laws.2)
    R S hS hcoframe (hpole.symm.trans hRef) Fpair Hhead hPair
    (.one σ V hFρ hHρ hOther hV) hTrace

set_option maxHeartbeats 1000000 in
-- The original cut and slope receipts have widths indexed by different diagrams.
/-- The actual two cap labels over the returned live occurrence give a
nonspanning zero reference. Split growth is allowed: the paired
one-tail specialization earns the inclusive quadratic-zero condition. -/
theorem ordinary_one_tail_calibrated_zero_nonspanning {F H U : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) (hs : cellSchur F = cellSchur H)
    {s a b : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hw : SkewGluing.span U = χ.ω.width)
    (ha : a ∈ ordinaryFullRows U) (hb : b ∈ ordinaryFullCols U)
    (hlabels : OrdinarySourceCapLabels H U a b) :
    ¬ OrdinaryZeroSpans U a b := by
  obtain ⟨hM, _, _, _, _, _, _, hcut, hcutR⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hc : HasPhysicalSquareCutBefore H (SkewGluing.span U + 1) := by
    rw [hw]
    simpa only [Nat.zero_mul, Nat.zero_add] using hcut.2 0 (by omega)
  have hr : HasPhysicalSquareCutBefore (rotate H) (SkewGluing.span U + 1) := by
    rw [hw]
    simpa only [Nat.zero_mul, Nat.zero_add] using hcutR.2 0 (by omega)
  have hq : ∀ k ≤ χ.ω.width, (directedMarkedCapSlope H χ.ω.width *
      directedMarkedCapSlope (rotate H) χ.ω.width).coeff k = 0 :=
    (ordinary_one_tail_original_cap_product hχ hW hHH hI hH hs hph hshort 0).2.2
  have hqU (k : ℕ) (hk : k ≤ SkewGluing.span U) :
      (directedMarkedCapSlope H (SkewGluing.span U) *
        directedMarkedCapSlope (rotate H) (SkewGluing.span U)).coeff k = 0 := by
    rw [hw]
    exact hq k (hw ▸ hk)
  exact ordinary_balanced_candidate_zero_nonspanning hH hU hc hr ha hb hlabels hqU

end FirstPole

end SkewRestorationBash
