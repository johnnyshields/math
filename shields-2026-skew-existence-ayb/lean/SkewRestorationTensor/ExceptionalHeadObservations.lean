/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ExceptionalHeadObservations.lean (cited tensor)
import SkewRestorationTensor.CellWideGapEnd
import SkewRestorationTensor.FieldReality
import SkewRestorationClock.Compensation.TwoMarkRunCovered
import SkewRestorationClock.Grid.TwoMarkCoveredStopPair
import SkewRestorationClock.Grid.TwoMarkFirstDriver
import SkewRestorationClock.Grid.TwoMarkGreatestCovered
import SkewRestorationClock.Grid.TwoMarkGreatestFree
import SkewRestorationClock.Grid.TwoMarkNeutralCaps
import SkewRestorationClock.Grid.TwoMarkSpanningStop

/-!
# Projected observations on doubly free heads

The full compensated driver, the positive rows of a stop, and the reflected head split
supply the observations of `lem:free-heads` for the zero-discrepancy closed path.
-/

namespace SkewRestorationTensor.ExceptionalHeadObservations

open SkewGluing PowerSeries Matrix SkewRestorationClock SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Cell SkewRestorationClock.Compensation
  SkewRestorationClock.Grid SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows
open CellWideGap (edgeGen_ofVec mulMat_eq_multiplication)
open ClosedPath (Block Coeff HasScalarImage edgeError selfError)

private theorem edgeGen_receiver_rows {K : Type*} [Field K] {w : ℕ} {C C' : Block K w}
    (h : RowEq C C') (B A : Block K w) (u : K⟦X⟧) :
    RowEq (edgeGen C B A u) (edgeGen C' B A u) := by
  have h₁ := (h.mul_right' (mulMat w u)).mul_right' (1 - B)
  have h₂ := h.mul_right' (mulMat w (act A u))
  intro i hi j
  simp only [edgeGen, Matrix.sub_apply, Matrix.add_apply, h₁ i hi j, h₂ i hi j]

private theorem edge_error_of_pair_rows {K : Type*} [Field K] {w : ℕ}
    {A B X Y : Block K w} {u : Coeff K w}
    (h : RowEq
      (edgeGen (A + Y) (A + X) A (ofVec w u) + edgeGen (B - Y) (B - X) B (ofVec w u))
      (edgeGen A A A (ofVec w u) + edgeGen B B B (ofVec w u))) :
    HasScalarImage (edgeError (A - B) 0 X Y u) := by
  have he := ClosedPath.paired_edge_sub A B 0 X Y u
  rw [add_zero, sub_zero, ← edgeGen_ofVec, ← edgeGen_ofVec, ← edgeGen_ofVec, ← edgeGen_ofVec] at he
  apply (ClosedPath.hasScalarImage_iff _).mpr
  intro i j hi
  have hr := h i (fun h => hi (Fin.ext h)) j
  have hij := congrArg (fun T : Block K w => T i j) he
  simpa only [Matrix.sub_apply, hr, sub_self, Matrix.neg_apply, zero_eq_neg] using hij

private theorem split_plus_zero {K : Type*} [Field K] {w M : ℕ} {W : K⟦X⟧}
    (S : HeadSplit w W M) (l : ℕ) (h : S.lamP l = 0) : S.Bp l = S.A + S.X l := by
  simpa only [h, zero_smul, add_zero] using S.plus l

private theorem split_minus_zero {K : Type*} [Field K] {w M : ℕ} {W : K⟦X⟧}
    (S : HeadSplit w W M) (l : ℕ) (h : S.lamM l = 0) : S.Bm l = S.B - S.X l := by
  simpa only [h, zero_smul, add_zero, HeadSplit.B] using S.minus l

private theorem clock_adjoint_eq {w : ℕ} (W : LambdaField⟦X⟧) (A : Block LambdaField w) :
    ClosedPath.adjoint (rhoRow w W) A = adj (gram w W) A :=
  CellWideGap.adjoint_eq_adj W A

private theorem edge_cut_set {m w p l : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h₁ : IsCut L p) (hl : IsCut L (l * p)) (hn : NoLaterRows m w ((l + 1) * p) L) :
    EdgeCutSet3W L w (1 * p) (l * p) := by
  refine ⟨by simpa only [one_mul] using h₁, hl, ?_⟩
  intro i k hi hi' hk
  rw [Nat.add_mul] at hn
  exact hn i k hi hi' hk

section Boards

variable {r p w M : ℕ} {PF PH : Profile (r + 1)}
  {hspan : Prof.span PH = Prof.span PF}

local notation "m" => Prof.span PF
local notation "LF" => Prof.properPaddedInverse PF
local notation "LH" => castBoard PH hspan
local notation "W" => bW m LH

/-- The two-sided cut data of a doubly free window on the two mate readings. -/
def HeadCuts (PH : Profile (r + 1)) (p w l : ℕ) : Prop :=
  let L := Prof.properPaddedInverse PH
  IsCut L (l * p) ∧ IsCut L (l * p + (w + 1)) ∧
    IsCut (antiT L) (l * p) ∧ IsCut (antiT L) (l * p + (w + 1))

private theorem cast_head_cuts {l : ℕ} (h : HeadCuts PH p w l) :
    IsCut LH (l * p) ∧ IsCut LH (l * p + (w + 1)) ∧
      IsCut (antiT LH) (l * p) ∧ IsCut (antiT LH) (l * p + (w + 1)) := by
  have hc (a : ℕ) : IsCut LH a ↔ IsCut (Prof.properPaddedInverse PH) a :=
    SkewRestorationClock.Compensation.isCut_cast hspan _ a
  have ht (a : ℕ) : IsCut (antiT LH) a ↔ IsCut (antiT (Prof.properPaddedInverse PH)) a := by
    unfold castBoard
    rw [SkewRestorationClock.Strip.antiT_cast, SkewRestorationClock.Compensation.isCut_cast]
  exact ⟨(hc _).mpr h.1, (hc _).mpr h.2.1, (ht _).mpr h.2.2.1, (ht _).mpr h.2.2.2⟩

private theorem weight_last : rhoRow w W (Fin.last w) = 1 := by
  obtain ⟨_, _, _, hL, h0, hlast, _, _⟩ := castBoardPair PH hspan
  obtain ⟨hT, h0T, _⟩ := board_antiT hL h0 hlast
  rw [rhoRow, Fin.val_last, Nat.sub_self, coeff_zero_eq_constantCoeff, bW, map_mul, map_mul,
    constantCoeff_jtSeries, constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0),
    constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T), mul_one, mul_one]

set_option maxHeartbeats 800000 in
-- The board derivative and the coefficient commutator use different matrix expressions.
/-- The real paired self error vanishes for every low input, including the constant input.
The fitted window comes from the span and its given index. -/
theorem paired_self {l : ℕ} (hm : m = M * p + w) (hp : 0 < p) (hl : l < M)
    (hcut0 : IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1)) (hc : HeadCuts PH p w l)
    {Z : Block LambdaField w} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (S : HeadSplit w W M) (hA : S.A = projOpOf Z jtSeries (unitU m LH jtSeries))
    (hAp : InitialCap (pB m LH 0 w) S.A) (hAm : InitialCap (pB m (antiT LH) 0 w) S.B)
    (hP : S.Bp l = pB m LH (l * p) w) (hQ : S.Bm l = pB m (antiT LH) (l * p) w)
    (hp0 : S.lamP l = 0) (hm0 : S.lamM l = 0) (u : Coeff LambdaField w) :
    selfError (S.A - S.B) (S.X l) u = 0 := by
  obtain ⟨_, _, _, hL, h0, hlast, _, _⟩ := castBoardPair PH hspan
  have hfit := Nat.mul_le_mul_right p hl.le
  have hwm : w < m := by rw [hm]; have := Nat.mul_pos (Nat.zero_lt_of_lt hl) hp; omega
  have h := twoMark_real_self hwm hL h0 hlast hcut0 (by omega : l * p + (w + 1) ≤ m + 1)
    (cast_head_cuts (hspan := hspan) hc) hZ S hA hAp hAm hP hQ hp0 hm0 (ofVec w u)
  convert h using 1
  simp only [HeadSplit.U, HeadSplit.V, HeadSplit.D, selfError, mulMat_eq_multiplication,
    coeffVec_ofVec, coeffVec_act, two_smul]
  noncomm_ring

set_option maxHeartbeats 800000 in
-- The four full-driver board readouts share dependent dimensions.
/-- A physical outgoing edge, on every sender column. The receiver may be represented by any
pair `A + Y`, `B - Y` with the actual positive rows, so this also applies at a covered start
where `Y = 0`. The geometric requirements are before-cuts and absence of later input in the
receiver's positive rows; no cut after the driver head or covered receiver is required. -/
theorem projected_edge {χ : Chart} {l : ℕ}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hm : m = M * p + w) (hp : 0 < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hl : 1 ≤ l) (hn : l + 1 < M)
    (hcut0 : IsCut LF (w + 1) ∧ IsCut (antiT LF) (w + 1) ∧
      IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1))
    (hcut1 : IsCut LF p ∧ IsCut (antiT LF) p ∧ IsCut LH p ∧ IsCut (antiT LH) p)
    (hc : HeadCuts PH p w l)
    (hrP : NoLaterRows m w ((l + 1) * p) LH) (hrM : NoLaterRows m w ((l + 1) * p) (antiT LH))
    (S : HeadSplit w W M) (hAp : InitialCap (pB m LH 0 w) S.A)
    (hAm : InitialCap (pB m (antiT LH) 0 w) S.B) (hdriver : FullDriverAgrees LF LH p S.A S.B)
    (hP : S.Bp l = pB m LH (l * p) w) (hQ : S.Bm l = pB m (antiT LH) (l * p) w)
    (hp0 : S.lamP l = 0) (hm0 : S.lamM l = 0) {Y : Block LambdaField w}
    (hyP : RowEq (pB m LH ((l + 1) * p) w) (S.A + Y))
    (hyM : RowEq (pB m (antiT LH) ((l + 1) * p) w) (S.B - Y))
    (u : Coeff LambdaField w) (hu : ClosedPath.rho (rhoRow w W) u = 0) :
    HasScalarImage (edgeError (S.A - S.B) 0 (S.X l) Y u) := by
  obtain ⟨cp, _, cm, _⟩ := cast_head_cuts (hspan := hspan) hc
  obtain ⟨cf, cg⟩ := mate_cuts_of_source_cuts PH PF hS.symm hc.1 hc.2.2.1
  have hnr := chart_source_noLaterRows ⟨hχ, hper⟩ hch PF 0 (by rw [SkewGluing.translate_zero])
    (j := l + 1) (by rwa [hspD])
  rw [hwid] at hnr
  have hu' : rhoRow w W ⬝ᵥ coeffVec w (ofVec w u) = 0 := by
    simpa only [coeffVec_ofVec, ClosedPath.rho] using hu
  have hpair := twoMark_edge_rowEq_of_full_driver hχ hper hch hS hspan hm hp hwid hspD hl hn hcut0
    (edge_cut_set hcut1.1 cf hnr.1) (edge_cut_set hcut1.2.1 cg hnr.2)
    (edge_cut_set hcut1.2.2.1 cp hrP) (edge_cut_set hcut1.2.2.2 cm hrM)
    hAp hAm hdriver (castBoard_weight_nonzero PH hspan) 0 0 0 0 W (ofVec w u) hu'
  simp only [zero_smul, add_zero, ← hP, ← hQ, split_plus_zero S l hp0,
    split_minus_zero S l hm0] at hpair
  exact edge_error_of_pair_rows (((edgeGen_receiver_rows hyP _ _ _).add''
    (edgeGen_receiver_rows hyM _ _ _)).symm'.trans' hpair)

/-- Data at a successor needed to test its projected exit, regardless of its first row. -/
def StopRows {d : ℕ} (L : Matrix (Fin (d + 1)) (Fin (d + 1)) LambdaField) (p w k : ℕ) : Prop :=
  NoLaterRows d w (k * p) L ∧ NoLaterRows d w (k * p) (antiT L) ∧
    (RowEq (pB d L (k * p) w) (pB d L 0 w) ∨
      RowEq (pB d (antiT L) (k * p) w) (pB d (antiT L) 0 w))

/-- At a covered successor the selected trial gives no-later-input bounds in both readings
and an initial-row comparison in one of them. No projection equality at the covered head
is assumed. -/
theorem covered_stop_rows {j r' : ℕ} {ω : MarkedInner} (hm : Prof.span PH = M * p + ω.width)
    (hp : 0 < p) (hwp : ω.width < p) (hj : 0 < j) (hjM : j < M)
    (hpred : IsDoublyFree PH p ω.width (j - 1)) (hcovered : ¬ IsDoublyFree PH p ω.width j)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrial PH ω p M r' a D)
    (hgP : GriddedBelow p p (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p p (ratioM PH (ω.compose (trialOuter r' M a D))))
    (hcP : IsFreeForward PH p ω.width j →
      IsCut (Prof.properPaddedInverse PH) (j * p + (ω.width + 1)))
    (hcM : IsFreeForward PH.rotate p ω.width j →
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (ω.width + 1))) :
    StopRows LH p ω.width j :=
  covered_stop_pair_rows_of_selected_trial PH hspan hm hp hwp hj hjM hpred hcovered
    T hgP hgM hcP hcM

set_option maxHeartbeats 800000 in
-- The source and mate blocks are compared in the transported board dimensions.
/-- The projected exit of a free sender with a native or covered successor. A single
native positive-row comparison at the stop gives the opposite one by subtraction of the
paired sums. Then `Y = 0` is legitimate in the paired derivative on every sender column. -/
theorem projected_stop {χ : Chart} {l : ℕ}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hm : m = M * p + w) (hp : 0 < p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hl : 1 ≤ l) (hn : l + 1 < M)
    (hcut0 : IsCut LF (w + 1) ∧ IsCut (antiT LF) (w + 1) ∧
      IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1))
    (hcut1 : IsCut LF p ∧ IsCut (antiT LF) p ∧ IsCut LH p ∧ IsCut (antiT LH) p)
    (hc : HeadCuts PH p w l) (hstop : StopRows LH p w (l + 1))
    (S : HeadSplit w W M) (hAp : InitialCap (pB m LH 0 w) S.A)
    (hAm : InitialCap (pB m (antiT LH) 0 w) S.B) (hdriver : FullDriverAgrees LF LH p S.A S.B)
    (hP : S.Bp l = pB m LH (l * p) w) (hQ : S.Bm l = pB m (antiT LH) (l * p) w)
    (hp0 : S.lamP l = 0) (hm0 : S.lamM l = 0)
    (u : Coeff LambdaField w) (hu : ClosedPath.rho (rhoRow w W) u = 0) :
    HasScalarImage (edgeError (S.A - S.B) 0 (S.X l) 0 u) := by
  obtain ⟨hyP, hyM⟩ := covered_stop_positive_rows_both hχ hper hch hS hspan hm hp
    (by omega : 1 ≤ M) hwid hspD (by omega : 1 ≤ l + 1) hn hAp hAm hstop.2.2 W 0 0
  simp only [zero_smul, add_zero] at hyP hyM
  exact projected_edge (hspan := hspan) hχ hper hch hS hm hp hwid hspD hl hn hcut0 hcut1 hc
    hstop.1 hstop.2.1 S hAp hAm hdriver hP hQ hp0 hm0 (Y := 0)
      (by simpa only [add_zero] using hyP) (by simpa only [sub_zero] using hyM) u hu

private theorem rank_of_ker {w : ℕ} {ω : LambdaField⟦X⟧}
    (hw : rhoRow w ω (Fin.last w) = 1) {X : Block LambdaField w}
    (h : ∀ v, ClosedPath.rho (rhoRow w ω) v = 0 → X *ᵥ v = 0) :
    X = vecMulVec (X *ᵥ Pi.single (Fin.last w) 1) (rhoRow w ω) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Coeff LambdaField w := Pi.single j 1 - rhoRow w ω j • Pi.single (Fin.last w) 1
  have hv : ClosedPath.rho (rhoRow w ω) v = 0 := by
    simp only [v, ClosedPath.rho, dotProduct_sub, dotProduct_smul, dotProduct_single_one, hw,
      smul_eq_mul, mul_one, sub_self]
  simpa only [v, Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_smul, Matrix.vecMulVec_mulVec,
    dotProduct_single_one, op_smul_eq_smul] using h v hv

set_option maxHeartbeats 800000 in
-- Normalize the rank-one factors in the two coefficient conventions.
/-- The deleted final head is not differentiated. The tied first response annihilates the
nonpivot inputs, so the reflected deviation at the last internal head has scalar image. -/
theorem deleted_exit (S : HeadSplit w W M)
    (href : S.X (M - 1) = -adj (gram w W) (S.X 1))
    (hfirst : ∀ v, ClosedPath.rho (rhoRow w W) v = 0 → S.X 1 *ᵥ v = 0)
    (u : Coeff LambdaField w) : edgeError (S.A - S.B) 0 (S.X (M - 1)) 0 u = 0 := by
  refine ClosedPath.exit_zero_of_scalar_sender ?_ u
  have hG := isUnit_det_gram (w := w) (castBoard_weight_nonzero PH hspan)
  rw [href, rank_of_ker (weight_last (hspan := hspan)) hfirst]
  intro v
  rw [adj, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, ← gram_mulVec_e0 W,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec,
    Matrix.vecMulVec_mul, Matrix.neg_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← neg_smul]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 800000 in
-- Restrict the full-series output only after using the cut after the first head.
/-- At a free first head, the full compensated first response and the after-cut show
that the deviation kills the nonpivot drivers. -/
theorem first_deviation_kills {S : HeadSplit w W M} (hm : m = M * p + w) (hM : 1 < M)
    (hc : HeadCuts PH p w 1) (hdriver : FullDriverAgrees LF LH p S.A S.B)
    (hP : S.Bp 1 = pB m LH (1 * p) w) (hLam : S.lamP 1 = 0)
    (v : Coeff LambdaField w) (hv : ClosedPath.rho (rhoRow w W) v = 0) :
    S.X 1 *ᵥ v = 0 := by
  have hfit : p + (w + 1) ≤ m + 1 := by
    have h := Nat.mul_le_mul_right p hM.le
    simp only [one_mul] at h
    omega
  have hcut := (cast_head_cuts (hspan := hspan) hc).2.1
  rw [one_mul] at hcut hP
  obtain ⟨_, _, _, _, hd⟩ := hdriver
  let u := bSeries W w v * W⁻¹
  have hz := (hd v hv).2.2.1
  change Zmat (projOp m LH jtSeries) u p (w + 1) = mulMat w (ofVec w (S.A *ᵥ v)) at hz
  rw [zmat_eq_act_blk _ _ hfit
    (fun i k _ hi hk => SkewRestorationClock.Cell.ext_eq_zero_of_cutAt
      (cutAt_projOp_of_isCut LH jtSeries hcut) hi hk),
    act, coeffVec_compensated_driver (castBoard_weight_nonzero PH hspan)] at hz
  have hresp : pB m LH p w *ᵥ v = S.A *ᵥ v := by
    ext i
    have hh := congrArg (fun T : Block LambdaField w => T i 0) hz
    simpa only [mulMat_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, coeff_ofVec_fin]
      using hh
  rw [← hP, split_plus_zero S 1 hLam, Matrix.add_mulVec] at hresp
  exact add_left_cancel (hresp.trans (add_zero _).symm)

private theorem reflect_head_pair
    {i : ℕ} (hm : m = M * p + w) (hiM : i ≤ M)
    (hc : HeadCuts PH p w i) (hd : HeadCuts PH p w (M - i)) :
    pB m LH ((M - i) * p) w = adj (gram w W) (pB m (antiT LH) (i * p) w) := by
  have hfit : i * p + (w + 1) + (M - i) * p = m + 1 := by
    have e := congrArg (· * p) (show i + (M - i) = M by omega)
    rw [Nat.add_mul] at e
    omega
  obtain ⟨_, _, _, hL, h0, hlast, _, _⟩ := castBoardPair PH hspan
  obtain ⟨hT, h0T, _⟩ := board_antiT hL h0 hlast
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]
    exact one_ne_zero
  have hT' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]
    exact one_ne_zero
  obtain ⟨_, _, cT, cT'⟩ := cast_head_cuts (hspan := hspan) hc
  obtain ⟨dP, dP', dT, dT'⟩ := cast_head_cuts (hspan := hspan) hd
  exact blk_projOp_adj_antiT hfit dP dP' dT dT' cT cT' hU hT'

private theorem cast_corner_pair (d : ℕ) (e : Prof.span PH = d) (j : ℕ) :
    BothCornersZeroAt PH p w j ↔
      corner (pB d (castBoard PH e) (j * p) w) = 0 ∧
        corner (pB d (antiT (castBoard PH e)) (j * p) w) = 0 := by
  subst d
  rfl

/-- The two zero corners are preserved when reversing a doubly cut pair. -/
theorem reflect_zero_corners {i : ℕ} (hm : Prof.span PH = M * p + w) (hiM : i ≤ M)
    (hc : HeadCuts PH p w i) (hd : HeadCuts PH p w (M - i)) (hz : BothCornersZeroAt PH p w i) :
    BothCornersZeroAt PH p w (M - i) := by
  have h₁ := reflect_head_pair (PF := PH) (hspan := rfl) hm hiM hc hd
  have h₂ := reflect_head_pair (PF := PH) (hspan := rfl) hm (by omega : M - i ≤ M) hd
  have e : M - (M - i) = i := by omega
  specialize h₂ (e.symm ▸ hc)
  rw [e] at h₂
  have hw := castBoard_weight_nonzero PH rfl
  obtain ⟨hzP, hzM⟩ := (cast_corner_pair (p := p) (w := w) (Prof.span PH) rfl i).mp hz
  apply (cast_corner_pair (p := p) (w := w) (Prof.span PH) rfl (M - i)).mpr
  constructor
  · rw [h₁, corner_adj hw, hzM]
  · rw [h₂, corner_adj hw] at hzP
    exact hzP

end Boards

section Interval

variable {K : Type*} [Field K] [IsFormallyReal K] {w M : ℕ}

/-- Close a maximal interval with the exit of its reflected interval. Interior edges are read
in both directions by using the observations at the two physical positions. -/
theorem upper_zero_of_reflected_interval {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G : Block K w} (hG : ClosedPath.adjoint weight G = -G)
    (X : ℕ → Block K w) (E : ℕ → Prop)
    (hreflect : ∀ i ≤ M, X (M - i) = -ClosedPath.adjoint weight (X i))
    (hmirror : ∀ i ≤ M, E i → E (M - i))
    (hcorner : ∀ i, E i → X i 0 (Fin.last w) = 0)
    (hself : ∀ i, E i → ∀ u, selfError G (X i) u = 0)
    (hout : ∀ i, E i → E (i + 1) → ∀ u, ClosedPath.rho weight u = 0 →
      HasScalarImage (edgeError G 0 (X i) (X (i + 1)) u))
    (hexit : ∀ i, E i → ¬ E (i + 1) → ∀ u, ClosedPath.rho weight u = 0 →
      HasScalarImage (edgeError G 0 (X i) 0 u))
    {a n : ℕ} (ha : 1 ≤ a) (hb : a + n < M)
    (hinterval : ∀ i, a ≤ i → i ≤ a + n → E i)
    (hleft : ¬ E (a - 1)) (hright : ¬ E (a + n + 1)) :
    ∀ i, a ≤ i → i ≤ a + n → ∀ r c, r ≤ c → X i r c = 0 := by
  let Z (i : Fin (n + 3)) : Block K w :=
    if 0 < i.val ∧ i.val < n + 2 then X (a + (i.val - 1)) else 0
  have hZ (i : Fin (n + 3)) (hi : 0 < i.val) (hi' : i.val < n + 2) :
      Z i = X (a + (i.val - 1)) := ite_eq_left ⟨hi, hi'⟩
  have h0 : Z 0 = 0 := by simp [Z]
  have hn : Z (Fin.last (n + 2)) = 0 := by simp [Z]
  have hz (i : Fin (n + 3)) : Z i 0 (Fin.last w) = 0 := by
    by_cases h : 0 < i.val ∧ i.val < n + 2
    · rw [hZ i h.1 h.2]
      exact hcorner _ (hinterval _ (by omega) (by omega))
    · simp only [Z, ite_eq_right h, Matrix.zero_apply]
  have hs (i : Fin (n + 3)) (u : Coeff K w) : selfError G (Z i) u = 0 := by
    by_cases h : 0 < i.val ∧ i.val < n + 2
    · rw [hZ i h.1 h.2]
      exact hself _ (hinterval _ (by omega) (by omega)) u
    · rw [show Z i = 0 from ite_eq_right h]
      simp [selfError]
  have he : ¬ E (M - a + 1) := by
    intro h
    have h' := hmirror (M - a + 1) (by omega) h
    rw [show M - (M - a + 1) = a - 1 by omega] at h'
    exact hleft h'
  have upper := ClosedPath.free_run_upper_zero hw hG Z h0 hn hz
    (fun i u => ⟨0, by rw [hs, zero_smul]⟩) ?_ ?_ ?_
  · intro i hi hi' r c hrc
    let j : Fin (n + 3) := ⟨i - a + 1, by omega⟩
    have hj : Z j = X i := by
      rw [hZ j (by dsimp [j]; omega) (by dsimp [j]; omega)]
      dsimp [j]
      congr 1
      omega
    simpa only [hj] using upper j r c hrc
  · intro u hu
    rw [hZ _ (by simp) (by simp), show a + ((Fin.succ (0 : Fin (n + 2))).val - 1) = a by simp]
    rw [← hreflect a (by omega)]
    exact hexit (M - a) (hmirror a (by omega) (hinterval a le_rfl (by omega))) he u hu
  · intro u hu
    rw [hZ _ (by simp) (by simp), show a + ((Fin.last (n + 1)).castSucc.val - 1) = a + n by simp]
    exact hexit (a + n) (hinterval _ (by omega) le_rfl) hright u hu
  · intro i h₀ hₙ u hu
    have hi : 0 < i.val := Nat.pos_of_ne_zero (fun e => h₀ (Fin.ext e))
    have hi' : i.val < n + 1 := by
      have hne : i.val ≠ n + 1 := fun e => hₙ (Fin.ext e)
      omega
    rw [hZ i.castSucc hi (by simp),
      hZ i.succ (by simp) (by simpa using Nat.succ_lt_succ hi')]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
    have e₁ := hinterval (a + (i.val - 1)) (by omega) (by omega)
    have e₂ := hinterval (a + i.val) (by omega) (by omega)
    have en : a + (i.val - 1) + 1 = a + i.val := by omega
    have er : M - (a + i.val) + 1 = M - (a + (i.val - 1)) := by omega
    constructor
    · have h := hout (a + (i.val - 1)) e₁ (en.symm ▸ e₂) u hu
      rwa [en] at h
    · rw [← hreflect (a + i.val) (by omega), ← hreflect (a + (i.val - 1)) (by omega), ← er]
      exact hout (M - (a + i.val)) (hmirror _ (by omega) e₂)
        (er.symm ▸ hmirror _ (by omega) e₁) u hu

end Interval

section ChartRun

variable {r p w M : ℕ} {PF PH : Profile (r + 1)} {hspan : Prof.span PH = Prof.span PF}

local notation "m" => Prof.span PF
local notation "LF" => Prof.properPaddedInverse PF
local notation "LH" => castBoard PH hspan
local notation "W" => bW m LH

/-- The internal doubly free zero-corner set. A nonspanning neutral reference can be used
throughout this set, including at any members already equal to the reference. -/
def ZeroCornerFree (PH : Profile (r + 1)) (p w M j : ℕ) : Prop :=
  1 ≤ j ∧ j < M ∧ IsDoublyFree PH p w j ∧ BothCornersZeroAt PH p w j

/-- Every zero-corner doubly free head belongs to a maximal such interval. The stop at
index `M` is allowed, so the corresponding interval can reach the last internal head. -/
theorem exists_zero_corner_interval {j : ℕ} (hj : ZeroCornerFree PH p w M j) :
    ∃ b n, b ≤ j ∧ j ≤ b + n ∧
      (∀ i, b ≤ i → i ≤ b + n → ZeroCornerFree PH p w M i) ∧
        ¬ ZeroCornerFree PH p w M (b - 1) ∧ ¬ ZeroCornerFree PH p w M (b + n + 1) := by
  let E := ZeroCornerFree PH p w M
  have hright : ¬ E M := fun h => (Nat.lt_irrefl M) h.2.1
  have hleft : ¬ E (j - j) := fun h => by have := h.1; omega
  obtain ⟨k, hjk, _, hk, hR⟩ := exists_first_run_stop (Q := E) hj hj.2.1.le hright
  obtain ⟨l, hl₀, hlj, hl, hL⟩ :=
    exists_first_run_stop (Q := fun l => E (j - l)) (i := 0) (b := j)
      (by simpa only [Nat.sub_zero] using hj) (Nat.zero_le _) hleft
  let b := j - (l - 1)
  let n := k - 1 - b
  have hb : b ≤ j := by dsimp [b]; omega
  have hn : b + n = k - 1 := by dsimp [n]; omega
  refine ⟨b, n, hb, by omega, ?_, ?_, ?_⟩
  · intro i hbi hik
    by_cases hji : j ≤ i
    · exact hR i hji (by omega)
    · have hi : j - i < l := by dsimp [b] at hbi; omega
      simpa only [show j - (j - i) = i by omega] using hL (j - i) (Nat.zero_le _) hi
  · rwa [show b - 1 = j - l by dsimp [b]; omega]
  · rwa [show b + n + 1 = k by omega]

set_option maxHeartbeats 1200000 in
-- A single split supplies the common gauge at every head and its reflected partner.
/-- A maximal interval of zero-corner doubly free heads has zero upper deviation from the
common neutral pair. The only input at a nonterminal stop is its physical positive-row data. -/
theorem upper_zero_of_doubly_free_interval {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    (hm : m = M * p + w) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hcuts : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p w j → HeadCuts PH p w j)
    {Z : Block LambdaField w} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ) (hZ0 : corner Z = 0)
    (hAp : InitialCap (pB m LH 0 w) (projOpOf Z jtSeries (unitU m LH jtSeries)))
    (hAm : InitialCap (pB m (antiT LH) 0 w)
      (adj (gram w W) (projOpOf Z jtSeries (unitU m LH jtSeries))))
    (hdriver : FullDriverAgrees LF LH p (projOpOf Z jtSeries (unitU m LH jtSeries))
      (adj (gram w W) (projOpOf Z jtSeries (unitU m LH jtSeries))))
    (hstop : ∀ j, ZeroCornerFree PH p w M j → j + 1 < M → ¬ ZeroCornerFree PH p w M (j + 1) →
      StopRows LH p w (j + 1))
    {a n : ℕ} (hinterval : ∀ j, a ≤ j → j ≤ a + n → ZeroCornerFree PH p w M j)
    (hleft : ¬ ZeroCornerFree PH p w M (a - 1)) (hright : ¬ ZeroCornerFree PH p w M (a + n + 1)) :
    let A := projOpOf Z jtSeries (unitU m LH jtSeries)
    let B := adj (gram w W) A
    ∀ j, a ≤ j → j ≤ a + n → ∀ r c, r ≤ c →
      pB m LH (j * p) w r c = A r c ∧ pB m (antiT LH) (j * p) w r c = B r c := by
  intro A B
  have ha := (hinterval a le_rfl (by omega)).1
  have hb := (hinterval (a + n) (by omega) le_rfl).2.1
  obtain ⟨_, _, _, hp, hwp⟩ := hχ.span_data hch
  rw [hwid] at hwp
  have hspanH := hspan.trans hm
  have hd (j : ℕ) (hj : j ≤ M) (h : IsDoublyFree PH p w j) : IsDoublyFree PH p w (M - j) :=
    ⟨(isFreeForward_rotate_iff hspanH hj).mp h.2,
      (isFreeForward_rotate_iff hspanH (Nat.sub_le ..)).mpr (by
        simpa only [show M - (M - j) = j by omega] using h.1)⟩
  have hgeom (j : ℕ) (h : ZeroCornerFree PH p w M j) : HeadCuts PH p w j :=
    hcuts j h.1 h.2.1 h.2.2.1
  have hmirror (j : ℕ) (hj : j ≤ M) (h : ZeroCornerFree PH p w M j) :
      ZeroCornerFree PH p w M (M - j) := by
    have h' := hd j hj h.2.2.1
    refine ⟨by have := h.2.1; omega, by have := h.1; omega, h', ?_⟩
    exact reflect_zero_corners hspanH hj (hgeom j h)
      (hcuts _ (by have := h.2.1; omega) (by have := h.1; omega) h') h.2.2.2
  have hchap : span PF.cells = (M - 1 + 1) * p + w := by
    rw [Prof.span_cells]
    change m = _
    rwa [show M - 1 + 1 = M by omega]
  obtain ⟨⟨f₀, g₀⟩, ⟨f₁, g₁⟩, _, _⟩ :=
    chart_source_end_cuts_of_lt (P₂ := PF) rfl hχ.1 hch hχ.2 hwid hp (by omega) hwp hchap
  have hcast (d : ℕ) (e : Prof.span PH = d) (k : ℕ) :
      IsCut (Prof.properPaddedInverse PH) k ∧ IsCut (antiT (Prof.properPaddedInverse PH)) k →
      IsCut (castBoard PH e) k ∧ IsCut (antiT (castBoard PH e)) k := by
    subst d
    exact id
  obtain ⟨h0, h1, _, _⟩ :=
    chart_source_end_cuts_of_lt hS hχ.1 hch hχ.2 hwid hp (by omega) hwp hchap
  have hcut0 := hcast m hspan _ h0
  have hcut1 := hcast m hspan _ h1
  have hW := castBoard_weight_nonzero PH hspan
  obtain ⟨S, hA, hblocks, _, _, hr⟩ := twoMark_headSplit hχ.1 hχ.2 hch hS hspan hm
    (by omega) (by omega) hwid hspD (IsDoublyFree PH p w) (fun j _ hj => hd j hj.le)
    (fun j hj hjM hf => cast_head_cuts (hspan := hspan) (hcuts j hj hjM hf)) A hAp hAm
  have hB : S.B = B := congrArg (adj (gram w W)) hA
  have hCapP : InitialCap (pB m LH 0 w) S.A := hA.symm ▸ hAp
  have hCapM : InitialCap (pB m (antiT LH) 0 w) S.B := hB.symm ▸ hAm
  have hDriver : FullDriverAgrees LF LH p S.A S.B := by rwa [hA, hB]
  have hAz : corner S.A = 0 := by
    obtain ⟨_, _, _, hL, hz, _, _, _⟩ := castBoardPair PH hspan
    have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
      rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 hz)]
      exact one_ne_zero
    rw [hA, local_projOpOf_corner hU, hZ0, mul_zero]
  have hPhys (j : ℕ) (h : ZeroCornerFree PH p w M j) :=
    hblocks j h.1 h.2.1 h.2.2.1
  have hLam (j : ℕ) (h : ZeroCornerFree PH p w M j) : S.lamP j = 0 ∧ S.lamM j = 0 := by
    obtain ⟨hP, hQ⟩ := hPhys j h
    obtain ⟨hzP, hzQ⟩ := (cast_corner_pair (p := p) (w := w) m hspan j).mp h.2.2.2
    exact ⟨lamP_eq_of_corners hW S j hAz (hP.symm ▸ hzP),
      lamM_eq_of_corners hW S j hAz (hQ.symm ▸ hzQ)⟩
  let _ := complete_letter_field_formally_real
  have hUpper := upper_zero_of_reflected_interval (weight_last (hspan := hspan) (w := w))
    (by rw [clock_adjoint_eq]; exact S.adj_D hW) S.X (ZeroCornerFree PH p w M)
    (by simpa only [clock_adjoint_eq] using hr) hmirror (fun j _ => S.corner_X j)
    (fun j h => paired_self hm (by omega) h.2.1 hcut0 (hgeom j h) hZ S hA hCapP hCapM
      (hPhys j h).1 (hPhys j h).2 (hLam j h).1 (hLam j h).2) ?_ ?_
    ha hb hinterval hleft hright
  · intro j hj hj' r c hrc
    have h := hinterval j hj hj'
    obtain ⟨hP, hQ⟩ := hPhys j h
    obtain ⟨hp0, hm0⟩ := hLam j h
    rw [← hP, ← hQ, split_plus_zero S j hp0, split_minus_zero S j hm0, Matrix.add_apply,
      Matrix.sub_apply, hUpper j hj hj' r c hrc, add_zero, sub_zero, hA, hB]
    exact ⟨rfl, rfl⟩
  · intro j hj hn u hu
    obtain ⟨_, cP, _, cM⟩ := cast_head_cuts (hspan := hspan) (hgeom (j + 1) hn)
    obtain ⟨hP, hQ⟩ := hPhys (j + 1) hn
    obtain ⟨hp0, hm0⟩ := hLam (j + 1) hn
    have hyP := hP.symm.trans (split_plus_zero S (j + 1) hp0)
    have hyM := hQ.symm.trans (split_minus_zero S (j + 1) hm0)
    exact projected_edge hχ.1 hχ.2 hch hS hm (by omega) hwid hspD hj.1 hn.2.1
      ⟨f₀, g₀, hcut0⟩ ⟨f₁, g₁, hcut1⟩ (hgeom j hj) (noLaterRows_of_cut cP)
      (noLaterRows_of_cut cM) S hCapP hCapM hDriver (hPhys j hj).1 (hPhys j hj).2
      (hLam j hj).1 (hLam j hj).2 (Y := S.X (j + 1))
      (fun r _ c => congrArg (fun T : Block LambdaField w => T r c) hyP)
      (fun r _ c => congrArg (fun T : Block LambdaField w => T r c) hyM) u hu
  · intro j hj hn u hu
    by_cases h : j + 1 < M
    · exact projected_stop hχ.1 hχ.2 hch hS hm (by omega) hwid hspD hj.1 h
        ⟨f₀, g₀, hcut0⟩ ⟨f₁, g₁, hcut1⟩ (hgeom j hj) (hstop j hj h hn)
        S hCapP hCapM hDriver (hPhys j hj).1 (hPhys j hj).2 (hLam j hj).1 (hLam j hj).2 u hu
    · have he : j = M - 1 := by have := hj.2.1; omega
      have hf : ZeroCornerFree PH p w M 1 := by
        simpa only [show M - j = 1 by omega] using hmirror j hj.2.1.le hj
      rw [he, deleted_exit S (hr 1 (by omega)) (first_deviation_kills hm (by omega)
        (hgeom 1 hf) hDriver (hPhys 1 hf).1 (hLam 1 hf).1) u]
      exact fun v => ⟨0, by rw [Matrix.zero_mulVec, zero_smul]⟩

set_option maxHeartbeats 800000 in
-- The width and board span in the spanning and covered readouts are presented differently.
/-- Before the deleted cap, a maximal zero-corner interval stops either at a spanning pair
or at a covered start. The latter needs only the strict low prefix of each selected ratio. -/
theorem stop_rows_of_selected_trial {χ : Chart} {ω : MarkedInner} {r' : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = M * p + ω.width) (hspD : span χ.D = M)
    (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrial PH ω p M r' a D)
    (hgP : GriddedBelow p p (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p p (ratioM PH (ω.compose (trialOuter r' M a D))))
    (hcP : ∀ k, 1 ≤ k → k < M → IsFreeForward PH p ω.width k →
      IsCut (Prof.properPaddedInverse PH) (k * p) ∧
        IsCut (Prof.properPaddedInverse PH) (k * p + (ω.width + 1)))
    (hcM : ∀ k, 1 ≤ k → k < M → IsFreeForward PH.rotate p ω.width k →
      IsCut (antiT (Prof.properPaddedInverse PH)) (k * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (k * p + (ω.width + 1)))
    {j : ℕ} (hj : ZeroCornerFree PH p ω.width M j) (hn : j + 1 < M)
    (hstop : ¬ ZeroCornerFree PH p ω.width M (j + 1)) :
    StopRows LH p ω.width (j + 1) := by
  obtain ⟨_, _, _, hp, hwp⟩ := hχ.span_data hch
  have hd (d : ℕ) (e : Prof.span PH = d) :
      StopRows (Prof.properPaddedInverse PH) p ω.width (j + 1) →
        StopRows (castBoard PH e) p ω.width (j + 1) := by
    subst d
    exact id
  have hpos : 1 ≤ j + 1 := Nat.succ_pos j
  by_cases hf : IsDoublyFree PH p ω.width (j + 1)
  · have hz : ¬ BothCornersZeroAt PH p ω.width (j + 1) :=
      fun hz => hstop ⟨hpos, hn, hf, hz⟩
    have hc := hcP _ hpos hn hf.1
    have hc' := hcM _ hpos hn hf.2
    have hfit : (j + 1) * p + (ω.width + 1) ≤ Prof.span PH + 1 := by
      have := Nat.mul_le_mul_right p hn.le
      omega
    apply hd m hspan
    rw [hwid] at hc hc' hz hfit hw ⊢
    exact spanning_stop_rows_of_chart hχ hch hS hω hper hwid hwin hw hpos
      (by rwa [hspD]) hfit hc.1 hc.2 hc'.1 hc'.2 hz
  · exact covered_stop_rows (hspan := hspan) hm (by omega) (by rwa [hwid])
      hpos hn (by simpa only [Nat.add_sub_cancel] using hj.2.2.1) hf T hgP hgM
      (fun hf => (hcP _ hpos hn hf).2) (fun hf => (hcM _ hpos hn hf).2)

/-- A nonspanning reference and the cap table of the mark to which it belongs. -/
structure NeutralReference (PH : Profile (r + 1)) (p w M : ℕ) where
  /-- The table's attachment case. -/
  cs : AttachCase
  /-- The first attachment label. -/
  s : ℕ
  /-- The second attachment label. -/
  t : ℕ
  /-- The common row flags. -/
  R : Finset ℕ
  /-- The common column flags. -/
  C : Finset ℕ
  /-- The base table is valid. -/
  base : IsBase cs s t R C
  /-- Initial cap flags. -/
  initial : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1
  /-- Final cap flags. -/
  terminal : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0
  /-- Both neutral choices on this table. -/
  neutral : ∀ x : ℤ, (x = 0 ∨ x = 1) →
    ∃ (Z : Block LambdaField w) (CZ IZ : Finset (Fin (w + 1))),
      IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C x x
  /-- The chosen nonspanning padded inverse. -/
  Z : Block LambdaField w
  /-- The column flags of the reference. -/
  CZ : Finset (Fin (w + 1))
  /-- The row flags of the reference. -/
  IZ : Finset (Fin (w + 1))
  /-- The reference is the padded inverse on its flags. -/
  inverse : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ
  /-- The reference realizes one of the two neutral alternatives. -/
  slot : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 0 0 ∨
    (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R C 1 1
  /-- The reference has zero corner. -/
  zero_corner : corner Z = 0

set_option maxHeartbeats 1600000 in
-- Both trial ratios, the free cuts, and the neutral cap table enter the same lifted comparison.
/-- The actual chart-mate interval satisfies the upper closed-path conclusion. The reference
is chosen at its first head; the whole-input first response and the covered stops are
generated from the same trial. If the greatest head is doubly free, the strict calibration
prefix is sufficient, without first extending the ratios over that head. -/
theorem upper_zero_of_selected_trial_interval {χ : Chart} {ω : MarkedInner} {t r' : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ k < PF.cells.card, ThmPitchAt k) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hspD : span χ.D = M)
    (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p M t r' a D)
    {b n : ℕ} (hinterval : ∀ j, b ≤ j → j ≤ b + n → ZeroCornerFree PH p ω.width M j)
    (hleft : ¬ ZeroCornerFree PH p ω.width M (b - 1))
    (hright : ¬ ZeroCornerFree PH p ω.width M (b + n + 1)) :
    let L := castBoard PH hspan
    ∃ ref : NeutralReference PH p ω.width M,
      let A := projOpOf ref.Z jtSeries (unitU m L jtSeries)
      let B := adj (gram ω.width (bW m L)) A
      ∀ j, b ≤ j → j ≤ b + n → HeadCuts PH p ω.width j ∧
        ∀ r c, r ≤ c →
          pB m L (j * p) ω.width r c = A r c ∧ pB m (antiT L) (j * p) ω.width r c = B r c := by
  intro L
  obtain ⟨hspanF, _, hM, hp, hwp⟩ := hχ.span_data hch
  rw [hspD] at hspanF hM
  have hms : m = M * p + χ.ω.width := Prof.span_cells.symm.trans hspanF
  have hm : m = M * p + ω.width := by rwa [hwid]
  have hsm := hspan.trans hm
  have hKspan : span ω.E = p + χ.ω.width := by
    have h := hω.1.span_eq
    rw [hper, hwid] at h
    exact_mod_cast h
  have cutsP (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsFreeForward PH p ω.width j) :
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (ω.width + 1)) := by
    have hSch : cellSchur PH.cells = cellSchur PF.cells := by
      simpa only [cellSchur_cells] using hS.symm
    have hc := freeHeadCuts_of_chart_mate ih hχ hch rfl hD PH.isConnectedSkew_cells hSch PH
      translate_zero.symm hω hper hKspan hwin hj (by rwa [hspD]) (by rwa [← hwid])
    rwa [← hwid] at hc
  have cutsM (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsFreeForward PH.rotate p ω.width j) :
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (ω.width + 1)) := by
    obtain ⟨c₁, c₂⟩ := cutsP (M - j) (by omega) (by omega)
      ((isFreeForward_rotate_iff hsm hjM.le).mp hf)
    have e : j * p + (M - j) * p = M * p := by
      rw [← Nat.add_mul, show j + (M - j) = M by omega]
    constructor
    · apply Ribbon.isCut_antiT_of _ (by omega)
      rwa [show Prof.span PH + 1 - j * p = (M - j) * p + (ω.width + 1) by omega]
    · apply Ribbon.isCut_antiT_of _ (by omega)
      rwa [show Prof.span PH + 1 - (j * p + (ω.width + 1)) = (M - j) * p by omega]
  have hcuts (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsDoublyFree PH p ω.width j) :
      HeadCuts PH p ω.width j :=
    ⟨(cutsP j hj hjM hf.1).1, (cutsP j hj hjM hf.1).2,
      (cutsM j hj hjM hf.2).1, (cutsM j hj hjM hf.2).2⟩
  obtain ⟨hb, hbM, hf, hz⟩ := hinterval b le_rfl (by omega)
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hcuts b hb hbM hf
  have hfit : b * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have h := Nat.mul_le_mul_right p hbM.le
    rw [hwid] at hsm
    omega
  obtain ⟨cs, s, u, R, C, hbC, hI, hT, hboth, Z, CZ, IZ, hZ, hslot, hZ0⟩ :=
    neutral_reference_of_zero_pair hχ hch PF PH hS translate_zero.symm hω hper hwid hwin
      (by rwa [← hwid]) hb (by rwa [hspD]) hfit c₁ (by rwa [← hwid]) c₃ (by rwa [← hwid])
      (by rwa [← hwid])
  rw [hspD] at hT
  let ref₀ : NeutralReference PH p χ.ω.width M :=
    ⟨cs, s, u, R, C, hbC, hI, hT, hboth, Z, CZ, IZ, hZ, hslot, hZ0⟩
  let ref : NeutralReference PH p ω.width M := hwid.symm ▸ ref₀
  let A := projOpOf ref.Z jtSeries (unitU m L jtSeries)
  let B := adj (gram ω.width (bW m L)) A
  have hreg : IsDoublyFree PH p ω.width t ∨
      GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' M a D))) ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' M a D))) := by
    by_cases hfree : IsDoublyFree PH p ω.width t
    · exact Or.inl hfree
    · apply Or.inr
      refine lem_free_action_gridded_of_covered_layout_K hS hχ.1 hch hχ.2 hwid.symm hspD
        ih hω hper rfl hwin T.t_pos T.max_exists T.greatest T.layout T.childData T.children T.gridP
        T.gridM T.extendsP T.extendsM ?_
      by_cases hp : IsFreeForward PH p ω.width t
      · exact Or.inr (Classical.not_not.mp (fun hn => hfree ⟨hp, hn⟩))
      · exact Or.inl (Classical.not_not.mp hp)
  have hDfull : FullDriverAgrees LF L p A B :=
    full_driver_agrees_of_trial_prefixes hχ.1 hχ.2 hch hS hspan hms hspD ih hω hper hwid hwin
      T hreg ref.base ref.initial ref.terminal ref.neutral ref.inverse ref.slot
  have hchap : span PF.cells = (M - 1 + 1) * p + ω.width := by
    rw [Prof.span_cells]
    change m = _
    rwa [show M - 1 + 1 = M by omega]
  obtain ⟨⟨p₀, m₀⟩, _, _, _⟩ := chart_source_end_cuts_of_lt hS hχ.1 hch hχ.2 hwid.symm hp
    (by omega) (by rwa [hwid]) hchap
  have hFlags := (neutral_between ref.base)
  have hBetween : BetweenCaps (headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0)
      (headLists (wordX PH.cells) (wordY PH.cells) p ω.width M)
      (ref.IZ.image Fin.val, ref.CZ.image Fin.val) := by
    rw [ref.initial, ref.terminal]
    rcases ref.slot with h | h
    · rw [h]
      exact hFlags.1
    · rw [h]
      exact hFlags.2
  have caps (d : ℕ) (e : Prof.span PH = d) :
      let Q := castBoard PH e
      let A' := projOpOf ref.Z jtSeries (unitU d Q jtSeries)
      InitialCap (pB d Q 0 ω.width) A' ∧
        InitialCap (pB d (antiT Q) 0 ω.width) (adj (gram ω.width (bW d Q)) A') := by
    subst d
    exact paired_initial_caps_of_neutral_flags PH hsm.symm (Nat.mul_pos (by omega) (by omega))
      p₀ m₀ ref.inverse hBetween
  have hpref : p ≤ t * p + 1 := by
    have h := Nat.mul_le_mul_right p T.t_pos
    rw [one_mul] at h
    omega
  have hUpper := upper_zero_of_doubly_free_interval (hspan := hspan) hχ hch hS hm hwid.symm hspD
    hcuts ref.inverse ref.zero_corner (caps m hspan).1 (caps m hspan).2 hDfull
    (fun _ hj hn hk => stop_rows_of_selected_trial (hspan := hspan) hχ hch hS hsm hspD hω hper hwid
      hwin hw T.trial (T.gridP.mono hpref) (T.gridM.mono hpref) cutsP cutsM hj hn hk)
    hinterval hleft hright
  refine ⟨ref, fun j hj hj' => ⟨?_, hUpper j hj hj'⟩⟩
  obtain ⟨hj₀, hjM, hf, _⟩ := hinterval j hj hj'
  exact hcuts j hj₀ hjM hf

end ChartRun

end SkewRestorationTensor.ExceptionalHeadObservations
