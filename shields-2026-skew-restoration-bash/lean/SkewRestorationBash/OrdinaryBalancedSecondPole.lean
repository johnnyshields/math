/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.OrdinaryNoTailsPanelRead
import SkewRestorationBash.OrdinaryNoTailsPanelAffine
import SkewRibbonRecognition.Cofaces.KeyedChart

/-!
# The occupied and regular original heads at the spanning-zero pole

The head is the full square submatrix on the two actual retained lists of a
cut window. Missing endpoints or a literal proper square cut make the complete
inverse regular at the top raw. Otherwise the affine corner reads the selected
pole from the same lists and gives the full cleared tensor in the actual cap gauge.
This supplies the residue observation for `rs:balanced-calibration`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters)
open Polynomial

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "Mat" K => Matrix Seat Seat K
local notation "aLow" => livePhysicalLowerLetters w
local notation "incl" => (algebraMap Low Kphys)

private def orderedRows {n : ℕ} (B : BiasBoard w n) : Fin n ↪ Seat :=
  ⟨B.rows, B.rows_strict.injective⟩

private def orderedCols {n : ℕ} (B : BiasBoard w n) : Fin n ↪ Seat :=
  ⟨B.cols, B.cols_strict.injective⟩

private def borderOrder (n : ℕ) (last : Bool) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  let e : Fin n ⊕ Unit ≃ Option (Fin n) :=
    { toFun := Sum.elim some (fun _ => none)
      invFun := fun
        | none => Sum.inr ()
        | some i => Sum.inl i
      left_inv := fun x => by cases x with | inl x => rfl | inr x => cases x; rfl
      right_inv := fun x => by cases x <;> rfl }
  e.trans (bif last then finSuccEquivLast.symm else (finSuccEquiv n).symm)

private theorem borderOrder_last_inl {n : ℕ} (i : Fin n) :
    borderOrder n true (Sum.inl i) = i.castSucc := by
  change finSuccEquivLast.symm (some i) = _
  rw [finSuccEquivLast_symm_some]

private theorem borderOrder_first_inl {n : ℕ} (i : Fin n) :
    borderOrder n false (Sum.inl i) = i.succ := by
  change (finSuccEquiv n).symm (some i) = _
  rw [finSuccEquiv_symm_some]

private theorem borderOrder_last_anchor (n : ℕ) :
    borderOrder n true (Sum.inr ()) = Fin.last n := by
  change finSuccEquivLast.symm none = _
  rw [finSuccEquivLast_symm_none]

private theorem borderOrder_first_anchor (n : ℕ) :
    borderOrder n false (Sum.inr ()) = 0 := by
  change (finSuccEquiv n).symm none = _
  rw [finSuccEquiv_symm_none]

private def borderRows {n : ℕ} (B : BiasBoard w (n + 1)) : Fin n ⊕ Unit ↪ Seat :=
  (borderOrder n true).toEmbedding.trans (orderedRows B)

private def borderCols {n : ℕ} (B : BiasBoard w (n + 1)) : Fin n ⊕ Unit ↪ Seat :=
  (borderOrder n false).toEmbedding.trans (orderedCols B)

private theorem border_range {I J : Type*} (e : I ≃ J) (b : J ↪ Seat) :
    Set.range (e.toEmbedding.trans b) = Set.range b := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, by change b (e (e.symm j)) = x; rw [e.apply_symm_apply, hj]⟩

private def NonSpanningFlags {n : ℕ} (B : BiasBoard w n) : Prop :=
  0 ∉ Set.range B.cols ∨ Fin.last w ∉ Set.range B.rows ∨
    ∃ cut, 0 < cut ∧ cut ≤ w ∧
      HasSquareCutBefore (fun i => (B.rows i).val) (fun i => (B.cols i).val) cut

private theorem second_pole_cut_of_gap {n : ℕ} (B : BiasBoard w (n + 1)) (i : Fin n)
    (h : B.rows i.castSucc < B.cols i.succ) : NonSpanningFlags B := by
  let c := (B.rows i.castSucc).val + 1
  have hc : c ≤ w := by
    have hj := (B.cols i.succ).isLt
    have hl := Fin.lt_def.mp h
    dsimp only [c]
    omega
  refine Or.inr (Or.inr ⟨c, Nat.zero_lt_succ _, hc, ?_⟩)
  intro j
  by_cases hj : j ≤ i.castSucc
  · have hr := Fin.le_def.mp (B.rows_strict.monotone hj)
    have hl := Fin.le_def.mp (B.feasible j)
    exact iff_of_true (by dsimp [c]; omega) (by dsimp [c]; omega)
  · have hj' : i.succ ≤ j := by
      have he := Fin.lt_def.mp (lt_of_not_ge hj)
      exact Fin.le_def.mpr (by
        simpa only [Fin.val_succ, Fin.val_castSucc, Nat.succ_le_iff] using he)
    have hb := Fin.le_def.mp (B.cols_strict.monotone hj')
    have hl := Fin.le_def.mp (B.feasible j)
    have hd := Fin.lt_def.mp h
    exact iff_of_false (by dsimp [c]; omega) (by dsimp [c]; omega)

private theorem second_pole_shape {n : ℕ} (B : BiasBoard w (n + 1)) :
    NonSpanningFlags B ∨
      B.rows (Fin.last n) = Fin.last w ∧ B.cols 0 = 0 ∧
        ∀ i : Fin n, B.cols i.succ ≤ B.rows i.castSucc := by
  classical
  by_cases hc : 0 ∈ Set.range B.cols
  · by_cases hr : Fin.last w ∈ Set.range B.rows
    · by_cases ha : ∀ i : Fin n, B.cols i.succ ≤ B.rows i.castSucc
      · obtain ⟨i, hi⟩ := hr
        obtain ⟨j, hj⟩ := hc
        exact Or.inr ⟨le_antisymm (Fin.le_last _) (hi ▸ B.rows_strict.monotone (Fin.le_last i)),
          le_antisymm (hj ▸ B.cols_strict.monotone (Fin.zero_le j)) (Fin.zero_le _), ha⟩
      · push Not at ha
        obtain ⟨i, hi⟩ := ha
        exact Or.inl (second_pole_cut_of_gap B i hi)
    · exact Or.inl (Or.inr (Or.inl hr))
  · exact Or.inl (Or.inl hc)

private def properBoard {n : ℕ} (B : BiasBoard w (n + 1))
    (h : ∀ i : Fin n, B.cols i.succ ≤ B.rows i.castSucc) : BiasBoard w n where
  rows := B.rows ∘ Fin.castSucc
  cols := B.cols ∘ Fin.succ
  rows_strict := fun _ _ hi => B.rows_strict (Fin.lt_def.mpr (Fin.lt_def.mp hi))
  cols_strict := fun _ _ hi =>
    B.cols_strict (Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hi) 1))
  feasible := h

private theorem actual_bias_raw_eval (w : ℕ) :
    (biasIntegralRaw w).map ordinaryPhysicalBiasEval = physicalRawMatrix (w + 1) := by
  have h : 0 + (w + 1) ≤ w + 1 := by omega
  have h' : strideWindow h = id := funext fun i => Fin.ext (Nat.zero_add i.val)
  have e := ordinary_physical_raw_window h
  rw [h'] at e
  exact e.symm

private theorem actual_head_phys_unit {n : ℕ} (B : BiasBoard w n) :
    IsUnit ((physicalRawMatrix (w + 1)).submatrix (orderedRows B) (orderedCols B)).det := by
  have e : (physicalRawMatrix (w + 1)).submatrix (orderedRows B) (orderedCols B) =
      B.integralMatrix.map ordinaryPhysicalBiasEval := by
    rw [← actual_bias_raw_eval]
    rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  intro h
  have hz : B.integralMatrix.det = 0 := ordinary_physical_bias_eval_injective
    (h.trans (map_zero ordinaryPhysicalBiasEval).symm)
  exact B.integralMatrix_det_mod_two (by rw [hz, map_zero])

private theorem top_affine_is_constant (i j : Seat) (h : i.val < w ∨ 0 < j.val) :
    affineHeadRaw w aLow i j = C (Shields.toeplitzLower aLow (w + 1) i j) := by
  by_cases hji : j.val ≤ i.val
  · have hi := i.isLt
    have hd : i.val - j.val ≠ w := by rcases h with h | h <;> omega
    simp [affineHeadRaw, hji, hd]
  · simp [affineHeadRaw, hji]

private theorem second_pole_proper_lower_unit {n : ℕ} (B : BiasBoard w (n + 1))
    (h : ∀ i : Fin n, B.cols i.succ ≤ B.rows i.castSucc) :
    IsUnit (((Shields.toeplitzLower aLow (w + 1)).submatrix (borderRows B ∘ Sum.inl)
      (borderCols B ∘ Sum.inl)).det) := by
  let A := (Shields.toeplitzLower aLow (w + 1)).submatrix (borderRows B ∘ Sum.inl)
    (borderCols B ∘ Sum.inl)
  let P := properBoard B h
  let e := noTailTopEval w
  have ha : (A.map (C : Low →+* Low[X])).map e =
      (physicalRawMatrix (w + 1)).submatrix (orderedRows P) (orderedCols P) := by
    rw [← no_tail_full_eval]
    apply Matrix.ext
    intro i j
    have er : borderRows B (Sum.inl i) = B.rows i.castSucc := by
      change B.rows (borderOrder n true (Sum.inl i)) = _
      rw [borderOrder_last_inl]
    have ec : borderCols B (Sum.inl j) = B.cols j.succ := by
      change B.cols (borderOrder n false (Sum.inl j)) = _
      rw [borderOrder_first_inl]
    change e (C (Shields.toeplitzLower aLow (w + 1)
        (borderRows B (Sum.inl i)) (borderCols B (Sum.inl j)))) =
      e (affineHeadRaw w aLow (B.rows i.castSucc) (B.cols j.succ))
    rw [er, ec, top_affine_is_constant]
    right
    have hj := Fin.lt_def.mp (B.cols_strict (Fin.succ_pos j))
    omega
  have hu := actual_head_phys_unit P
  rw [← ha, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
  rw [isUnit_iff_ne_zero] at hu ⊢
  intro hz
  exact hu (by rw [hz, map_zero, map_zero])

private theorem no_tail_second_pole_eval_injective (hw : 0 < w) :
    Function.Injective (noTailTopEval w) :=
  positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)

/-- The whole embedded inverse on the two literal marked-window lists in its
true gauge. The only variable in its polynomial presentation is the physical top raw. -/
noncomputable def secondPoleHead {n : ℕ} (B : BiasBoard w n) {K : Type*} [Field K]
    (e : Low[X] →+* K) (g : (PowerSeries Low[X])ˣ) : Mat K :=
  let H := affineHeadRaw w aLow
  normalizedInverse (liveGauge w e g)
    (embeddedNegativeInverse (orderedRows B) (orderedCols B)
      ((H.submatrix (orderedRows B) (orderedCols B)).map e)⁻¹)

private theorem head_det_at_original_raw {n : ℕ} (B : BiasBoard w n) :
    noTailTopEval w ((affineHeadRaw w aLow).submatrix (orderedRows B) (orderedCols B)).det ≠ 0 := by
  let J := (affineHeadRaw w aLow).submatrix (orderedRows B) (orderedCols B)
  have h : J.map (noTailTopEval w) =
      (physicalRawMatrix (w + 1)).submatrix (orderedRows B) (orderedCols B) := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun Q : Mat CohField => Q (B.rows i) (B.cols j)) (no_tail_full_eval w)
  have hdet := (isUnit_iff_ne_zero.mp (actual_head_phys_unit B))
  rw [← h, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact hdet

/-- The actual weak head determinant is nonzero at the original physical raw.
This includes split heads and does not assert nonvanishing at a selected root. -/
theorem physical_head_det_at_original_raw {n : ℕ} (B : BiasBoard w n) :
    markedCapRawEval w ((affineHeadRaw w aLow).submatrix (orderedRows B) (orderedCols B)).det
      ≠ 0 := by
  intro h
  apply head_det_at_original_raw B
  change positiveRawEmbedding (markedCapRawEval w
    ((affineHeadRaw w aLow).submatrix (orderedRows B) (orderedCols B)).det) = 0
  rw [h, map_zero]

private theorem second_pole_reindex {K : Type*} [Field K] {n : ℕ}
    (e : Low[X] →+* K) (he : Function.Injective e)
    (B : BiasBoard w (n + 1)) (g : (PowerSeries Low[X])ˣ)
    (hr : borderRows B (Sum.inr ()) = Fin.last w) (hc : borderCols B (Sum.inr ()) = 0)
    (V : Matrix (Fin n) (Fin n) Low)
    (hV : (Shields.toeplitzLower aLow (w + 1)).submatrix (borderRows B ∘ Sum.inl)
      (borderCols B ∘ Sum.inl) * V = 1)
    (hdet : e ((affineHeadRaw w aLow).submatrix (orderedRows B) (orderedCols B)).det ≠ 0) :
    secondPoleHead B e g = normalizedInverse (liveGauge w e g)
      (embeddedNegativeInverse (borderRows B) (borderCols B)
        (((affineHeadRaw w aLow).submatrix (borderRows B) (borderCols B)).map e)⁻¹) := by
  let H := affineHeadRaw w aLow
  let A := H.submatrix (orderedRows B) (orderedCols B)
  let J := H.submatrix (borderRows B) (borderCols B)
  let T := H.map e
  have hU : IsUnit (A.map e).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact hdet
  have hJ : IsUnit (J.map e).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    intro hz
    have hm := (affine_head_det_map_eq_zero_iff e aLow _ _ hr hc V hV).mp hz
    have h0 := he (hm.trans (map_zero e).symm)
    have h1 := congrArg (fun P : Low[X] => P.coeff 1) h0
    simp at h1
  have hR : Set.range (orderedRows B) = Set.range (borderRows B) :=
    (border_range (borderOrder n true) (orderedRows B)).symm
  have hC : Set.range (orderedCols B) = Set.range (borderCols B) :=
    (border_range (borderOrder n false) (orderedCols B)).symm
  apply congrArg (normalizedInverse (liveGauge w e g))
  exact embedded_inverse_eq_of_flag_ranges (orderedRows B) (orderedCols B)
    (borderRows B) (borderCols B) T (A.map e)⁻¹ (J.map e)⁻¹
    (Matrix.nonsing_inv_mul _ hU) (Matrix.mul_nonsing_inv _ hJ) hR hC

private noncomputable def specializedUnit (α : Low) (g : (PowerSeries Low[X])ˣ) : PSˣ :=
  Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom g

/-- The actual ascending weak-window flags behind an occupied tensor. The
terminal row and exterior column are distinguished independently. Their
full affine inverse is in the genuine, unspecialized initial cap gauge. -/
structure SecondPoleBorderReceipt (α : Low) (g : PSˣ) (P : Mat Kphys) where
  size : ℕ
  board : BiasBoard w (size + 1)
  rows : Fin size ⊕ Unit ↪ Seat
  cols : Fin size ⊕ Unit ↪ Seat
  row_proper : ∀ i : Fin size, rows (Sum.inl i) = board.rows i.castSucc
  col_proper : ∀ i : Fin size, cols (Sum.inl i) = board.cols i.succ
  row_anchor : rows (Sum.inr ()) = Fin.last w
  col_anchor : cols (Sum.inr ()) = 0
  row_last : board.rows (Fin.last size) = Fin.last w
  col_first : board.cols 0 = 0
  proper_feasible : ∀ i : Fin size, board.cols i.succ ≤ board.rows i.castSucc
  lowerInverse : Matrix (Fin size) (Fin size) Low
  inverse_law : (Shields.toeplitzLower aLow (w + 1)).submatrix (rows ∘ Sum.inl)
    (cols ∘ Sum.inl) * lowerInverse = 1
  root : liveSchurRoot aLow rows cols lowerInverse = α
  polynomialGauge : (PowerSeries Low[X])ˣ
  gauge_one : PowerSeries.constantCoeff (polynomialGauge : PowerSeries Low[X]) = 1
  gauge_at_root : specializedUnit α polynomialGauge = g
  physical_eq : P = normalizedInverse (liveGauge w (markedCapRawEval w) polynomialGauge)
    (embeddedNegativeInverse rows cols
      (((affineHeadRaw w aLow).submatrix rows cols).map (markedCapRawEval w))⁻¹)

/-- A full window is regular at the selected root, or gives an actual matched
tensor. Both cleared identities use the same polynomial coefficients, in the
physical pole field and in the original whole-matrix field. -/
inductive SecondPoleHeadObservation (α : Low) (g : PSˣ) (A : Mat CohField) (P : Mat Kphys)
    : Type where
  | regular
      (original : HasClearedLiveMatrix (noTailTopEval w) α A 0)
      (physical : HasClearedLiveMatrix (markedCapRawEval w) α P 0)
  | occupied (r l : PS)
      (original : HasClearedLiveMatrix (noTailTopEval w) α A
        (-coframeTensor w ((↑g⁻¹ : PS) * r) (l * (g : PS))))
      (physical : HasClearedLiveMatrix (markedCapRawEval w) α P
        (-coframeTensor w ((↑g⁻¹ : PS) * r) (l * (g : PS))))
      (column_one : PowerSeries.constantCoeff ((↑g⁻¹ : PS) * r) = 1)
      (row_one : PowerSeries.constantCoeff (l * (g : PS)) = 1)
      (corner : A 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
      (border : SecondPoleBorderReceipt α g P)

/-- When the observation is occupied, its retained weak board has exactly
these two flag ranges. The regular branch does not expose an occupied border. -/
def SecondPoleHeadObservation.HasFlagRanges {α : Low} {g : PSˣ}
    {A : Mat CohField} {P : Mat Kphys} (obs : SecondPoleHeadObservation α g A P)
    (rows cols : Set Seat) : Prop :=
  match obs with
  | .regular _ _ => True
  | .occupied _ _ _ _ _ _ _ border =>
      Set.range border.board.rows = rows ∧ Set.range border.board.cols = cols

/-- Classify the actual weak head at the independent selected root, retaining
both original flag ranges when the observation is occupied. A literal missing
flag, a square cut, or a distinct spanning root accounts for regularity. -/
theorem second_pole_read_flags_with_ranges {n : ℕ} (hw : 0 < w) (B : BiasBoard w n)
    (α : Low) (g : (PowerSeries Low[X])ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries Low[X]) = 1) :
    ∃ obs : SecondPoleHeadObservation α (specializedUnit α g)
      (secondPoleHead B (noTailTopEval w) g) (secondPoleHead B (markedCapRawEval w) g),
      obs.HasFlagRanges (Set.range B.rows) (Set.range B.cols) := by
  classical
  have he := no_tail_second_pole_eval_injective hw
  have hf := marked_cap_raw_eval_injective hw
  have hreg (hn : NonSpanningFlags B) :
      ∃ obs : SecondPoleHeadObservation α (specializedUnit α g)
        (secondPoleHead B (noTailTopEval w) g) (secondPoleHead B (markedCapRawEval w) g),
        obs.HasFlagRanges (Set.range B.rows) (Set.range B.cols) :=
    ⟨.regular
      (nonspanning_head_cleared_live_matrix _ he α aLow (orderedRows B) (orderedCols B)
        g hn (head_det_at_original_raw B))
      (nonspanning_head_cleared_live_matrix _ hf α aLow (orderedRows B) (orderedCols B)
        g hn (physical_head_det_at_original_raw B)), trivial⟩
  cases n with
  | zero => exact hreg (Or.inl fun ⟨i, _⟩ => Fin.elim0 i)
  | succ n =>
      rcases second_pole_shape B with hn | ⟨hr, hc, hb⟩
      · exact hreg hn
      let rows := borderRows B
      let cols := borderCols B
      let A := (Shields.toeplitzLower aLow (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
      let V := A⁻¹
      have hV : A * V = 1 := Matrix.mul_nonsing_inv _ (second_pole_proper_lower_unit B hb)
      have hr' : rows (Sum.inr ()) = Fin.last w := by
        change B.rows (borderOrder n true (Sum.inr ())) = _
        rw [borderOrder_last_anchor, hr]
      have hc' : cols (Sum.inr ()) = 0 := by
        change B.cols (borderOrder n false (Sum.inr ())) = _
        rw [borderOrder_first_anchor, hc]
      have eC := second_pole_reindex (noTailTopEval w) he B g hr' hc' V hV
        (head_det_at_original_raw B)
      have eP := second_pole_reindex (markedCapRawEval w) hf B g hr' hc' V hV
        (physical_head_det_at_original_raw B)
      by_cases hm : liveSchurRoot aLow rows cols V = α
      · have hC := matching_head_cleared_live_matrix _ he α aLow rows cols hr' hc' V hV hm g hg
        have hP := matching_head_cleared_live_matrix _ hf α aLow rows cols hr' hc' V hV hm g hg
        dsimp only at hC hP
        have hu := spanning_live_corner _ he g hg aLow rows cols hr' hc' V hV
        rw [hm] at hu
        have hRows (i : Fin n) : rows (Sum.inl i) = B.rows i.castSucc := by
          change B.rows (borderOrder n true (Sum.inl i)) = _
          rw [borderOrder_last_inl]
        have hCols (i : Fin n) : cols (Sum.inl i) = B.cols i.succ := by
          change B.cols (borderOrder n false (Sum.inl i)) = _
          rw [borderOrder_first_inl]
        let cert : SecondPoleBorderReceipt α (specializedUnit α g)
            (secondPoleHead B (markedCapRawEval w) g) :=
          ⟨n, B, rows, cols, hRows, hCols, hr', hc', hr, hc, hb, V, hV, hm, g, hg, rfl, eP⟩
        refine ⟨.occupied _ _ (eC.symm ▸ hC.1) (eP.symm ▸ hP.1) hC.2.1 hC.2.2.1
          (eC.symm ▸ hu) cert, ?_⟩
        change Set.range B.rows = Set.range B.rows ∧ Set.range B.cols = Set.range B.cols
        exact ⟨rfl, rfl⟩
      · rw [eC, eP]
        exact ⟨.regular
          (distinct_head_cleared_live_matrix _ he α aLow rows cols hr' hc' V hV (Ne.symm hm) g)
          (distinct_head_cleared_live_matrix _ hf α aLow rows cols hr' hc' V hV (Ne.symm hm) g),
          trivial⟩

/-- Classify the complete actual weak head at an independently selected
physical root, without exposing its occupied flag ranges. -/
theorem ordinary_second_pole_read_flags {n : ℕ} (hw : 0 < w) (B : BiasBoard w n)
    (α : Low) (g : (PowerSeries Low[X])ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries Low[X]) = 1) :
    Nonempty (SecondPoleHeadObservation α (specializedUnit α g)
      (secondPoleHead B (noTailTopEval w) g) (secondPoleHead B (markedCapRawEval w) g)) := by
  obtain ⟨obs, _⟩ := second_pole_read_flags_with_ranges hw B α g hg
  exact ⟨obs⟩

/-- Regularity of the full matrix means a common denominator nonzero at the
chosen root before multiplying by its affine monic. -/
def MatrixRegularAt {K : Type*} [Field K] (e : Low[X] →+* K) (α : Low) (Q : Mat K) : Prop :=
  ∃ (N : Mat (Low[X])) (d : Low[X]), d.eval α ≠ 0 ∧ N.map e = e d • Q

/-- A zero cleared simple residue is actual regularity. The numerator of every
entry is divisible by the same selected monic, leaving the same regular denominator. -/
theorem matrix_regular_of_zero_cleared {K : Type*} [Field K] (e : Low[X] →+* K)
    (he : Function.Injective e) (α : Low) {Q : Mat K}
    (h : HasClearedLiveMatrix e α Q 0) : MatrixRegularAt e α Q := by
  obtain ⟨N, d, hd, hm, hs⟩ := h
  have hr (i j : Seat) : (N i j).IsRoot α := by
    have h := congrArg (fun M : Mat Low => M i j) hs
    change (N i j).eval α = (d.eval α • (0 : Mat Low)) i j at h
    simpa only [smul_zero, Matrix.zero_apply, Polynomial.IsRoot] using h
  have hdiv (i j : Seat) : ∃ M : Low[X], N i j = (X - C α) * M :=
    Polynomial.dvd_iff_isRoot.mpr (hr i j)
  choose M hM using hdiv
  refine ⟨Matrix.of M, d, hd, ?_⟩
  apply Matrix.ext
  intro i j
  have hδ : e (X - C α) ≠ 0 :=
    (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  apply mul_left_cancel₀ hδ
  have he' := congrArg (fun V : Mat K => V i j) hm
  change e (N i j) = e d * (e (X - C α) * Q i j) at he'
  change e (X - C α) * e (M i j) = e (X - C α) * (e d * Q i j)
  rw [hM i j, map_mul] at he'
  linear_combination he'

private theorem second_pole_tensor_corner (u v : PS)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1) :
    (-coframeTensor w u v) 0 (Fin.last w) = -1 := by
  simp only [coframeTensor, Matrix.neg_apply, Matrix.vecMulVec_apply, coframeColumn,
    coframeRow, Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    hu, hv, one_mul]

private theorem second_pole_specialize_corner {A B : Mat CohField} (hw : 0 < w) (α : Low)
    {V V' : Mat Low} (hV : HasClearedLiveMatrix (noTailTopEval w) α A V)
    (hV' : HasClearedLiveMatrix (noTailTopEval w) α B V')
    (hOrig : A 0 (Fin.last w) + B 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹ + -(noTailTopEval w (X - C α))⁻¹) :
    (V + V') 0 (Fin.last w) = -2 := by
  let e := noTailTopEval w
  let δ : Low[X] := X - C α
  have he := no_tail_second_pole_eval_injective hw
  have hδ : e δ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  obtain ⟨N, d, hd, hm, hv⟩ := cleared_live_matrix_add e α hV hV'
  have hr := congrArg (fun P : Mat CohField => P 0 (Fin.last w)) hm
  change e (N 0 (Fin.last w)) = e d * (e δ * (A 0 (Fin.last w) + B 0 (Fin.last w))) at hr
  have htop : e δ * (-(e δ)⁻¹ + -(e δ)⁻¹) = -2 := by
    simp only [mul_add, mul_neg, mul_inv_cancel₀ hδ]
    norm_num
  rw [hOrig, htop] at hr
  have hn : N 0 (Fin.last w) = (-2 : Low[X]) * d := by
    apply he
    rw [hr, map_mul, map_neg, map_ofNat]
    ring
  have hs := congrArg (fun P : Mat Low => P 0 (Fin.last w)) hv
  change (N 0 (Fin.last w)).eval α = d.eval α * ((V + V') 0 (Fin.last w)) at hs
  rw [hn, eval_mul, show (-2 : Low[X]).eval α = -2 by simp] at hs
  apply mul_left_cancel₀ hd
  linear_combination -hs

/-- The paired original full corners at the spanning-zero pole force two
occupied mate tensors, not one occupied block plus a regular block. No
individual source/mate gauge comparison is used. -/
theorem second_pole_both_occupied (hw : 0 < w) (α : Low) {g h : PSˣ}
    {A B : Mat CohField} {P Q : Mat Kphys}
    (x : SecondPoleHeadObservation α g A P) (y : SecondPoleHeadObservation α h B Q)
    (hOrig : A 0 (Fin.last w) + B 0 (Fin.last w) =
      -(noTailTopEval w (X - C α))⁻¹ + -(noTailTopEval w (X - C α))⁻¹) :
    ∃ r l r' l' : PS,
      HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w ((↑g⁻¹ : PS) * r)
        (l * (g : PS))) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α Q (-coframeTensor w ((↑h⁻¹ : PS) * r')
        (l' * (h : PS))) ∧
      PowerSeries.constantCoeff ((↑g⁻¹ : PS) * r) = 1 ∧
      PowerSeries.constantCoeff ((↑h⁻¹ : PS) * r') = 1 ∧
      PowerSeries.constantCoeff (l * (g : PS)) = 1 ∧
      PowerSeries.constantCoeff (l' * (h : PS)) = 1 ∧
      A 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ ∧
      B 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ ∧
      Nonempty (SecondPoleBorderReceipt α g P) ∧
      Nonempty (SecondPoleBorderReceipt α h Q) := by
  cases x with
  | regular x xp =>
      cases y with
      | regular y yp =>
          have h := second_pole_specialize_corner hw α x y hOrig
          simp only [add_zero, Matrix.zero_apply] at h
          exact ((by norm_num : (0 : Low) ≠ -2) h).elim
      | occupied r l y yp hu hv hy cert =>
          have h := second_pole_specialize_corner hw α x y hOrig
          simp only [zero_add, second_pole_tensor_corner _ _ hu hv] at h
          exact ((by norm_num : (-1 : Low) ≠ -2) h).elim
  | occupied r l x xp hu hv hx cert =>
      cases y with
      | regular y yp =>
          have h := second_pole_specialize_corner hw α x y hOrig
          simp only [add_zero, second_pole_tensor_corner _ _ hu hv] at h
          exact ((by norm_num : (-1 : Low) ≠ -2) h).elim
      | occupied r' l' y yp hu' hv' hy cert' =>
          exact ⟨r, l, r', l', xp, yp, hu, hu', hv, hv', hx, hy, ⟨cert⟩, ⟨cert'⟩⟩

section OriginalWindow

local notation "inc" => positiveRawEmbedding

/-- The measured first cap's polynomial creation gauge has constant
coefficient one before any affine specialization. -/
theorem polynomial_cap_gauge_one {D : Diagram} (A : OneTailActualCap D w) :
    PowerSeries.constantCoeff (liveCapPolynomialGauge aLow A.lowerInverse A.no_zero :
      PowerSeries Low[X]) = 1 := by
  let J := A.lowerInverse.map (C : Low →+* Low[X])
  let P := embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols) J
  let T := affineHeadRaw w aLow
  let g := creationColumn P T (Pi.single 0 1)
  have hP (i : Seat) : P 0 i = 0 :=
    embedded_entry_zero _ _ J 0 i (Or.inl (fun ⟨j, hj⟩ => A.no_zero (hj ▸ j.property)))
  have h0 : g 0 = 1 := by
    simp [g, creationColumn, Matrix.mulVec, dotProduct, hP]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (PowerSeries.coeff (0 : Seat).val) (windowSeries g) = 1
  exact (congrFun (coframe_column_window_series g) (0 : Seat)).trans h0

private theorem cap_embed_inv_at_original_raw {D : Diagram} (A : OneTailActualCap D w) :
    (A.lowerInverse.map (C : Low →+* Low[X])).map (noTailTopEval w) =
      A.physicalBoard.inverse.map inc := by
  apply Matrix.ext
  intro i j
  change inc (markedCapRawEval w (C (A.lowerInverse i j))) =
    inc (incl (A.lowerInverse i j))
  exact congrArg inc (Polynomial.aeval_C (physicalCoframeLetters w) (A.lowerInverse i j))

private theorem actual_bias_cap_one {m : ℕ} (B : BiasBoard w m) (h : ∀ i, B.cols i ≠ 0) :
    columnCoefficients (B.capCreation ordinaryPhysicalBiasEval) 0 = 1 := by
  unfold BiasBoard.capCreation
  rw [actual_bias_raw_eval]
  exact embedded_creation_coefficient_zero (orderedRows B) (orderedCols B)
    (B.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹ h

/-- The original physical evaluation of the actual cap's polynomial gauge
is the creation gauge on the same two measured retained flag ranges. -/
theorem second_pole_gauge_of_cap_ranges {D : Diagram} {m : ℕ}
    (A : OneTailActualCap D w) (B : BiasBoard w m) (hB : ∀ i, B.cols i ≠ 0)
    (hr : Set.range B.rows = Set.range (capFlag A.rows))
    (hc : Set.range B.cols = Set.range (capFlag A.cols)) :
    liveGauge w (noTailTopEval w) (liveCapPolynomialGauge aLow A.lowerInverse A.no_zero) =
      toeplitzGaugeUnit (w + 1) (a := columnCoefficients (B.capCreation ordinaryPhysicalBiasEval))
        (actual_bias_cap_one B hB) := by
  let T := physicalRawMatrix (w + 1)
  let V : Matrix (↥A.cols) (↥A.rows) CohField := (A.lowerInverse.map incl).map inc
  let P := embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols) V
  let r := orderedRows B
  let c := orderedCols B
  have hV : T.submatrix (capFlag A.rows) (capFlag A.cols) * V = 1 := by
    have hK : (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) *
        (A.lowerInverse.map incl) = 1 := by
      rw [live_cap_lower_raw_map A.no_zero, ← Matrix.map_mul]
      have hA := A.lower_inverse_laws.1
      change (Shields.toeplitzLower aLow (w + 1)).submatrix (capFlag A.rows) (capFlag A.cols) *
        A.lowerInverse = 1 at hA
      rw [hA, Matrix.map_one incl (map_zero incl) (map_one incl)]
    have h := congrArg (fun Q : Matrix (↥A.rows) (↥A.rows) Kphys => Q.map inc) hK
    rw [Matrix.map_mul, Matrix.map_one inc (map_zero inc) (map_one inc)] at h
    change ((rawBeforePole w).map inc).submatrix (capFlag A.rows) (capFlag A.cols) * V = 1 at h
    rwa [one_tail_raw_before_pole_map] at h
  have hA : T.submatrix r c = B.integralMatrix.map ordinaryPhysicalBiasEval := by
    change (physicalRawMatrix (w + 1)).submatrix (orderedRows B) (orderedCols B) = _
    rw [← actual_bias_raw_eval]
    rfl
  have hB' : (T.submatrix r c)⁻¹ * T.submatrix r c = 1 :=
    Matrix.nonsing_inv_mul _ (actual_head_phys_unit B)
  have hP : B.embeddedInverse ordinaryPhysicalBiasEval = P := by
    change embeddedNegativeInverse r c (B.integralMatrix.map ordinaryPhysicalBiasEval)⁻¹ = _
    rw [← hA]
    exact embedded_inverse_eq_of_flag_ranges r c (capFlag A.rows) (capFlag A.cols) T
      _ V hB' hV hr hc
  rw [live_cap_gauge_map_physical, no_tail_full_eval, cap_embed_inv_at_original_raw]
  apply Units.ext
  change Shields.toeplitzLower (columnCoefficients (creationColumn P T (Pi.single 0 1))) (w + 1) =
    Shields.toeplitzLower (columnCoefficients (B.capCreation ordinaryPhysicalBiasEval)) (w + 1)
  rw [← hP, BiasBoard.capCreation, actual_bias_raw_eval]

/-- The original derivative-field affine head is the actual weak window
normalized by the measured first cap with the two given literal flag ranges. -/
theorem second_pole_original_head_read {D : Diagram} {m n : ℕ}
    (A : OneTailActualCap D w) (L : BiasLocalRead w m n)
    (hr : Set.range L.cap.rows = Set.range (capFlag A.rows))
    (hc : Set.range L.cap.cols = Set.range (capFlag A.cols)) :
    secondPoleHead L.head (noTailTopEval w) (liveCapPolynomialGauge aLow A.lowerInverse A.no_zero) =
      L.normalizedHead ordinaryPhysicalBiasEval := by
  have h : ((affineHeadRaw w aLow).submatrix (orderedRows L.head) (orderedCols L.head)).map
      (noTailTopEval w) = L.head.integralMatrix.map ordinaryPhysicalBiasEval := by
    calc
      _ = (physicalRawMatrix (w + 1)).submatrix (orderedRows L.head) (orderedCols L.head) := by
        apply Matrix.ext
        intro i j
        exact congrArg (fun Q : Mat CohField => Q (L.head.rows i) (L.head.cols j))
          (no_tail_full_eval w)
      _ = _ := by rw [← actual_bias_raw_eval]; rfl
  dsimp only [secondPoleHead, BiasLocalRead.normalizedHead]
  rw [second_pole_gauge_of_cap_ranges A L.cap L.cap_no_zero hr hc, h]
  rfl

/-- Fixed-unit inclusion transports the complete normalized head, including
both copies of the same own cap gauge. -/
theorem second_pole_head_maps {n : ℕ} (B : BiasBoard w n)
    (g : (PowerSeries Low[X])ˣ) :
    (secondPoleHead B (markedCapRawEval w) g).map inc = secondPoleHead B (noTailTopEval w) g := by
  let A := (affineHeadRaw w aLow).submatrix (orderedRows B) (orderedCols B)
  let P := A.map (markedCapRawEval w)
  let G := (liveGauge w (markedCapRawEval w) g : (Mat Kphys)ˣ)
  let G' := (liveGauge w (noTailTopEval w) g : (Mat CohField)ˣ)
  have hU : IsUnit P.det := by
    change IsUnit (A.map (markedCapRawEval w)).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact physical_head_det_at_original_raw B
  have hG : (G : Mat Kphys).map inc = (G' : Mat CohField) := rfl
  have hGi : (↑G⁻¹ : Mat Kphys).map inc = (↑G'⁻¹ : Mat CohField) := rfl
  change ((↑G⁻¹ : Mat Kphys) *
    embeddedNegativeInverse (orderedRows B) (orderedCols B) P⁻¹ * (G : Mat Kphys)).map inc =
      (↑G'⁻¹ : Mat CohField) * embeddedNegativeInverse (orderedRows B) (orderedCols B)
        (P.map inc)⁻¹ * (G' : Mat CohField)
  rw [Matrix.map_mul, Matrix.map_mul, hG, hGi, live_cap_embedded_map,
    SkewRibbonRecognition.Comparison.map_nonsing_inv_of_isUnit inc P hU]

/-- The actual two-cut window retains its literal original row and column
incidence in the occupied observation. The same measured weak board produces
the affine inverse and both retained lists; no later recognition step is used. -/
theorem ordinary_second_pole_actual_window_with_incidence {N M p : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (A : OneTailActualCap D.diagram w) (α : Low) (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ P : Mat Kphys, P.map inc = oneTailBand D p w j ∧
      ∃ obs : SecondPoleHeadObservation α (liveCapGaugeResidue α A.lowerInverse A.no_zero)
        (oneTailBand D p w j) P,
        obs.HasFlagRanges
          {x : Seat | strideWindow hJ x ∈ Set.range
            (wholeProperRows (cellProfile D.diagram).2 D.top)}
          {x : Seat | strideWindow hJ x ∈ Set.range
            (wholeProperCols (cellProfile D.diagram).2 D.top)} := by
  obtain ⟨m, n, L, hCap, hHead, hWhole⟩ :=
    ordinary_one_tail_actual_local_read D hN hp cuts hj hjM
  let g := liveCapPolynomialGauge aLow A.lowerInverse A.no_zero
  have h0 : 0 + (w + 1) ≤ N + 1 := by
    have hMp : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [one_mul] at hMp
    omega
  have hc : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cuts.2 0 (by omega)
  have hA := one_tail_original_cap_flag_ranges D A hc h0
  have hr : Set.range L.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact ((hCap x).1.symm.trans (hA x).1).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hcol : Set.range L.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact ((hCap x).2.symm.trans (hA x).2).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hQ : secondPoleHead L.head (noTailTopEval w) g = oneTailBand D p w j :=
    (second_pole_original_head_read A L hr hcol).trans hWhole.symm
  refine ⟨secondPoleHead L.head (markedCapRawEval w) g,
    (second_pole_head_maps L.head g).trans hQ, ?_⟩
  rw [← hQ]
  have hg : specializedUnit α g = liveCapGaugeResidue α A.lowerInverse A.no_zero := rfl
  rw [← hg]
  obtain ⟨obs, hObs⟩ :=
    second_pole_read_flags_with_ranges hw L.head α g (polynomial_cap_gauge_one A)
  refine ⟨obs, ?_⟩
  have hr' : Set.range L.head.rows = {x : Seat |
      strideWindow hJ x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top)} :=
    Set.ext (fun x => (hHead x).1.symm)
  have hc' : Set.range L.head.cols = {x : Seat |
      strideWindow hJ x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top)} :=
    Set.ext (fun x => (hHead x).2.symm)
  simpa only [hr', hc'] using hObs

/-- Classify the measured original two-cut window without retaining the
literal flag incidence of an occupied result. -/
theorem ordinary_second_pole_actual_window {N M p : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (A : OneTailActualCap D.diagram w) (α : Low) :
    ∃ P : Mat Kphys, P.map inc = oneTailBand D p w j ∧
      Nonempty (SecondPoleHeadObservation α (liveCapGaugeResidue α A.lowerInverse A.no_zero)
        (oneTailBand D p w j) P) := by
  have hJ : j * p + (w + 1) ≤ N + 1 := by
    have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hjM)
    change (j + 1) * p ≤ M * p at h
    rw [Nat.add_mul, one_mul] at h
    omega
  obtain ⟨P, hP, obs, _⟩ :=
    ordinary_second_pole_actual_window_with_incidence D hN hw hp cuts hj hjM A α hJ
  exact ⟨P, hP, ⟨obs⟩⟩

/-- An original window at a different full-width corner is regular at the
selected root in both fields, with denominators nonzero before clearing. -/
theorem ordinary_second_pole_regular_of_other_corner (hw : 0 < w) {α : Low} {g : PSˣ}
    {A : Mat CohField} {P : Mat Kphys}
    (h : SecondPoleHeadObservation α g A P)
    (hc : A 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹) :
    MatrixRegularAt (noTailTopEval w) α A ∧ MatrixRegularAt (markedCapRawEval w) α P := by
  cases h with
  | regular h₀ h₁ =>
      exact ⟨matrix_regular_of_zero_cleared _ (no_tail_second_pole_eval_injective hw) α h₀,
        matrix_regular_of_zero_cleared _ (marked_cap_raw_eval_injective hw) α h₁⟩
  | occupied _ _ _ _ _ _ h _ => exact (hc h).elim

/-- Distinct monic roots have distinct original full corner values; a first-pole
corner therefore does not contribute a second-pole tensor. -/
theorem ordinary_second_pole_distinct_original_corners (hw : 0 < w) {α β : Low}
    (h : α ≠ β) : -(noTailTopEval w (X - C α))⁻¹ ≠ -(noTailTopEval w (X - C β))⁻¹ := by
  intro he
  have hp := no_tail_second_pole_eval_injective hw (inv_injective (neg_injective he))
  have hz := congrArg (fun p : Low[X] => p.eval α) hp
  simp only [eval_sub, eval_X, eval_C, sub_self] at hz
  exact h (sub_eq_zero.mp hz.symm)

/-- At any actual two-cut window with a different observed corner, the entire
matrix is regular at this pole, in the original and physical fields. -/
theorem ordinary_second_pole_actual_regular_window {N M p : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (A : OneTailActualCap D.diagram w) (α : Low)
    (hc : oneTailBand D p w j 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹) :
    MatrixRegularAt (noTailTopEval w) α (oneTailBand D p w j) ∧
      ∃ P : Mat Kphys, P.map inc = oneTailBand D p w j ∧
        MatrixRegularAt (markedCapRawEval w) α P := by
  obtain ⟨P, hP, ⟨obs⟩⟩ := ordinary_second_pole_actual_window D hN hw hp cuts hj hjM A α
  obtain ⟨hC, hR⟩ := ordinary_second_pole_regular_of_other_corner hw obs hc
  exact ⟨hC, P, hP, hR⟩

/-- Force both actual mate tensors at the second pole from the original paired
window identity and the two source full corners at that pole. Both mate reads
come from the transported grid and their genuine cap flags. -/
theorem ordinary_second_pole_original_doubled {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (α : Low) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    let g := liveCapGaugeResidue α A.lowerInverse A.no_zero
    let g' := liveCapGaugeResidue α B.lowerInverse B.no_zero
    (oneTailBand (f false) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹) →
    (oneTailBand (f true) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹) →
    ∃ (P Q : Mat Kphys) (r l r' l' : PS),
      P.map inc = oneTailBand (h false) p w j ∧ Q.map inc = oneTailBand (h true) p w j ∧
      HasClearedLiveMatrix (markedCapRawEval w) α P
        (-coframeTensor w ((↑g⁻¹ : PS) * r) (l * (g : PS))) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α Q
        (-coframeTensor w ((↑g'⁻¹ : PS) * r') (l' * (g' : PS))) ∧
      PowerSeries.constantCoeff (l * (g : PS)) = 1 ∧
      PowerSeries.constantCoeff (l' * (g' : PS)) = 1 ∧
      oneTailBand (h false) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ ∧
      oneTailBand (h true) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹ ∧
      Nonempty (SecondPoleBorderReceipt α g P) ∧
      Nonempty (SecondPoleBorderReceipt α g' Q) := by
  intro f h g g' hs hs'
  obtain ⟨P, hp', ⟨x⟩⟩ := ordinary_second_pole_actual_window (h false) hN hw hp cH hj hjM A α
  obtain ⟨Q, hq', ⟨y⟩⟩ := ordinary_second_pole_actual_window (h true) hN hw hp cHr hj hjM B α
  have hPair := ordinary_one_tail_original_band_pair hF hH hwhole hNF hNH hN hp hjM
  change oneTailBand (h false) p w j + oneTailBand (h true) p w j =
    oneTailBand (f false) p w j + oneTailBand (f true) p w j at hPair
  have hc := congrArg (fun P : Mat CohField => P 0 (Fin.last w)) hPair
  simp only [Matrix.add_apply, hs, hs'] at hc
  obtain ⟨r, l, r', l', hP, hQ, _, _, hl, hl', hk, hk', cP, cQ⟩ :=
    second_pole_both_occupied hw α x y hc
  exact ⟨P, Q, r, l, r', l', hp', hq', hP, hQ, hl, hl', hk, hk', cP, cQ⟩

end OriginalWindow

end SkewRestorationBash
