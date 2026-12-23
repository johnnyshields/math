/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.TerminalCutIdentification
import SkewRestorationClock.TerminalFieldTransport
import SkewRestorationClock.TerminalHighObservation

/-!
# Complete physical terminal coframes in the selected field

At two actual square cuts, solve the preceding square over the omitted-letter
field and retain its whole crossing into the actual local square. The
polynomial response then evaluates in the original field to the coframe of
the same profile, through the inclusive terminal degree.
-/

namespace SkewRestorationClock

open MvPolynomial SkewCornerDescent.Matrix SkewCofactorIndependence
open SkewAreaInduction SkewCoframeRigidity.Coframe
open scoped BigOperators Matrix

noncomputable section

private abbrev TerminalCoeff (q w : ℕ) (hq : 0 < q) :=
  TerminalCoefficientField (terminalRawWindow q w hq)

private abbrev TerminalPoly (q w : ℕ) (hq : 0 < q) :=
  MvPolynomial (Fin (w + 1)) (TerminalCoeff q w hq)

local notation "Kphys" => PhysicalCoframeField

private abbrev terminalEval (q w : ℕ) (hq : 0 < q) : TerminalPoly q w hq →+* Kphys :=
  terminalOriginalEval (terminalRawWindow q w hq)

private abbrev terminalScalarEval (q w : ℕ) (hq : 0 < q) : TerminalCoeff q w hq →+* Kphys :=
  (terminalEval q w hq).comp C

private theorem terminal_raw_eval_physical (q w : ℕ) (hq : 0 < q) (k : ℕ) :
    terminalEval q w hq (selectedTerminalRaws q w (terminalRawBase q w hq) k) =
      physicalCoframeLetters k := by
  rw [terminal_selected_raw_eval_actual]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [CornerGluing.hPos_zero]
  · let p : ℕ+ := ⟨k, hk⟩
    change originalMap (CornerGluing.hPos (p : ℕ)) = originalMap (SkewGluing.hPos (p : ℕ))
    simp only [CornerGluing.hPos_pnat, SkewGluing.hPos_pnat]

private theorem terminal_scalar_raw_before (q w : ℕ) (hq : 0 < q) {k : ℕ} (hk : k < q) :
    terminalScalarEval q w hq (terminalRawBase q w hq k) = physicalCoframeLetters k := by
  rw [← terminal_raw_eval_physical q w hq k,
    selected_terminal_raw_before q w (terminalRawBase q w hq) hk]
  rfl

private theorem terminal_signed_scalar_before (q w : ℕ) (hq : 0 < q) {d : ℤ} (hd : d < q) :
    terminalScalarEval q w hq (letterOf (terminalRawBase q w hq) d) =
      letterOf physicalCoframeLetters d := by
  by_cases hn : d < 0
  · rw [letterOf_of_neg (terminalRawBase q w hq) hn,
      letterOf_of_neg physicalCoframeLetters hn, map_zero]
  · rw [letterOf_of_nonneg (terminalRawBase q w hq) (not_lt.mp hn),
      letterOf_of_nonneg physicalCoframeLetters (not_lt.mp hn)]
    exact terminal_scalar_raw_before q w hq (by omega)

private theorem terminal_signed_raw_eval_physical (q w : ℕ) (hq : 0 < q) (d : ℤ) :
    terminalEval q w hq (terminalSymbolicRaw q w (terminalRawBase q w hq) d) =
      letterOf physicalCoframeLetters d := by
  unfold terminalSymbolicRaw
  by_cases hn : d < 0
  · rw [ite_eq_left hn, map_zero, letterOf_of_neg physicalCoframeLetters hn]
  · rw [ite_eq_right hn, terminal_raw_eval_physical,
      letterOf_of_nonneg physicalCoframeLetters (not_lt.mp hn)]

private theorem terminal_map_matrix_inverse {J K L : Type*}
    [Fintype J] [DecidableEq J] [Field K] [Field L] (φ : K →+* L) (A : Matrix J J K) :
    (A⁻¹).map φ = (A.map φ)⁻¹ := by
  change φ.mapMatrix A⁻¹ = (φ.mapMatrix A)⁻¹
  symm
  rw [Matrix.inv_def, Matrix.inv_def, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext i j
  simp [Ring.inverse_eq_inv']

private theorem terminal_physical_proper_isUnit {n : ℕ} {B : BetaDiagram (n + 1)}
    (hB : B.Connected) : IsUnit (properMatrixOf physicalCoframeLetters B) := by
  have he : physicalEmbed.mapMatrix (properMatrixOf physicalCoframeLetters B) =
      properMatrixOf SkewCoframeRigidity.UnitCase.normLetters B := by
    rw [← properMatrixOf_map]
    exact congrArg (fun f => properMatrixOf f B) (funext physicalEmbed_letter)
  have hd : (properMatrixOf physicalCoframeLetters B).det ≠ 0 := by
    intro hz
    have he' := congrArg Matrix.det he
    rw [← RingHom.map_det, hz, map_zero] at he'
    exact SkewCoframeRigidity.UnitCase.properDet_normLetters_ne_zero hB he'.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hd.isUnit

section LiteralBoards

variable {n : ℕ} (B : BetaDiagram (n + 1)) (q w : ℕ)

/-- The actual matched seats retained by the cut immediately after the window. -/
abbrev TerminalBoundedSeat := BeforeCut (rowPos B) (q + w + 1)

private abbrev boundedRow (i : TerminalBoundedSeat B q w) : ℕ := rowPos B i.val
private abbrev boundedCol (i : TerminalBoundedSeat B q w) : ℕ := colPos B i.val

/-- Actual matched seats before the first cut, with both flags retained. -/
abbrev TerminalPrecedingSeat := BeforeCut (boundedRow B q w) q

/-- Actual matched seats between the two cuts, including a possible terminal unit. -/
abbrev TerminalLocalSeat := FromCut (boundedRow B q w) q

private abbrev precedingRow (i : TerminalPrecedingSeat B q w) := boundedRow B q w i.val
private abbrev precedingCol (i : TerminalPrecedingSeat B q w) := boundedCol B q w i.val
private abbrev localRow (i : TerminalLocalSeat B q w) := boundedRow B q w i.val
private abbrev localCol (i : TerminalLocalSeat B q w) := boundedCol B q w i.val

variable (hq : 0 < q)

/-- The actual earlier square in the field excluding the selected raws. -/
def terminalPrecedingMatrix : Matrix (TerminalPrecedingSeat B q w) (TerminalPrecedingSeat B q w)
    (TerminalCoeff q w hq) :=
  cutRawMatrix (letterOf (terminalRawBase q w hq)) (precedingRow B q w) (precedingCol B q w)

/-- The literal terminal square in the same coefficient field. Both its row
and column flags are the original ones, not native flags assigned to the mate. -/
def terminalLocalMatrix : Matrix (TerminalLocalSeat B q w) (TerminalLocalSeat B q w)
    (TerminalCoeff q w hq) :=
  cutRawMatrix (letterOf (terminalRawBase q w hq)) (localRow B q w) (localCol B q w)

private def precedingOutput (i : TerminalPrecedingSeat B q w) : TerminalCoeff q w hq :=
  -((terminalPrecedingMatrix B q w hq)⁻¹ *ᵥ
    fun j => terminalRawBase q w hq (precedingRow B q w j)) i

/-- The preceding coframe uses only the actual earlier solve and its original
absolute column labels. Its constant coefficient is the fixed unit. -/
def terminalActualPreceding : ℕ → TerminalCoeff q w hq :=
  terminalPrecedingCoefficients (precedingCol B q w) (precedingOutput B q w hq)

variable (hl : HasSquareCutBefore (rowPos B) (colPos B) q)
variable (hu : HasSquareCutBefore (rowPos B) (colPos B) (q + w + 1))

/-- Row positions inside the terminal window, measured from its actual cut. -/
def terminalActualRows : TerminalLocalSeat B q w ↪ Fin (w + 1) where
  toFun j := ⟨localRow B q w j - q, by
    have he := terminal_seat_bounds hl hu j
    change rowPos B j.val.val - q < w + 1
    omega⟩
  inj' := by
    intro i j h
    have hi := (terminal_seat_bounds hl hu i).1
    have hj := (terminal_seat_bounds hl hu j).1
    have he := congrArg Fin.val h
    change rowPos B i.val.val - q = rowPos B j.val.val - q at he
    exact Subtype.ext (Subtype.ext ((rowPos_strictAnti B).injective (by omega)))

/-- Column positions inside the same physical window, measured separately. -/
def terminalActualCols : TerminalLocalSeat B q w ↪ Fin (w + 1) where
  toFun j := ⟨localCol B q w j - q, by
    have he := terminal_seat_bounds hl hu j
    change colPos B j.val.val - q < w + 1
    omega⟩
  inj' := by
    intro i j h
    have hi := (terminal_seat_bounds hl hu i).2.2.1
    have hj := (terminal_seat_bounds hl hu j).2.2.1
    have he := congrArg Fin.val h
    change colPos B i.val.val - q = colPos B j.val.val - q at he
    exact Subtype.ext (Subtype.ext ((colPos_strictAnti B).injective (by omega)))

private theorem terminalActualRows_absolute (j : TerminalLocalSeat B q w) :
    q + (terminalActualRows B q w hl hu j).val = localRow B q w j := by
  have h := (terminal_seat_bounds hl hu j).1
  change q + (rowPos B j.val.val - q) = rowPos B j.val.val
  omega

private theorem terminalActualCols_absolute (j : TerminalLocalSeat B q w) :
    q + (terminalActualCols B q w hl hu j).val = localCol B q w j := by
  have h := (terminal_seat_bounds hl hu j).2.2.1
  change q + (colPos B j.val.val - q) = colPos B j.val.val
  omega

/-- The complete embedded inverse of the actual local weak square. -/
def terminalActualInverse : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq) :=
  embeddedNegativeInverse (terminalActualRows B q w hl hu) (terminalActualCols B q w hl hu)
    (terminalLocalMatrix B q w hq)⁻¹

private def localOutput (j : TerminalLocalSeat B q w) : TerminalPoly q w hq :=
  -((((terminalLocalMatrix B q w hq)⁻¹).map
    (C : TerminalCoeff q w hq →+* TerminalPoly q w hq)) *ᵥ
    (measuredTerminalIncoming q w (terminalRawBase q w hq) (terminalActualPreceding B q w hq) ∘
      terminalActualRows B q w hl hu)) j

/-- The complete coframe clip as a polynomial in the coframe variable, with
coefficients polynomials in the selected absolute raw variables. -/
def terminalActualCoframe : Polynomial (TerminalPoly q w hq) :=
  1 + ((∑ j, Polynomial.monomial (precedingCol B q w j) (C (precedingOutput B q w hq j))) +
    ∑ j, Polynomial.monomial (localCol B q w j) (localOutput B q w hq hl hu j))

/-- The selected polynomial of the terminal coframe evaluates to the complete
physical coframe of the cut before `q+w+1`. Both the earlier solve and the
crossing into the terminal square keep their own original flags. -/
theorem terminal_actual_coframe_map (hB : B.Connected) (hwq : w < q) :
    (terminalActualCoframe B q w hq hl hu).map (terminalEval q w hq) =
      coframeBeforeCut B (q + w + 1) := by
  classical
  let r := boundedRow B q w
  let s := boundedCol B q w
  let A := cutRawMatrix (letterOf physicalCoframeLetters) r s
  let A₀ := A.toSquareBlockProp (fun i => r i < q)
  let A₁ := A.toSquareBlockProp (fun i => ¬ r i < q)
  let A₁₀ := A.toBlock (fun i => ¬ r i < q) (fun i => r i < q)
  let a := terminalRawBase q w hq
  let f := terminalEval q w hq
  let f₀ := terminalScalarEval q w hq
  let b : TerminalBoundedSeat B q w → Kphys := physicalCoframeLetters ∘ r
  let b₀ : TerminalPrecedingSeat B q w → Kphys := b ∘ Subtype.val
  let b₁ : TerminalLocalSeat B q w → Kphys := b ∘ Subtype.val
  let e := cutFlagEquiv r q
  have hneg (d : ℤ) (hd : d < 0) : letterOf physicalCoframeLetters d = 0 :=
    letterOf_of_neg _ hd
  obtain ⟨hMat, hb⟩ := terminal_cut_profile_inputs B physicalCoframeLetters
  have hA : IsUnit A := actual_square_before_terminal_cut_isUnit (letterOf physicalCoframeLetters)
    hneg (rowPos B) (colPos B) (q + w + 1) hu (by
      rw [hMat]
      exact terminal_physical_proper_isUnit hB)
  have hActual : (properMatrixOf physicalCoframeLetters B).toSquareBlockProp
      (fun j => rowPos B j < q + w + 1) = A := by
    rw [← hMat]
    ext i j : 1
    change letterOf physicalCoframeLetters ((rowPos B i.val : ℤ) - colPos B j.val) =
      letterOf physicalCoframeLetters ((rowPos B i.val : ℤ) - colPos B j.val)
    rfl
  have hcut : HasSquareCutBefore r s q := fun j => hl j.val
  have hPreMap : (terminalPrecedingMatrix B q w hq).map f₀ = A₀ := by
    ext i j : 1
    change f₀ (letterOf a ((r i.val : ℤ) - s j.val)) =
      letterOf physicalCoframeLetters ((r i.val : ℤ) - s j.val)
    have hi : r i.val < q := i.property
    exact terminal_signed_scalar_before q w hq (by omega)
  have hLocMap : (terminalLocalMatrix B q w hq).map f₀ = A₁ := by
    ext i j : 1
    change f₀ (letterOf a ((r i.val : ℤ) - s j.val)) =
      letterOf physicalCoframeLetters ((r i.val : ℤ) - s j.val)
    have hi : r i.val ≤ q + w := (terminal_seat_bounds hl hu i).2.1
    have hj : q ≤ s j.val := (terminal_seat_bounds hl hu j).2.2.1
    exact terminal_signed_scalar_before q w hq (by omega)
  have hPreInv : ((terminalPrecedingMatrix B q w hq)⁻¹).map f₀ = A₀⁻¹ := by
    rw [terminal_map_matrix_inverse, hPreMap]
  have hLocInv : ((terminalLocalMatrix B q w hq)⁻¹).map f₀ = A₁⁻¹ := by
    rw [terminal_map_matrix_inverse, hLocMap]
  have hPreVector : f₀ ∘ (fun j : TerminalPrecedingSeat B q w => a (r j.val)) = b₀ := by
    funext j
    exact terminal_scalar_raw_before q w hq j.property
  have hPreOut (i : TerminalPrecedingSeat B q w) :
      f₀ (precedingOutput B q w hq i) = -(A₀⁻¹ *ᵥ b₀) i := by
    rw [precedingOutput, map_neg, RingHom.map_mulVec]
    change -((((terminalPrecedingMatrix B q w hq)⁻¹).map f₀) *ᵥ
      (f₀ ∘ fun j : TerminalPrecedingSeat B q w => a (r j.val))) i = _
    rw [hPreInv, hPreVector]
  have hCol (j : TerminalPrecedingSeat B q w) : s j.val < q := (hcut j.val).mp j.property
  have hIncoming :
      f ∘ (measuredTerminalIncoming q w a (terminalActualPreceding B q w hq) ∘
        terminalActualRows B q w hl hu) = b₁ - A₁₀ *ᵥ (A₀⁻¹ *ᵥ b₀) := by
    funext i
    change f (measuredTerminalIncoming q w a
      (terminalPrecedingCoefficients (fun j : TerminalPrecedingSeat B q w => s j.val)
        (precedingOutput B q w hq)) (terminalActualRows B q w hl hu i)) = _
    rw [← selected_terminal_crossing_rhs q w a _ (precedingOutput B q w hq) hCol]
    simp only [map_add, map_sum, map_mul, terminalActualRows_absolute]
    have he (d : ℤ) : f (terminalSymbolicRaw q w a d) = letterOf physicalCoframeLetters d :=
      terminal_signed_raw_eval_physical q w hq d
    simp only [he]
    change letterOf physicalCoframeLetters (r i.val : ℤ) +
        ∑ j : TerminalPrecedingSeat B q w, letterOf physicalCoframeLetters
          ((r i.val : ℤ) - s j.val) * f₀ (precedingOutput B q w hq j) =
      b₁ i - ∑ j : TerminalPrecedingSeat B q w, A₁₀ i j * (A₀⁻¹ *ᵥ b₀) j
    have hCross (j : TerminalPrecedingSeat B q w) :
        A₁₀ i j = letterOf physicalCoframeLetters ((r i.val : ℤ) - s j.val) := rfl
    have hb₁ : b₁ i = physicalCoframeLetters (r i.val) := rfl
    simp only [letterOf_natCast, hPreOut, hCross, hb₁, mul_neg,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hLocOut (i : TerminalLocalSeat B q w) :
      f (localOutput B q w hq hl hu i) = -(A₁⁻¹ *ᵥ (b₁ - A₁₀ *ᵥ (A₀⁻¹ *ᵥ b₀))) i := by
    rw [localOutput, map_neg, RingHom.map_mulVec]
    change -((((terminalLocalMatrix B q w hq)⁻¹).map f₀) *ᵥ
      (f ∘ (measuredTerminalIncoming q w a (terminalActualPreceding B q w hq) ∘
        terminalActualRows B q w hl hu))) i = _
    rw [hLocInv, hIncoming]
  unfold terminalActualCoframe coframeBeforeCut
  rw [hActual, ← hb]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]
  change 1 + ((∑ j : TerminalPrecedingSeat B q w, Polynomial.monomial (s j.val)
      (f₀ (precedingOutput B q w hq j))) +
      ∑ j : TerminalLocalSeat B q w, Polynomial.monomial (s j.val)
        (f (localOutput B q w hq hl hu j))) =
    1 + ∑ j : TerminalBoundedSeat B q w, Polynomial.monomial (s j) (-(A⁻¹ *ᵥ b) j)
  rw [← e.sum_comp (fun j => Polynomial.monomial (s j) (-(A⁻¹ *ᵥ b) j)), Fintype.sum_sum_type]
  refine congrArg (fun x : Polynomial Kphys => 1 + x) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun i _ => congrArg (Polynomial.monomial (s i.val)) ?_
    rw [hPreOut i]
    exact congrArg Neg.neg (inverse_mulVec_before_cut (letterOf physicalCoframeLetters)
      hneg r s q hcut hA b i).symm
  · refine Finset.sum_congr rfl fun i _ => congrArg (Polynomial.monomial (s i.val)) ?_
    rw [hLocOut i]
    exact congrArg Neg.neg (inverse_mulVec_from_terminal_cut (letterOf physicalCoframeLetters)
      hneg r s q hcut hA b i).symm

/-- At each exponent through the true terminal one, the affine symbolic
coframe measures the unchanged original profile's coframe. -/
theorem terminal_actual_coframe_coeff_eval (hB : B.Connected) (hwq : w < q)
    {k : ℕ} (hk : k ≤ q + w) :
    terminalEval q w hq ((terminalActualCoframe B q w hq hl hu).coeff k) =
      (physicalCoframe B).coeff k := by
  rw [← Polynomial.coeff_map, terminal_actual_coframe_map B q w hq hl hu hB hwq]
  exact (physical_coframe_coeff_eq_before_cut hB hu (Nat.lt_succ_iff.mpr hk)).symm

/-- The actual preceding coframe has constant coefficient one. -/
theorem terminal_actual_preceding_unit : terminalActualPreceding B q w hq 0 = 1 :=
  terminal_preceding_constant (precedingCol B q w) (precedingOutput B q w hq)
    (fun j => colPos_pos B j.val.val)

private theorem terminal_map_embedded {I J T K L : Type*}
    [Fintype I] [Fintype J] [DecidableEq T] [CommRing K] [CommRing L]
    (f : K →+* L) (rows : I ↪ T) (cols : J ↪ T) (M : Matrix J I K) :
    (embeddedNegativeInverse rows cols M).map f =
      embeddedNegativeInverse rows cols (M.map f) := by
  let er : Matrix I T K := (1 : Matrix T T K).submatrix rows id
  let ec : Matrix J T K := (1 : Matrix T T K).submatrix cols id
  have hr : er.map f = (1 : Matrix T T L).submatrix rows id := by
    ext i j
    change f ((1 : Matrix T T K) (rows i) j) = (1 : Matrix T T L) (rows i) j
    by_cases h : rows i = j <;> simp [Matrix.one_apply, h]
  have hc : ec.transpose.map f = ((1 : Matrix T T L).submatrix cols id).transpose := by
    ext i j
    change f ((1 : Matrix T T K) (cols j) i) = (1 : Matrix T T L) (cols j) i
    by_cases h : cols j = i <;> simp [Matrix.one_apply, h]
  change ((-(ec.transpose * M * er) : Matrix T T K)).map f = _
  rw [Matrix.map_neg f (map_neg f), Matrix.map_mul, Matrix.map_mul, hc, hr]
  rfl

private theorem terminal_embedded_action {I J T L : Type*}
    [Fintype I] [Fintype J] [Fintype T] [DecidableEq T] [CommRing L]
    (rows : I ↪ T) (cols : J ↪ T) (M : Matrix J I L) (v : T → L) (k : T) :
    (embeddedNegativeInverse rows cols M *ᵥ v) k =
      ∑ j : J, if k = cols j then -(M *ᵥ (v ∘ rows)) j else 0 := by
  let er := (1 : Matrix T T L).submatrix rows id
  let ec := ((1 : Matrix T T L).submatrix cols id).transpose
  have hr : er *ᵥ v = v ∘ rows := by
    funext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (rows i) (Finset.mem_univ _)]
    · change (1 : Matrix T T L) (rows i) (rows i) * v (rows i) = v (rows i)
      rw [Matrix.one_apply_eq, one_mul]
    · intro j _ hj
      change (1 : Matrix T T L) (rows i) j * v j = 0
      rw [Matrix.one_apply_ne' hj, zero_mul]
  change ((-(ec * M * er)) *ᵥ v) k = _
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hr,
    Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change -((1 : Matrix T T L) (cols j) k * (M *ᵥ (v ∘ rows)) j) = _
  by_cases he : k = cols j
  · subst k
    rw [Matrix.one_apply_eq, one_mul, ite_eq_left rfl]
  · rw [ite_eq_right he, Matrix.one_apply_ne' he, zero_mul, neg_zero]

/-- The actual coframe clip has precisely the measured coframe coefficients:
the preceding coframe below the cut and the complete embedded weak inverse
acting on the measured incoming column on the inclusive window. -/
theorem terminal_actual_coframe_coeff_measured {k : ℕ} (hk : k ≤ q + w) :
    (terminalActualCoframe B q w hq hl hu).coeff k =
      measuredTerminalCoframe q w (terminalRawBase q w hq)
        (terminalActualPreceding B q w hq) (terminalActualInverse B q w hq hl hu) k := by
  classical
  unfold terminalActualCoframe measuredTerminalCoframe
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hqk : q ≤ k
  · have hwin : q ≤ k ∧ k - q < w + 1 := ⟨hqk, by omega⟩
    let i : Fin (w + 1) := ⟨k - q, hwin.2⟩
    have hi : q + i.val = k := by dsimp only [i]; omega
    have hzero : (1 : Polynomial (TerminalPoly q w hq)).coeff k = 0 := by
      exact Polynomial.coeff_one.trans (ite_eq_right (by omega))
    have hpast (j : TerminalPrecedingSeat B q w) : precedingCol B q w j ≠ k := by
      have hj := (hl j.val.val).mp j.property
      change colPos B j.val.val ≠ k
      omega
    rw [dite_eq_left hwin, hzero, terminalActualInverse, terminal_map_embedded,
      terminal_embedded_action]
    change _ = ∑ j : TerminalLocalSeat B q w, if i = terminalActualCols B q w hl hu j
      then localOutput B q w hq hl hu j else 0
    simp only [hpast, ite_false, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := terminalActualCols_absolute B q w hl hu j
    have he : localCol B q w j = k ↔ i = terminalActualCols B q w hl hu j := by
      constructor
      · intro hh
        exact Fin.ext (by omega)
      · intro hh
        have hh' := congrArg Fin.val hh
        omega
    simp only [he]
  · have hloc (j : TerminalLocalSeat B q w) : localCol B q w j ≠ k := by
      have hj := (terminal_seat_bounds hl hu j).2.2.1
      change colPos B j.val.val ≠ k
      omega
    rw [dite_eq_right (fun h => hqk h.1)]
    simp only [hloc, ite_false, Finset.sum_const_zero, add_zero, Polynomial.coeff_one,
      terminalActualPreceding, terminalPrecedingCoefficients,
      map_add, map_sum, apply_ite (C : TerminalCoeff q w hq →+* TerminalPoly q w hq),
      map_one, map_zero]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    by_cases he : precedingCol B q w j = k
    · rw [ite_eq_left he, ite_eq_left he.symm]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]

/-- The measured coframe with the actual complete embedded inverse evaluates
through the inclusive terminal degree to the unchanged profile. -/
theorem terminal_actual_measured_coframe_eval (hB : B.Connected) (hwq : w < q)
    {k : ℕ} (hk : k ≤ q + w) :
    terminalEval q w hq (measuredTerminalCoframe q w (terminalRawBase q w hq)
      (terminalActualPreceding B q w hq) (terminalActualInverse B q w hq hl hu) k) =
      (physicalCoframe B).coeff k := by
  rw [← terminal_actual_coframe_coeff_measured B q w hq hl hu hk]
  exact terminal_actual_coframe_coeff_eval B q w hq hl hu hB hwq hk

include hl hu in
/-- The physical terminal square is nonsingular in the field excluding the
selected raws. Both cuts are actual, and are not replaced by separately
assumed inverse laws on a putative weak board. -/
theorem terminal_actual_local_matrix_isUnit (hB : B.Connected) (hwq : w < q) :
    IsUnit (terminalLocalMatrix B q w hq) := by
  classical
  let r := boundedRow B q w
  let s := boundedCol B q w
  let A := cutRawMatrix (letterOf physicalCoframeLetters) r s
  let A₁ := A.toSquareBlockProp (fun i => ¬ r i < q)
  let e := cutFlagEquiv r q
  have hneg (d : ℤ) (hd : d < 0) : letterOf physicalCoframeLetters d = 0 :=
    letterOf_of_neg _ hd
  have hcut : HasSquareCutBefore r s q := fun j => hl j.val
  have hA : IsUnit A := actual_square_before_terminal_cut_isUnit (letterOf physicalCoframeLetters)
    hneg (rowPos B) (colPos B) _ hu (by
      rw [(terminal_cut_profile_inputs B physicalCoframeLetters).1]
      exact terminal_physical_proper_isUnit hB)
  have hSub : IsUnit (A⁻¹.submatrix e e) :=
    (Matrix.isUnit_submatrix_equiv e e).mpr (Matrix.isUnit_nonsing_inv_iff.mpr hA)
  rw [full_inverse_reindexed_at_cut (letterOf physicalCoframeLetters) hneg r s q hcut hA] at hSub
  have hUnit : IsUnit A₁ :=
    Matrix.isUnit_nonsing_inv_iff.mp (Matrix.isUnit_fromBlocks_zero₁₂.mp hSub).2
  let f := terminalScalarEval q w hq
  have hMap : f.mapMatrix (terminalLocalMatrix B q w hq) = A₁ := by
    ext i j : 1
    change f (letterOf (terminalRawBase q w hq) ((r i.val : ℤ) - s j.val)) =
      letterOf physicalCoframeLetters ((r i.val : ℤ) - s j.val)
    have hi : r i.val ≤ q + w := (terminal_seat_bounds hl hu i).2.1
    have hj : q ≤ s j.val := (terminal_seat_bounds hl hu j).2.2.1
    exact terminal_signed_scalar_before q w hq (by omega)
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  rw [← hMap, ← RingHom.map_det] at hd
  have hd₀ : (terminalLocalMatrix B q w hq).det ≠ 0 := fun h => hd (by rw [h, map_zero])
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hd₀.isUnit

/-- The complete physical raw matrix on the local window, before choosing
either of the actual row and column flag sets. -/
def terminalWindowRawMatrix : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq) :=
  fun i j => letterOf (terminalRawBase q w hq) ((i.val : ℤ) - j.val)

theorem terminal_local_matrix_eq_raw_submatrix :
    terminalLocalMatrix B q w hq = (terminalWindowRawMatrix q w hq).submatrix
      (terminalActualRows B q w hl hu) (terminalActualCols B q w hl hu) := by
  ext i j : 1
  change letterOf (terminalRawBase q w hq) ((localRow B q w i : ℤ) - localCol B q w j) =
    letterOf (terminalRawBase q w hq)
      (((terminalActualRows B q w hl hu i).val : ℤ) - (terminalActualCols B q w hl hu j).val)
  congr 1
  have hi := terminalActualRows_absolute B q w hl hu i
  have hj := terminalActualCols_absolute B q w hl hu j
  omega

private def terminalFlagEquiv {I T : Type*} [Fintype I] (e : I ↪ T) :
    I ≃ ((Finset.univ.map e : Finset T) : Type _) := by
  refine Equiv.ofBijective
    (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => e.injective (congrArg Subtype.val h)
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
    exact ⟨i, Subtype.ext hi⟩

/-- Put the literal window into the finset representation consumed by the
terminal spectrum theorem. This changes neither flags nor the embedded
inverse; the two inverse laws are for the full physical raw submatrix. -/
theorem terminal_actual_inverse_on_finset_flags (hB : B.Connected) (hwq : w < q) :
    let I := Finset.univ.map (terminalActualRows B q w hl hu)
    let J := Finset.univ.map (terminalActualCols B q w hl hu)
    let T := terminalWindowRawMatrix q w hq
    ∃ L : Matrix J I (TerminalCoeff q w hq),
      I.card = J.card ∧
      T.submatrix (Subtype.val : I → Fin (w + 1)) (Subtype.val : J → Fin (w + 1)) * L =
        (1 : Matrix I I (TerminalCoeff q w hq)) ∧
      L * T.submatrix (Subtype.val : I → Fin (w + 1)) (Subtype.val : J → Fin (w + 1)) =
        (1 : Matrix J J (TerminalCoeff q w hq)) ∧
      terminalActualInverse B q w hq hl hu = terminalWeakInverse I J L := by
  classical
  intro I J T
  let e := terminalActualRows B q w hl hu
  let g := terminalActualCols B q w hl hu
  let eI : TerminalLocalSeat B q w ≃ I := terminalFlagEquiv e
  let eJ : TerminalLocalSeat B q w ≃ J := terminalFlagEquiv g
  let M := terminalLocalMatrix B q w hq
  let L := M⁻¹.submatrix eJ.symm eI.symm
  have he (i : I) : e (eI.symm i) = i.val := congrArg Subtype.val (eI.apply_symm_apply i)
  have hg (j : J) : g (eJ.symm j) = j.val := congrArg Subtype.val (eJ.apply_symm_apply j)
  have hRaw : T.submatrix (Subtype.val : I → Fin (w + 1))
      (Subtype.val : J → Fin (w + 1)) = M.submatrix eI.symm eJ.symm := by
    rw [show M = T.submatrix e g from terminal_local_matrix_eq_raw_submatrix B q w hq hl hu]
    ext i j : 1
    change T i.val j.val = T (e (eI.symm i)) (g (eJ.symm j))
    rw [he, hg]
  have huM := (Matrix.isUnit_iff_isUnit_det _).mp
    (terminal_actual_local_matrix_isUnit B q w hq hl hu hB hwq)
  refine ⟨L, by simp [I, J], ?_, ?_, ?_⟩
  · rw [hRaw, show L = M⁻¹.submatrix eJ.symm eI.symm from rfl, Matrix.submatrix_mul_equiv,
      Matrix.mul_nonsing_inv _ huM, Matrix.submatrix_one_equiv]
  · rw [hRaw, show L = M⁻¹.submatrix eJ.symm eI.symm from rfl, Matrix.submatrix_mul_equiv,
      Matrix.nonsing_inv_mul _ huM, Matrix.submatrix_one_equiv]
  let E : Matrix (TerminalLocalSeat B q w) (Fin (w + 1)) (TerminalCoeff q w hq) :=
    (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)).submatrix e id
  let G : Matrix (Fin (w + 1)) (TerminalLocalSeat B q w) (TerminalCoeff q w hq) :=
    ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)).submatrix g id).transpose
  let E₀ : Matrix I (Fin (w + 1)) (TerminalCoeff q w hq) :=
    (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)).submatrix
      (Subtype.val : I → Fin (w + 1)) id
  let G₀ : Matrix (Fin (w + 1)) J (TerminalCoeff q w hq) :=
    ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)).submatrix
      (Subtype.val : J → Fin (w + 1)) id).transpose
  have hE : E₀ = E.submatrix eI.symm id := by
    ext i j : 1
    change (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)) i.val j =
      (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)) (e (eI.symm i)) j
    rw [he]
  have hG : G₀ = G.submatrix id eJ.symm := by
    ext i j : 1
    change (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)) j.val i =
      (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) (TerminalCoeff q w hq)) (g (eJ.symm j)) i
    rw [hg]
  change -(G * M⁻¹ * E) = -(G₀ * L * E₀)
  simp only [hG, hE, show L = M⁻¹.submatrix eJ.symm eI.symm from rfl,
    Matrix.submatrix_mul_equiv]
  rfl

end LiteralBoards

section CellCoframes

private abbrev terminalCellBeta (D : SkewGluing.Diagram) :
    BetaDiagram ((SkewGluing.cellProfile D).1 + 1) :=
  profileBetaDiagram (SkewGluing.cellProfile D).2

/-- The selected coframe of an unchanged cell diagram at its two actual cuts. -/
def terminalCellCoframe (D : SkewGluing.Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q)
    (hu : HasPhysicalSquareCutBefore D (q + w + 1)) : Polynomial (TerminalPoly q w hq) :=
  terminalActualCoframe (terminalCellBeta D) q w hq hl hu

/-- The unchanged cell diagram's measured coframe is the actual coframe
through the inclusive terminal degree in the original field. -/
theorem terminal_cell_coframe_coeff_eval (D : SkewGluing.Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hwq : w < q) {k : ℕ} (hk : k ≤ q + w) :
    terminalOriginalEval (terminalRawWindow q w hq) ((terminalCellCoframe D q w hq hl hu).coeff k) =
      (cellPhysicalCoframe D).coeff k :=
  terminal_actual_coframe_coeff_eval (terminalCellBeta D) q w hq hl hu
    (profileBetaDiagram_connected (SkewGluing.cellProfile D).2) hwq hk

end CellCoframes

section OriginalProducts

open CornerGluing

/-- The two physical cuts in each of the four directed profiles of one cap
pair. These record only actual flag geometry, not any coefficient identity. -/
structure TerminalCapCuts (F T : SkewGluing.Diagram) (q w : ℕ) : Prop where
  whole : HasPhysicalSquareCutBefore F q ∧ HasPhysicalSquareCutBefore F (q + w + 1)
  wholeTurn : HasPhysicalSquareCutBefore (SkewGluing.rotate F) q ∧
    HasPhysicalSquareCutBefore (SkewGluing.rotate F) (q + w + 1)
  core : HasPhysicalSquareCutBefore T q ∧ HasPhysicalSquareCutBefore T (q + w + 1)
  coreTurn : HasPhysicalSquareCutBefore (SkewGluing.rotate T) q ∧
    HasPhysicalSquareCutBefore (SkewGluing.rotate T) (q + w + 1)

variable {F T : SkewGluing.Diagram} {q w : ℕ}
variable (cuts : TerminalCapCuts F T q w) (hq : 0 < q)

/-- The actual lower exterior coframe times the actual opposite anchor coframe. -/
def TerminalCapCuts.lower : Polynomial (TerminalPoly q w hq) :=
  terminalCellCoframe (SkewGluing.rotate T) q w hq cuts.coreTurn.1 cuts.coreTurn.2 *
    terminalCellCoframe F q w hq cuts.whole.1 cuts.whole.2

/-- The actual upper exterior coframe times its actual opposite anchor coframe. -/
def TerminalCapCuts.upper : Polynomial (TerminalPoly q w hq) :=
  terminalCellCoframe (SkewGluing.rotate F) q w hq cuts.wholeTurn.1 cuts.wholeTurn.2 *
    terminalCellCoframe T q w hq cuts.core.1 cuts.core.2

private theorem evaluated_cut_product (D E : SkewGluing.Diagram)
    (hlD : HasPhysicalSquareCutBefore D q) (huD : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (hwq : w < q) {k : ℕ} (hk : k ≤ q + w) :
    terminalEval q w hq ((terminalCellCoframe D q w hq hlD huD *
      terminalCellCoframe E q w hq hlE huE).coeff k) =
      (cellPhysicalCoframe D * cellPhysicalCoframe E).coeff k := by
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [Polynomial.coeff_map, Polynomial.coeff_map,
    terminal_cell_coframe_coeff_eval D q w hq hlD huD hwq (by omega),
    terminal_cell_coframe_coeff_eval E q w hq hlE huE hwq (by omega)]

/-- The original lower-cap product, in the common physical field. -/
def terminalPhysicalLowerProduct (F T : SkewGluing.Diagram) : Polynomial Kphys :=
  cellPhysicalCoframe (SkewGluing.rotate T) * cellPhysicalCoframe F

/-- The original upper-cap product, in the common physical field. -/
def terminalPhysicalUpperProduct (F T : SkewGluing.Diagram) : Polynomial Kphys :=
  cellPhysicalCoframe (SkewGluing.rotate F) * cellPhysicalCoframe T

/-- Read both lifted cap products of one actual profile in selected variables.
Apply to each profile's two outputs of `original_terminal_cap_congruence`,
retaining that theorem's one joint choice of cap match unchanged. -/
theorem terminal_original_polynomial_cap_lifts {S : Type*} [CommRing S]
    (e : S →+* Kphys) (hwq : w < q) (PL PU : Polynomial S) {k : ℕ} (hk : k ≤ q + w)
    (hPL : (PL.map e).coeff k = (terminalPhysicalLowerProduct F T).coeff k)
    (hPU : (PU.map e).coeff k = (terminalPhysicalUpperProduct F T).coeff k) :
    e (PL.coeff k) = terminalEval q w hq ((cuts.lower hq).coeff k) ∧
      e (PU.coeff k) = terminalEval q w hq ((cuts.upper hq).coeff k) := by
  have hlo : terminalEval q w hq ((cuts.lower hq).coeff k) =
      (terminalPhysicalLowerProduct F T).coeff k := by
    have he := evaluated_cut_product (q := q) (w := w) hq (SkewGluing.rotate T) F
      cuts.coreTurn.1 cuts.coreTurn.2 cuts.whole.1 cuts.whole.2 hwq (k := k) hk
    simpa only [TerminalCapCuts.lower, terminalPhysicalLowerProduct] using he
  have hup : terminalEval q w hq ((cuts.upper hq).coeff k) =
      (terminalPhysicalUpperProduct F T).coeff k := by
    have he := evaluated_cut_product (q := q) (w := w) hq (SkewGluing.rotate F) T
      cuts.wholeTurn.1 cuts.wholeTurn.2 cuts.core.1 cuts.core.2 hwq (k := k) hk
    simpa only [TerminalCapCuts.upper, terminalPhysicalUpperProduct] using he
  simp only [Polynomial.coeff_map] at hPL hPU
  exact ⟨hPL.trans hlo.symm, hPU.trans hup.symm⟩

/-- Assemble the measured affine receipt using the one actual order of the
upper and lower cap lifts. `false` denotes the lower cap. The symbol formula
is an identity of polynomials in the actual selected variables, before
taking any residue. -/
theorem terminal_measured_cap_affine_packet
    {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (ht : (c.top : ℕ) = q + w)
    (a : TerminalCoeff q w hq) (ρ : Fin (w + 1) → TerminalCoeff q w hq)
    (hmonic : ρ (Fin.last w) = 1)
    (hnormal : originalMap (cellSchur Y hY.1) =
      originalMap c.coefficient * terminalEval q w hq (C a + terminalLinearForm ρ))
    (L R : Bool → Polynomial c.RegularRing) (P Q : Bool → Polynomial (TerminalPoly q w hq))
    (d : Bool → Bool → Fin (w + 1) → TerminalCoeff q w hq)
    (r : Bool → Bool → Fin (w + 1) → Fin (w + 1) → TerminalCoeff q w hq)
    (hL : ∀ sid k, k ≤ q + w →
      c.regularEmbedding ((L sid).coeff k) = terminalEval q w hq ((P sid).coeff k))
    (hR : ∀ sid k, k ≤ q + w →
      c.regularEmbedding ((R sid).coeff k) = terminalEval q w hq ((Q sid).coeff k))
    (hOrder :
      (∀ sid k, k ≤ q + w → algebraMap Lambda c.RegularRing (cellSchur Y hY.1) ∣
          (L sid).coeff k - (R sid).coeff k) ∨
      (∀ sid k, k ≤ q + w → algebraMap Lambda c.RegularRing (cellSchur Y hY.1) ∣
          (L sid).coeff k - (R (!sid)).coeff k))
    (hSymbol : ∀ cr sid (i : Fin (w + 1)),
      (P sid).coeff (q + i.val) - (Q (if cr then !sid else sid)).coeff (q + i.val) =
        C (d cr sid i) + terminalLinearForm (r cr sid i)) :
    (∀ sid i, C a + terminalLinearForm ρ ∣
      C (d false sid i) + terminalLinearForm (r false sid i)) ∨
    (∀ sid i, C a + terminalLinearForm ρ ∣
      C (d true sid i) + terminalLinearForm (r true sid i)) := by
  have ht' : c.top = terminalRawWindow q w hq (Fin.last w) := by
    apply PNat.coe_injective
    rw [ht, terminalRawWindow_last]
  have htransport (cr : Bool) (hc : ∀ sid k, k ≤ q + w →
      algebraMap Lambda c.RegularRing (cellSchur Y hY.1) ∣
        (L sid).coeff k - (R (if cr then !sid else sid)).coeff k) :
      ∀ sid i, C a + terminalLinearForm ρ ∣ C (d cr sid i) + terminalLinearForm (r cr sid i) := by
    intro sid i
    let t := if cr then !sid else sid
    let k := q + i.val
    have hk : k ≤ q + w := by have := i.isLt; dsimp only [k]; omega
    have he : c.regularEmbedding ((L sid).coeff k - (R t).coeff k) =
        terminalEval q w hq (C (d cr sid i) + terminalLinearForm (r cr sid i)) := by
      rw [map_sub, hL _ _ hk, hR _ _ hk, ← map_sub]
      exact congrArg (terminalEval q w hq) (hSymbol cr sid i)
    exact terminal_affine_dvd_of_original_congruence (terminalRawWindow q w hq) c (Fin.last w)
      ht' a (d cr sid i) ρ (r cr sid i) hmonic hnormal
      ((L sid).coeff k) ((R t).coeff k) he (hc sid k hk)
  rcases hOrder with hs | hc
  · exact Or.inl (htransport false hs)
  · exact Or.inr (htransport true hc)

/-- Two complete affine readings of the same monic anchor agree in the
selected polynomial ring, not only at the original values of the raws.
This identifies their two selected residual rows without identifying the
preceding coframes or the interior lists. -/
theorem terminal_same_normalized_anchor_affine
    {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    (p p' : TerminalPoly q w hq)
    (hp : originalMap (cellSchur Y hY.1) = originalMap c.coefficient * terminalEval q w hq p)
    (hp' : originalMap (cellSchur Y hY.1) = originalMap c.coefficient * terminalEval q w hq p') :
    p = p' := by
  have hc : originalMap c.coefficient ≠ 0 :=
    (map_ne_zero_iff _ originalMap_injective).2 c.coefficient_ne_zero
  exact terminal_original_eval_injective (terminalRawWindow q w hq)
    (mul_left_cancel₀ hc (hp.symm.trans hp'))

end OriginalProducts

section ProductSymbols

variable {R K : Type*} [CommRing R] [Field K]

private def extendTerminalBand {w : ℕ} (v : Fin (w + 1) → R) (j : ℕ) : R :=
  if hj : j < w + 1 then v ⟨j, hj⟩ else 0

private theorem terminal_coeff_mk_conv (a b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b) = Shields.convCoeff a b n := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Shields.convCoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PowerSeries.coeff_mk, mul_comm]

private theorem terminal_coeff_mk_band {w : ℕ} (a : ℕ → R)
    (b : Fin (w + 1) → R) (i : Fin (w + 1)) :
    PowerSeries.coeff i.val (PowerSeries.mk a * PowerSeries.mk (extendTerminalBand b)) =
      ∑ j : Fin (w + 1), Shields.toeplitzLower a (w + 1) i j * b j := by
  let f := fun j => (if j ≤ i.val then a (i.val - j) else 0) * extendTerminalBand b j
  rw [terminal_coeff_mk_conv, Shields.convCoeff]
  calc
    _ = ∑ j ∈ Finset.range (i.val + 1), f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [f, ite_eq_left (Finset.mem_range_succ_iff.mp hj)]
    _ = ∑ j ∈ Finset.range (w + 1), f j := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by have := i.isLt; omega))
      intro j _ hj
      simp only [f, ite_eq_right (fun h => hj (Finset.mem_range_succ_iff.mpr h)), zero_mul]
    _ = ∑ j : Fin (w + 1), f j.val := (Fin.sum_univ_eq_sum_range f _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, Shields.toeplitzLower_apply, extendTerminalBand, dite_eq_left j.isLt]

private def terminalAffineVector (q w : ℕ) (a γ : ℕ → K)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)) :
    MvPolynomial (Fin (w + 1)) K :=
  terminalAffineForm (Shields.toeplitzLower γ (w + 1)) (terminalIncomingBase q w a γ) (P.row i)

private theorem terminal_measured_series_at (q w : ℕ) (a γ : ℕ → K)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hγ : ∀ k ≥ q, γ k = 0) {k : ℕ} (hk : k ≤ q + w) :
    PowerSeries.coeff k (PowerSeries.mk ((C : K →+* MvPolynomial (Fin (w + 1)) K) ∘ γ) +
      PowerSeries.X ^ q * PowerSeries.mk (extendTerminalBand (terminalAffineVector q w a γ P))) =
        measuredTerminalCoframe q w a γ P k := by
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  unfold measuredTerminalCoframe
  by_cases hqk : q ≤ k
  · have hi : k - q < w + 1 := by omega
    rw [ite_eq_left hqk, dite_eq_left ⟨hqk, hi⟩, PowerSeries.coeff_mk, extendTerminalBand,
      dite_eq_left hi, Function.comp_apply, hγ _ hqk, map_zero, zero_add,
      measured_terminal_weak_response]
    rfl
  · rw [ite_eq_right hqk, dite_eq_right (fun h => hqk h.1), add_zero]
    rfl

private theorem terminal_coeff_prefix_times_affine (q w : ℕ) (a γ η : ℕ → K)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)) :
    PowerSeries.coeff i.val (PowerSeries.mk ((C : K →+* MvPolynomial (Fin (w + 1)) K) ∘ η) *
      PowerSeries.mk (extendTerminalBand (terminalAffineVector q w a γ P))) =
        C (((Shields.toeplitzLower η (w + 1) * P) *ᵥ terminalIncomingBase q w a γ) i) +
          terminalLinearForm ((Shields.toeplitzLower η (w + 1) * P *
            Shields.toeplitzLower γ (w + 1)).row i) := by
  rw [terminal_coeff_mk_band]
  have he :
      Shields.toeplitzLower ((C : K →+* MvPolynomial (Fin (w + 1)) K) ∘ η) (w + 1) =
      (Shields.toeplitzLower η (w + 1)).map C := by
    ext j k : 1
    simp only [Shields.toeplitzLower_apply, Function.comp_apply, Matrix.map_apply,
      apply_ite (C : K →+* MvPolynomial (Fin (w + 1)) K), map_zero]
  rw [he]
  exact terminal_weighted_selected_symbol q w a γ (Shields.toeplitzLower η (w + 1)) P i

private theorem terminalLinearForm_add_points {w : ℕ} (a b : Fin (w + 1) → K) :
    terminalLinearForm (a + b) = terminalLinearForm a + terminalLinearForm b := by
  simp only [terminalLinearForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- The entire affine product row at the true terminal grid. Each coframe
contributes its own embedded inverse, with its own preceding Toeplitz matrix
on the right and the other actual preceding Toeplitz matrix on the left. -/
theorem terminal_measured_product_affine_symbol (q w : ℕ) (hwq : w < q)
    (a γ η : ℕ → K) (P Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hγ : ∀ k ≥ q, γ k = 0) (hη : ∀ k ≥ q, η k = 0) (i : Fin (w + 1)) :
    let G := Shields.toeplitzLower γ (w + 1)
    let U := Shields.toeplitzLower η (w + 1)
    let d := Shields.convCoeff γ η (q + i.val) +
      ((U * P) *ᵥ terminalIncomingBase q w a γ) i +
      ((G * Q) *ᵥ terminalIncomingBase q w a η) i
    Shields.convCoeff (measuredTerminalCoframe q w a γ P) (measuredTerminalCoframe q w a η Q)
      (q + i.val) = C d + terminalLinearForm ((U * P * G + G * Q * U).row i) := by
  intro G U d
  let f : K →+* MvPolynomial (Fin (w + 1)) K := C
  let g := PowerSeries.mk (f ∘ γ)
  let u := PowerSeries.mk (f ∘ η)
  let L := PowerSeries.mk (extendTerminalBand (terminalAffineVector q w a γ P))
  let R' := PowerSeries.mk (extendTerminalBand (terminalAffineVector q w a η Q))
  let k := q + i.val
  have hi : i.val ≤ w := by have := i.isLt; omega
  have hp : Shields.convCoeff (measuredTerminalCoframe q w a γ P)
        (measuredTerminalCoframe q w a η Q) k =
      PowerSeries.coeff k ((g + PowerSeries.X ^ q * L) * (u + PowerSeries.X ^ q * R')) := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Shields.convCoeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ q + w := (Finset.mem_range_succ_iff.mp hj).trans (by dsimp only [k]; omega)
    have hj'' : k - j ≤ q + w := (Nat.sub_le _ _).trans (by dsimp only [k]; omega)
    rw [terminal_measured_series_at q w a γ P hγ hj'',
      terminal_measured_series_at q w a η Q hη hj', mul_comm]
  change _ = C d + terminalLinearForm ((U * P * G + G * Q * U).row i)
  rw [hp, terminal_product_no_quadratic g u L R' (hi.trans_lt hwq)]
  have hBase : PowerSeries.coeff k (g * u) = C (Shields.convCoeff γ η k) := by
    simp only [g, u, f, terminal_coeff_mk_conv, Shields.convCoeff, Function.comp_apply,
      map_sum, map_mul]
  rw [hBase, mul_comm L u, terminal_coeff_prefix_times_affine, terminal_coeff_prefix_times_affine]
  have hRow : ((U * P * G + G * Q * U).row i) =
      ((U * P * G).row i) + ((G * Q * U).row i) := by rfl
  rw [hRow, terminalLinearForm_add_points]
  simp only [d, G, U, k, map_add]
  abel

end ProductSymbols

section ActualSymbols

variable {n : ℕ} (B : BetaDiagram (n + 1)) (q w : ℕ) (hq : 0 < q)
variable (hl : HasSquareCutBefore (rowPos B) (colPos B) q)
variable (hu : HasSquareCutBefore (rowPos B) (colPos B) (q + w + 1))

include hl in
/-- The literal preceding coframe has no output flag at or beyond the cut. -/
theorem terminal_actual_preceding_zero_after {k : ℕ} (hk : q ≤ k) :
    terminalActualPreceding B q w hq k = 0 :=
  terminal_preceding_zero_after (precedingCol B q w) (precedingOutput B q w hq) hq
    (fun j => (hl j.val.val).mp j.property) hk

variable {m : ℕ} (D : BetaDiagram (m + 1))
variable (hlD : HasSquareCutBefore (rowPos D) (colPos D) q)
variable (huD : HasSquareCutBefore (rowPos D) (colPos D) (q + w + 1))

/-- The two actual clipped coframes have the full selected product symbol
through the terminal degree, including the intercept. Neither actual
preceding coframe is replaced by the other's. -/
theorem terminal_actual_product_affine_form (hwq : w < q) (i : Fin (w + 1)) :
    let a := terminalRawBase q w hq
    let γ := terminalActualPreceding B q w hq
    let η := terminalActualPreceding D q w hq
    let P := terminalActualInverse B q w hq hl hu
    let Q := terminalActualInverse D q w hq hlD huD
    let G := Shields.toeplitzLower γ (w + 1)
    let U := Shields.toeplitzLower η (w + 1)
    let d := Shields.convCoeff γ η (q + i.val) +
      ((U * P) *ᵥ terminalIncomingBase q w a γ) i +
      ((G * Q) *ᵥ terminalIncomingBase q w a η) i
    (terminalActualCoframe B q w hq hl hu * terminalActualCoframe D q w hq hlD huD).coeff
      (q + i.val) = C d + terminalLinearForm ((U * P * G + G * Q * U).row i) := by
  intro a γ η P Q G U d
  have he :
      (terminalActualCoframe B q w hq hl hu * terminalActualCoframe D q w hq hlD huD).coeff
        (q + i.val) =
      Shields.convCoeff (measuredTerminalCoframe q w a γ P) (measuredTerminalCoframe q w a η Q)
        (q + i.val) := by
    rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Shields.convCoeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : i.val ≤ w := by have := i.isLt; omega
    have hj' := Finset.mem_range_succ_iff.mp hj
    rw [terminal_actual_coframe_coeff_measured D q w hq hlD huD (by omega),
      terminal_actual_coframe_coeff_measured B q w hq hl hu (by omega), mul_comm]
  rw [he]
  exact terminal_measured_product_affine_symbol q w hwq a γ η P Q
    (fun k hk => terminal_actual_preceding_zero_after B q w hq hl hk)
    (fun k hk => terminal_actual_preceding_zero_after D q w hq hlD hk) i


private theorem terminal_window_raw_toeplitz :
    terminalWindowRawMatrix q w hq =
      Shields.toeplitzLower (terminalRawBase q w hq) (w + 1) := by
  ext i j : 1
  change letterOf (terminalRawBase q w hq) ((i.val : ℤ) - j.val) = _
  rw [Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · have hn : 0 ≤ (i.val : ℤ) - j.val := by omega
    have he : ((i.val : ℤ) - j.val).toNat = i.val - j.val := by omega
    rw [letterOf_of_nonneg _ hn, he, ite_eq_left hij]
  · rw [letterOf_of_neg _ (by omega), ite_eq_right hij]

/-- The genuine top of the actual anchor has the complete selected affine
residual. Its last coefficient is one because the anchor's true top row is
not one of the retained proper rows, even when the terminal width is zero. -/
theorem terminal_actual_anchor_affine_form (hB : B.Connected) (hwq : w < q)
    (hSpan : SkewCoframeRigidity.Coframe.span B = q + w) :
    let a := terminalRawBase q w hq
    let γ := terminalActualPreceding B q w hq
    let H := terminalWindowRawMatrix q w hq
    let P := terminalActualInverse B q w hq hl hu
    let G := Shields.toeplitzLower γ (w + 1)
    let r := terminalResidual H P (Fin.last w)
    let d := r ⬝ᵥ terminalIncomingBase q w a γ
    let ρ := r ᵥ* G
    Shields.convCoeff (selectedTerminalRaws q w a) (terminalActualCoframe B q w hq hl hu).coeff
        (q + w) = C d + terminalLinearForm ρ ∧ ρ (Fin.last w) = 1 := by
  classical
  intro a γ H P G r d ρ
  constructor
  · let f : TerminalCoeff q w hq →+* TerminalPoly q w hq := C
    let raw := selectedTerminalRaws q w a
    let S := PowerSeries.mk raw
    let g := PowerSeries.mk (f ∘ γ)
    let L := PowerSeries.mk (extendTerminalBand (terminalAffineVector q w a γ P))
    have hγ : ∀ k ≥ q, γ k = 0 :=
      fun k hk => terminal_actual_preceding_zero_after B q w hq hl hk
    have hProduct :
        Shields.convCoeff raw (terminalActualCoframe B q w hq hl hu).coeff (q + w) =
          PowerSeries.coeff (q + w) (S * (g + PowerSeries.X ^ q * L)) := by
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Shields.convCoeff]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range_succ_iff.mp hj
      rw [terminal_actual_coframe_coeff_measured B q w hq hl hu hj',
        terminal_measured_series_at q w a γ P hγ hj', mul_comm]
      simp only [S, PowerSeries.coeff_mk, a, γ, P]
    have hSplit : S * (g + PowerSeries.X ^ q * L) =
        S * g + PowerSeries.X ^ q * (S * L) := by ring
    have hBase : PowerSeries.coeff (q + w) (S * g) =
        measuredTerminalIncoming q w a γ (Fin.last w) := by
      rw [mul_comm S g, terminal_coeff_mk_conv]
      rfl
    have hRaw :
        Shields.toeplitzLower raw (w + 1) = H.map f := by
      rw [show H = Shields.toeplitzLower a (w + 1) from terminal_window_raw_toeplitz q w hq]
      ext i j : 1
      simp only [Shields.toeplitzLower_apply, Matrix.map_apply, apply_ite f, map_zero]
      by_cases hij : j.val ≤ i.val
      · rw [ite_eq_left hij, ite_eq_left hij]
        have hi := i.isLt
        exact selected_terminal_raw_before q w a (by omega)
      · rw [ite_eq_right hij, ite_eq_right hij]
    have hVector :
        terminalAffineVector q w a γ P = (P.map f *ᵥ measuredTerminalIncoming q w a γ) := by
      funext i
      exact (measured_terminal_weak_response q w a γ P i).symm
    have hBand : PowerSeries.coeff w (S * L) =
        (H.map f *ᵥ (P.map f *ᵥ measuredTerminalIncoming q w a γ)) (Fin.last w) := by
      change PowerSeries.coeff (Fin.last w).val
        (PowerSeries.mk raw *
          PowerSeries.mk (extendTerminalBand (terminalAffineVector q w a γ P))) =
          (H.map f *ᵥ (P.map f *ᵥ measuredTerminalIncoming q w a γ)) (Fin.last w)
      rw [terminal_coeff_mk_band, hRaw, hVector, Matrix.mulVec, dotProduct]
    rw [hProduct, hSplit, map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega : q ≤ q + w), show q + w - q = w by omega, hBase, hBand,
      ← measured_terminal_residual q w a γ H P (Fin.last w)]
    exact terminal_affine_form_normal_form G (terminalIncomingBase q w a γ) r
  · obtain ⟨M, _, _, _, hP⟩ := terminal_actual_inverse_on_finset_flags B q w hq hl hu hB hwq
    have hAbsent : Fin.last w ∉ Finset.univ.map (terminalActualRows B q w hl hu) := by
      intro he
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp he
      have hAbs := terminalActualRows_absolute B q w hl hu j
      have hlo := rowPos_lt_span B j.val.val
      rw [hj] at hAbs
      change q + w = rowPos B j.val.val at hAbs
      omega
    have hone := (terminalResidual_support H _ _ M hAbsent).1
    rw [← hP] at hone
    exact normalized_terminal_raw_row w γ (terminal_actual_preceding_unit B q w hq) r hone
end ActualSymbols

end

end SkewRestorationClock
