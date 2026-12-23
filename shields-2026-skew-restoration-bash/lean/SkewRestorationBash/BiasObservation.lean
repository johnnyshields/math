/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import SkewRestorationBash.BiasEuler
import SkewRestorationBash.PhysicalRawShift

/-!
# Integral presentation of the actual cap-normalized first row

For `rs:cap-log-gradients`, a mark's actual local cap and head can have different
ranks, even in a fixed reading. Their own restricted inverses supply the creation
column and the embedded head response. The inverse multiplier contributes no
denominator to the first row: its first row is exactly the unit row. The two
remaining factors are determinants of the actual weak boards and survive modulo two.
The original same-index comparison, native cap log-gradient, and stride projections
remain separate physical inputs.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

noncomputable section

local notation "ZRaw" => MvPolynomial ℕ+ ℤ

/-- Finite Toeplitz multiplication by a column, ignoring coefficients outside its horizon. -/
def biasCoframeMatrix {w : ℕ} {R : Type*} [CommRing R] (v : Fin (w + 1) → R) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) R :=
  Shields.toeplitzLower (columnCoefficients v) (w + 1)

private theorem biasCoframeMatrix_apply {w : ℕ} {R : Type*} [CommRing R]
    (v : Fin (w + 1) → R) (i j : Fin (w + 1)) :
    biasCoframeMatrix v i j = if (j : ℕ) ≤ (i : ℕ) then
      v ⟨(i : ℕ) - (j : ℕ), (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0 := by
  rw [biasCoframeMatrix, Shields.toeplitzLower_apply]
  simp only [columnCoefficients, dite_eq_left ((Nat.sub_le (i : ℕ) (j : ℕ)).trans_lt i.isLt)]

/-- The truncated real lower shift by one of the retained physical offsets. -/
def biasFiniteShift {w : ℕ} {R : Type*} [Zero R] [One R] (q : Fin (w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) R :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + (q : ℕ) then 1 else 0

private theorem bias_coframe_column_eq_shift {w : ℕ} {R : Type*} [CommRing R]
    (v : Fin (w + 1) → R) (q i : Fin (w + 1)) :
    biasCoframeMatrix v i q = (biasFiniteShift q *ᵥ v) i := by
  rw [biasCoframeMatrix_apply, Matrix.mulVec, dotProduct]
  by_cases h : (q : ℕ) ≤ (i : ℕ)
  · let j : Fin (w + 1) := ⟨(i : ℕ) - (q : ℕ), (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [ite_eq_left h, Finset.sum_eq_single j]
    · have hij : (i : ℕ) = (j : ℕ) + (q : ℕ) := by
        change (i : ℕ) = (i : ℕ) - (q : ℕ) + (q : ℕ)
        omega
      change v j = (if (i : ℕ) = (j : ℕ) + (q : ℕ) then 1 else 0) * v j
      rw [ite_eq_left hij, one_mul]
    · intro k _ hk
      have hik : (i : ℕ) ≠ (k : ℕ) + (q : ℕ) := by
        intro he
        apply hk
        apply Fin.ext
        change (k : ℕ) = (i : ℕ) - (q : ℕ)
        omega
      simp [biasFiniteShift, hik]
    · simp
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hik : (i : ℕ) ≠ (k : ℕ) + (q : ℕ) := by omega
    simp [biasFiniteShift, hik]

/-- The physical tied matrix on the closed marked band, with the fixed unit. -/
def biasIntegralRaw (w : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) ZRaw :=
  biasCoframeMatrix fun i => biasFixUnit w (X i)

/-- The cap or head submatrix on its two independently retained full flag lists. -/
def BiasBoard.integralMatrix {w n : ℕ} (B : BiasBoard w n) : Matrix (Fin n) (Fin n) ZRaw :=
  (biasIntegralRaw w).submatrix B.rows B.cols

/-- The actual retained determinant is the specialization of the homogeneous minor. -/
theorem BiasBoard.integralMatrix_det {w n : ℕ} (B : BiasBoard w n) :
    B.integralMatrix.det = biasFixUnit w B.coherentDet := by
  rw [BiasBoard.coherentDet, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change biasIntegralRaw w (B.rows i) (B.cols j) = _
  rw [biasIntegralRaw, biasCoframeMatrix_apply]
  by_cases h : B.cols j ≤ B.rows i
  · simp only [ite_eq_left h, ite_eq_left (Fin.le_def.mp h),
      Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  · have hn : ¬ (B.cols j : ℕ) ≤ (B.rows i : ℕ) := fun he => h (Fin.le_def.mpr he)
    simp only [ite_eq_right h, ite_eq_right hn,
      Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_zero]

/-- Every actual determinant denominator remains nonzero modulo two. -/
theorem BiasBoard.integralMatrix_det_mod_two {w n : ℕ} (B : BiasBoard w n) :
    MvPolynomial.map (Int.castRingHom (ZMod 2)) B.integralMatrix.det ≠ 0 := by
  rw [B.integralMatrix_det]
  exact B.map_fixUnit_ne_zero (ZMod 2)

private def biasRows {w n : ℕ} (B : BiasBoard w n) : Fin n ↪ Fin (w + 1) :=
  ⟨B.rows, B.rows_strict.injective⟩

private def biasCols {w n : ℕ} (B : BiasBoard w n) : Fin n ↪ Fin (w + 1) :=
  ⟨B.cols, B.cols_strict.injective⟩

/-- The actual field-valued embedded negative inverse on this weak board. -/
def BiasBoard.embeddedInverse {w n : ℕ} {K : Type*} [Field K]
    (B : BiasBoard w n) (f : ZRaw →+* K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  embeddedNegativeInverse (biasRows B) (biasCols B) (B.integralMatrix.map f)⁻¹

/-- The integral numerator of the embedded inverse, using the actual adjugate. -/
def BiasBoard.embeddedAdjugate {w n : ℕ} (B : BiasBoard w n) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) ZRaw :=
  embeddedNegativeInverse (biasRows B) (biasCols B) B.integralMatrix.adjugate

private theorem map_bias_selector {w n : ℕ} {K : Type*} [Field K] (f : ZRaw →+* K)
    (s : Fin n → Fin (w + 1)) :
    (((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) ZRaw).submatrix s id).map f) =
      (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix s id := by
  ext i j
  by_cases hij : s i = j <;> simp [Matrix.one_apply, hij]

private theorem map_bias_embed {w n : ℕ} {K : Type*} [Field K] (f : ZRaw →+* K)
    (r c : Fin n ↪ Fin (w + 1)) (A : Matrix (Fin n) (Fin n) ZRaw) :
    (embeddedNegativeInverse r c A).map f = embeddedNegativeInverse r c (A.map f) := by
  let U := (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) ZRaw).submatrix c id
  let V := (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) ZRaw).submatrix r id
  have hneg : (-((U.transpose * A) * V)).map f = -(((U.transpose * A) * V).map f) := by
    ext i j
    exact f.map_neg _
  change (-((U.transpose * A) * V)).map f = _
  rw [hneg, Matrix.map_mul, Matrix.map_mul]
  change -(((U.map f).transpose * A.map f) * V.map f) = _
  rw [show U.map f = _ from map_bias_selector f c,
    show V.map f = _ from map_bias_selector f r]
  rfl

private theorem bias_det_live {w n : ℕ} {K : Type*} [Field K] (f : ZRaw →+* K)
    (hf : Function.Injective f) (B : BiasBoard w n) : f B.integralMatrix.det ≠ 0 := by
  intro h
  have hz : B.integralMatrix.det = 0 := hf (h.trans f.map_zero.symm)
  exact B.integralMatrix_det_mod_two (by rw [hz, map_zero])

/-- Multiplication by the actual determinant clears the embedded inverse's denominator. -/
theorem BiasBoard.embeddedAdjugate_map {w n : ℕ} {K : Type*} [Field K] (B : BiasBoard w n)
    (f : ZRaw →+* K) (hf : Function.Injective f) :
    B.embeddedAdjugate.map f = f B.integralMatrix.det • B.embeddedInverse f := by
  rw [BiasBoard.embeddedAdjugate, map_bias_embed, BiasBoard.embeddedInverse,
    Matrix.inv_def, Ring.inverse_eq_inv']
  have hdMap : (B.integralMatrix.map f).det = f B.integralMatrix.det :=
    (f.map_det B.integralMatrix).symm
  have hAdjMap : (B.integralMatrix.map f).adjugate = B.integralMatrix.adjugate.map f :=
    (f.map_adjugate B.integralMatrix).symm
  rw [hdMap, hAdjMap]
  let U := ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (biasCols B) id).transpose
  let V := (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (biasRows B) id
  let A := B.integralMatrix.adjugate.map f
  let d := f B.integralMatrix.det
  change -(U * A * V) = d • -(U * (d⁻¹ • A) * V)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, smul_smul,
    mul_inv_cancel₀ (bias_det_live f hf B), one_smul]

private theorem bias_missing_output_zero {w n : ℕ} {K : Type*} [Field K]
    (B : BiasBoard w n) (f : ZRaw →+* K) (h : ∀ i, B.cols i ≠ 0)
    (j : Fin (w + 1)) : B.embeddedInverse f 0 j = 0 := by
  let U := ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (biasCols B) id).transpose
  let V := (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (biasRows B) id
  change (-(U * (B.integralMatrix.map f)⁻¹ * V)) 0 j = 0
  have hu (i : Fin n) : U 0 i = 0 := by
    change (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (B.cols i) 0 = 0
    simp [h i]
  simp [Matrix.mul_apply, hu]

/-- The actual own normalizer is obtained from the true cap's creation solve. -/
def BiasBoard.capCreation {w n : ℕ} {K : Type*} [Field K] (cap : BiasBoard w n)
    (f : ZRaw →+* K) : Fin (w + 1) → K :=
  creationColumn (cap.embeddedInverse f) ((biasIntegralRaw w).map f) (Pi.single 0 1)

private theorem bias_cap_creation_zero {w n : ℕ} {K : Type*} [Field K]
    (cap : BiasBoard w n) (f : ZRaw →+* K) (h : ∀ i, cap.cols i ≠ 0) :
    cap.capCreation f 0 = 1 := by
  simp [BiasBoard.capCreation, creationColumn, Matrix.mulVec, dotProduct,
    bias_missing_output_zero cap f h]

/-- Integral numerator of the true creation column. It includes the outside basis column
multiplied by the determinant; the cap inverse contribution uses the same tied raw column. -/
def BiasBoard.creationNumerator {w n : ℕ} (cap : BiasBoard w n) : Fin (w + 1) → ZRaw :=
  cap.integralMatrix.det • Pi.single 0 1 +
    cap.embeddedAdjugate *ᵥ ((biasIntegralRaw w) *ᵥ Pi.single 0 1)

private theorem bias_map_e0 {w : ℕ} {K : Type*} [Field K] (f : ZRaw →+* K) :
    f ∘ (Pi.single (0 : Fin (w + 1)) (1 : ZRaw)) = Pi.single 0 1 := by
  funext i
  by_cases h : i = 0 <;> simp [h]

private theorem bias_creation_numerator_map {w n : ℕ} {K : Type*} [Field K]
    (cap : BiasBoard w n) (f : ZRaw →+* K) (hf : Function.Injective f) :
    f ∘ cap.creationNumerator = f cap.integralMatrix.det • cap.capCreation f := by
  funext i
  change f (((cap.integralMatrix.det • Pi.single 0 1 +
    cap.embeddedAdjugate *ᵥ (biasIntegralRaw w *ᵥ Pi.single 0 1) : Fin (w + 1) → ZRaw)) i) = _
  have hb (j : Fin (w + 1)) : f ((biasIntegralRaw w *ᵥ Pi.single 0 1) j) =
      ((biasIntegralRaw w).map f *ᵥ Pi.single 0 1) j := by
    rw [RingHom.map_mulVec, bias_map_e0 f]
  have hv : f ∘ (biasIntegralRaw w *ᵥ Pi.single 0 1) =
      (biasIntegralRaw w).map f *ᵥ Pi.single 0 1 := funext hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, RingHom.map_mulVec,
    hv, cap.embeddedAdjugate_map f hf, Matrix.smul_mulVec, BiasBoard.capCreation, creationColumn,
    mul_add]
  have he : f ((Pi.single 0 1 : Fin (w + 1) → ZRaw) i) =
      (Pi.single 0 1 : Fin (w + 1) → K) i :=
    congrFun (bias_map_e0 (w := w) f) i
  rw [he]

/-- A physical marked band in one direction: the true cap generates the gauge and
need not have the head's rank. The true cap excludes the initial column. -/
structure BiasLocalRead (w capRank headRank : ℕ) where
  cap : BiasBoard w capRank
  head : BiasBoard w headRank
  cap_no_zero : ∀ i, cap.cols i ≠ 0

/-- The actual normalized finite head inverse in the true cap gauge. -/
def BiasLocalRead.normalizedHead {w m n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m n) (f : ZRaw →+* K) : Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
  normalizedInverse
    (toeplitzGaugeUnit (w + 1) (a := columnCoefficients (L.cap.capCreation f)) (by
      simpa [columnCoefficients] using bias_cap_creation_zero L.cap f L.cap_no_zero))
    (L.head.embeddedInverse f)

private theorem bias_toeplitz_inverse_first_row {w : ℕ} {K : Type*} [Field K] (a : ℕ → K)
    (ha : a 0 = 1) (j : Fin (w + 1)) :
    (↑(toeplitzGaugeUnit (w + 1) ha)⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) 0 j =
      if j = 0 then 1 else 0 := by
  change Shields.toeplitzLower (Shields.recipCoeff a) (w + 1) 0 j = _
  by_cases h : j = 0
  · subst j
    simp
  · simp [Shields.toeplitzLower_apply, h]

/-- On the true output row zero the inverse multiplier disappears. In particular it
contributes no hidden denominator from the coframe reciprocal. -/
theorem BiasLocalRead.normalizedHead_first_row {w m n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m n) (f : ZRaw →+* K) (q : Fin (w + 1)) :
    L.normalizedHead f 0 q =
      (L.head.embeddedInverse f * biasCoframeMatrix (L.cap.capCreation f)) 0 q := by
  let a := columnCoefficients (L.cap.capCreation f)
  have ha : a 0 = 1 := by
    simpa [a, columnCoefficients] using bias_cap_creation_zero L.cap f L.cap_no_zero
  let G := toeplitzGaugeUnit (w + 1) ha
  change ((↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) * L.head.embeddedInverse f *
    biasCoframeMatrix (L.cap.capCreation f)) 0 q = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [G, bias_toeplitz_inverse_first_row]

/-- The physical normalized coefficient is \((P_{\rm head}T_qg)_0\), with the
actual creation column \(g\) of its cap and the true truncated shift. -/
theorem BiasLocalRead.normalizedHead_first_row_shift {w m n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m n) (f : ZRaw →+* K) (q : Fin (w + 1)) :
    L.normalizedHead f 0 q =
      (L.head.embeddedInverse f *ᵥ (biasFiniteShift q *ᵥ L.cap.capCreation f)) 0 := by
  rw [L.normalizedHead_first_row, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [bias_coframe_column_eq_shift]

/-- When the head itself omits output zero, its normalized first row is zero. -/
theorem BiasLocalRead.normalizedHead_first_row_zero {w m n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m n) (f : ZRaw →+* K) (h : ∀ i, L.head.cols i ≠ 0)
    (q : Fin (w + 1)) : L.normalizedHead f 0 q = 0 := by
  rw [L.normalizedHead_first_row, Matrix.mul_apply]
  simp [bias_missing_output_zero L.head f h]

/-- The no-replacement native cap case of `rs:cap-log-gradients`: with identical
head and cap, both the actual first row and the quotient log-gradient vanish. -/
theorem BiasLocalRead.normalizedHead_logGradient_of_eq {w m : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m m) (f : ZRaw →+* K) (h : L.head = L.cap)
    (q : Fin (w + 1)) :
    L.normalizedHead f 0 q =
      biasLogGradient (f.comp (biasFixUnit w)) L.cap.coherentDet L.head.coherentDet q := by
  rw [L.normalizedHead_first_row_zero f (fun i => by rw [h]; exact L.cap_no_zero i)]
  simp [h, biasLogGradient]

/-- The only denominator factors in one normalized first row are the two actual
cap and head determinants. -/
def BiasLocalRead.rowDenominator {w m n : ℕ} (L : BiasLocalRead w m n) : ZRaw :=
  L.head.integralMatrix.det * L.cap.integralMatrix.det

/-- The actual first-row numerator after clearing those two determinants. -/
def BiasLocalRead.rowNumerator {w m n : ℕ} (L : BiasLocalRead w m n)
    (q : Fin (w + 1)) : ZRaw :=
  (L.head.embeddedAdjugate * biasCoframeMatrix L.cap.creationNumerator) 0 q

private theorem bias_coframe_numerator_map {w n : ℕ} {K : Type*} [Field K]
    (cap : BiasBoard w n) (f : ZRaw →+* K) (hf : Function.Injective f) :
    (biasCoframeMatrix cap.creationNumerator).map f =
      f cap.integralMatrix.det • biasCoframeMatrix (cap.capCreation f) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.smul_apply, biasCoframeMatrix_apply, biasCoframeMatrix_apply]
  by_cases h : (j : ℕ) ≤ (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left h]
    exact congrFun (bias_creation_numerator_map cap f hf) _
  · simp [h]

/-- The integral presentation of the actual normalized first row at every retained raw. -/
theorem BiasLocalRead.first_row_eq_fraction {w m n : ℕ} {K : Type*} [Field K]
    (L : BiasLocalRead w m n) (f : ZRaw →+* K) (hf : Function.Injective f) (q : Fin (w + 1)) :
    L.normalizedHead f 0 q = f (L.rowNumerator q) / f L.rowDenominator := by
  have hd : f L.rowDenominator ≠ 0 := by
    simp only [rowDenominator, map_mul]
    exact mul_ne_zero (bias_det_live f hf L.head) (bias_det_live f hf L.cap)
  apply (eq_div_iff hd).2
  rw [rowNumerator, RingHom.map_matrix_mul, L.normalizedHead_first_row,
    L.head.embeddedAdjugate_map f hf, bias_coframe_numerator_map L.cap f hf,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, rowDenominator, map_mul]
  simp only [smul_eq_mul, mul_comm]

/-- Both determinants in the actual first-row denominator survive reduction. -/
theorem BiasLocalRead.rowDenominator_mod_two {w m n : ℕ} (L : BiasLocalRead w m n) :
    MvPolynomial.map (Int.castRingHom (ZMod 2)) L.rowDenominator ≠ 0 := by
  rw [rowDenominator, map_mul]
  exact mul_ne_zero L.head.integralMatrix_det_mod_two L.cap.integralMatrix_det_mod_two

/-- The complete pair of actual readings has a common integral denominator, without any
matched cap or head rank on the mate. -/
theorem bias_pair_first_rows {w m n a b : ℕ} {K : Type*} [Field K]
    (Lm : BiasLocalRead w m n) (Lp : BiasLocalRead w a b) (f : ZRaw →+* K)
    (hf : Function.Injective f) :
    ∃ (A B : Fin (w + 1) → ZRaw) (D : ZRaw),
      MvPolynomial.map (Int.castRingHom (ZMod 2)) D ≠ 0 ∧
      (∀ i, Lm.normalizedHead f 0 i = f (A i) / f D) ∧
      (∀ i, Lp.normalizedHead f 0 i = f (B i) / f D) := by
  have hm : f Lm.rowDenominator ≠ 0 := by
    simp only [BiasLocalRead.rowDenominator, map_mul]
    exact mul_ne_zero (bias_det_live f hf Lm.head) (bias_det_live f hf Lm.cap)
  have hp : f Lp.rowDenominator ≠ 0 := by
    simp only [BiasLocalRead.rowDenominator, map_mul]
    exact mul_ne_zero (bias_det_live f hf Lp.head) (bias_det_live f hf Lp.cap)
  refine ⟨fun i => Lm.rowNumerator i * Lp.rowDenominator,
    fun i => Lp.rowNumerator i * Lm.rowDenominator, Lm.rowDenominator * Lp.rowDenominator,
    ?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero Lm.rowDenominator_mod_two Lp.rowDenominator_mod_two
  · intro i
    rw [Lm.first_row_eq_fraction f hf, map_mul, map_mul]
    field_simp [hm, hp]
  · intro i
    rw [Lp.first_row_eq_fraction f hf, map_mul, map_mul]
    field_simp [hm, hp]

/-- At a detached seat shared by the two readings, a projected positive raw fixes
the corresponding marked coefficient as soon as the genuine stride sees a change
in the monotone total private count. The scalar trace projection is an input. -/
theorem positive_bias_row_eq_of_count_projection {w M a b a' b' : ℕ} {K : Type*}
    [Field K] [LinearOrder K]
    (f : ZRaw →+* K) (Lm : BiasLocalRead w a b) (Lp : BiasLocalRead w a' b')
    (count : Fin M → K) (hdir : Monotone count ∨ Antitone count)
    (hvar : ∃ i j, count i ≠ count j) {t : ℕ} (ht : 0 < t) (htM : t < M)
    (hproject : ∀ (q : Fin (w + 1)), q ≠ 0 → ∀ i j : Fin M,
      (j : ℕ) - (i : ℕ) = t →
      (Lm.normalizedHead f 0 q - Lp.normalizedHead f 0 q) * (count j - count i) = 0) :
    ∀ q ≠ 0, Lm.normalizedHead f 0 q = Lp.normalizedHead f 0 q := by
  obtain ⟨i, j, hdist, hdiff⟩ := exists_fin_stride_ne count hdir hvar ht htM
  intro q hq
  refine sub_eq_zero.mp ((mul_eq_zero.mp (hproject q hq i j hdist)).resolve_right ?_)
  exact sub_ne_zero.mpr hdiff.symm

/-- The parity consumer with literal finite source and mate boards. The original paired
same-index row and the native source log-gradient are separate receipts. The positive
coordinates of the row difference and the isolated `h_{tp}` strain remain physical inputs. -/
theorem ordinary_hh_no_variation_of_actual_rows {w m n a b a' b' M : ℕ} {K F : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F] [CharP F 2]
    (f : ZRaw →+* K) (hf : Function.Injective f)
    (red : MvPolynomial ℕ+ (ZMod 2) →+* F) (hred : Function.Injective red)
    (Sm Sp : BiasLocalRead w m n) (Lm : BiasLocalRead w a b) (Lp : BiasLocalRead w a' b')
    (u : Fin M → K) (c : ℕ → K) (hbit : ∀ i, u i = 0 ∨ u i = 1)
    (hstrain : ∀ i j, i < j → (u j - u i) ^ 2 = -c ((j : ℕ) - (i : ℕ)) * (u j - u i))
    {t : ℕ} (ht : 0 < t) (htM : t < M)
    (hsame : ∀ i, Lm.normalizedHead f 0 i + Lp.normalizedHead f 0 i =
      Sm.normalizedHead f 0 i + Sp.normalizedHead f 0 i)
    (hnative : ∀ i, Sm.normalizedHead f 0 i + Sp.normalizedHead f 0 i =
      biasLogGradient (f.comp (biasFixUnit w))
        (Sm.cap.coherentDet * Sp.cap.coherentDet) (Sm.head.coherentDet * Sp.head.coherentDet) i)
    (hzero : ∀ i ≠ 0, Lm.normalizedHead f 0 i = Lp.normalizedHead f 0 i)
    (hunit : Lm.normalizedHead f 0 0 - Lp.normalizedHead f 0 0 = c t) :
    ∀ i j, u i = u j := by
  obtain ⟨A, B, D, hD, hA, hB⟩ := bias_pair_first_rows Lm Lp f hf
  apply ordinary_hh_no_binary_variation f hf red hred Sm.cap Sp.cap Sm.head Sp.head A B D hD
    u c hbit hstrain ht htM
  · intro i
    rw [← hA i, ← hB i, hsame i, hnative i]
  · intro i
    rw [← hA i, ← hB i]
    by_cases hi : i = 0
    · simpa only [hi, ite_true] using hunit
    · rw [hzero i hi, sub_self, ite_eq_right hi]

end

end SkewRestorationBash
