/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.FixedCap.Deriv
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Reciprocal
import SkewRestorationBash.InverseDerivative

/-!
# The derivative in a physical raw letter

The physical matrix uses one letter at every occurrence of a positive offset,
uses the fixed scalar `1` on the diagonal, and vanishes above the diagonal.
The existing raw-field derivation gives the actual finite lower shift, not an
independent derivative at an occurrence. The shared lower Toeplitz calculus
also identifies the connection in `a24cap:physical-Q` with the Toeplitz matrix
of the normalized creation derivative in `a24cap:log-gradient`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField cohLetters letterOf)
open SkewCoframeRigidity.FixedCap
  (letterDeriv letterDeriv_mul letterDeriv_one letterDeriv_apply_letter)

-- Match the algebra-module instance used by the generic matrix derivative.
noncomputable local instance (priority := 1100) rawLetterIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] :
    Module ℤ K := Algebra.toModule

private def integerDerivation {K : Type*} [CommRing K] [Algebra ℤ K] (d : K →+ K)
    (h₁ : d 1 = 0) (hmul : ∀ x y, d (x * y) = x * d y + y * d x) :
    Derivation ℤ K K where
  toFun := d
  map_add' := map_add d
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have hc : algebraMap ℤ K c = (c : K) := map_intCast (algebraMap ℤ K) c
    simp only [Algebra.smul_def, hc, ← zsmul_eq_mul]
    exact map_zsmul d c x
  map_one_eq_zero' := h₁
  leibniz' x y := by
    change d (x * y) = x • d y + y • d x
    simpa only [smul_eq_mul] using hmul x y

/-- The derivative in a raw letter, with its actual additive and Leibniz rules. -/
noncomputable def rawLetterDerivation (t : ℕ) :=
  integerDerivation (letterDeriv t) (letterDeriv_one t) (letterDeriv_mul t)

@[simp] theorem raw_letter_derivation_apply (t : ℕ) (x : CohField) :
    rawLetterDerivation t x = letterDeriv t x := rfl

/-- The physical raw sequence fixes the unit instead of using the coherent variable `h₀`. -/
noncomputable def physicalLetters (k : ℕ) : CohField := if k = 0 then 1 else cohLetters k

/-- The full physical Toeplitz matrix on the absolute coordinates `0, …, n-1`. -/
noncomputable def physicalRawMatrix (n : ℕ) : Matrix (Fin n) (Fin n) CohField :=
  Shields.toeplitzLower physicalLetters n

/-- In integer coordinates the matrix entry uses the actual difference of its flags. -/
theorem physical_raw_matrix_apply {n : ℕ} (i j : Fin n) :
    physicalRawMatrix n i j = letterOf physicalLetters ((i.val : ℤ) - (j.val : ℤ)) := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply, letterOf]
  by_cases hij : j.val ≤ i.val
  · have hnonneg : ¬ ((i.val : ℤ) - (j.val : ℤ) < 0) := by omega
    have hsub : ((i.val : ℤ) - (j.val : ℤ)).toNat = i.val - j.val := by omega
    rw [ite_eq_left hij, ite_eq_right hnonneg, hsub]
  · have hneg : (i.val : ℤ) - (j.val : ℤ) < 0 := by omega
    rw [ite_eq_right hij, ite_eq_left hneg]

/-- The physical shift by `t`, truncated to the same interval as the raw matrix. -/
noncomputable def physicalShift (n t : ℕ) : Matrix (Fin n) (Fin n) CohField :=
  Shields.toeplitzLower (fun k => if k = t then 1 else 0) n

/-- The shift sends input `j` to output `j+t` exactly when that output is in the interval. -/
theorem physical_shift_apply {n : ℕ} (t : ℕ) (i j : Fin n) :
    physicalShift n t i j = if i.val = j.val + t then 1 else 0 := by
  rw [physicalShift, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · have hsub : i.val - j.val = t ↔ i.val = j.val + t := by omega
    simp only [ite_eq_left hij, hsub]
  · have hne : i.val ≠ j.val + t := by omega
    rw [ite_eq_right hij, ite_eq_right hne]

/-- Entrywise differentiation commutes with finite lower Toeplitz evaluation. -/
theorem matrix_derivative_toeplitz_lower {R K : Type*} [CommSemiring R] [CommRing K]
    [Algebra R K] (d : Derivation R K K) (a : ℕ → K) (n : ℕ) :
    matrixDerivative d (Shields.toeplitzLower a n) =
      Shields.toeplitzLower (fun k => d (a k)) n := by
  ext i j
  by_cases hij : j.val ≤ i.val <;> simp [matrixDerivative, hij]

private theorem physical_letter_derivative (t k : ℕ) (ht : 0 < t) :
    rawLetterDerivation t (physicalLetters k) = if k = t then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [physicalLetters, ite_eq_left rfl, Derivation.map_one_eq_zero,
      ite_eq_right (Nat.ne_of_lt ht)]
  · rw [physicalLetters, ite_eq_right hk, raw_letter_derivation_apply,
      letterDeriv_apply_letter]

/-- The derivative at a genuine positive raw is the physical shift (`a24cap:physical-Q`). -/
theorem matrix_derivative_physical_raw (n t : ℕ) (ht : 0 < t) :
    matrixDerivative (rawLetterDerivation t) (physicalRawMatrix n) = physicalShift n t := by
  rw [physicalRawMatrix, matrix_derivative_toeplitz_lower, physicalShift]
  exact congrArg (fun a : ℕ → CohField => Shields.toeplitzLower a n)
    (funext fun k => physical_letter_derivative t k ht)

/-- The derivative of the actual embedded negative inverse inserts the physical shift;
the supplied two-sided inverse concerns exactly the retained physical submatrix. -/
theorem physical_embedded_inverse_derivative {n t : ℕ} (ht : 0 < t) {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin n) (cols : C ↪ Fin n) (B : Matrix C I CohField)
    (hAB : (physicalRawMatrix n).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix n).submatrix rows cols = 1) :
    matrixDerivative (rawLetterDerivation t) (embeddedNegativeInverse rows cols B) =
      embeddedNegativeInverse rows cols B * physicalShift n t *
        embeddedNegativeInverse rows cols B := by
  rw [← matrix_derivative_physical_raw n t ht]
  exact embedded_negative_inverse_derivative (rawLetterDerivation t) rows cols
    (physicalRawMatrix n) B hAB hBA

/-- A finite lower Toeplitz multiplier applied to the first basis vector reads its own
coefficients, without access to any coefficient outside the interval. -/
theorem toeplitz_lower_mulVec_first {K : Type*} [CommRing K] (a : ℕ → K) (n : ℕ) :
    Shields.toeplitzLower a (n + 1) *ᵥ Pi.single 0 1 = fun i : Fin (n + 1) => a i.val := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [Matrix.col]

/-- The shift at a retained offset sends `e₀` to the actual basis column `eₜ`. -/
theorem physical_shift_mulVec_first {n : ℕ} (t : Fin (n + 1)) :
    physicalShift (n + 1) t.val *ᵥ Pi.single 0 1 = Pi.single t 1 := by
  rw [physicalShift, toeplitz_lower_mulVec_first]
  funext i
  by_cases hi : i = t
  · subst i
    rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne hi, ite_eq_right (fun h => hi (Fin.ext h))]

/-- The first column of the differentiated multiplier is the entrywise derivative of the
first column, with the same derivation at every coordinate. -/
theorem matrix_derivative_toeplitz_mulVec_first {R K : Type*} [CommSemiring R] [CommRing K]
    [Algebra R K] (d : Derivation R K K) (a : ℕ → K) (n : ℕ) :
    matrixDerivative d (Shields.toeplitzLower a (n + 1)) *ᵥ Pi.single 0 1 =
      columnDerivative d (fun i : Fin (n + 1) => a i.val) := by
  rw [matrix_derivative_toeplitz_lower]
  exact toeplitz_lower_mulVec_first (fun k => d (a k)) n

private theorem finite_convolution_comm {K : Type*} [CommRing K] (a b : ℕ → K) :
    Shields.convCoeff a b = Shields.convCoeff b a := by
  funext n
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun k => b (n - k) * a k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range_succ_iff.1 hk
  rw [show n + 1 - 1 - k = n - k from by omega, show n - (n - k) = k from by omega, mul_comm]

private theorem finite_toeplitz_commute {K : Type*} [CommRing K] (a b : ℕ → K) (n : ℕ) :
    Commute (Shields.toeplitzLower a n) (Shields.toeplitzLower b n) := by
  change Shields.toeplitzLower a n * Shields.toeplitzLower b n = _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul, finite_convolution_comm]

/-- The Toeplitz multiplier by a normalized series is a matrix unit, using the actual
truncated reciprocal sequence. -/
noncomputable def toeplitzGaugeUnit {K : Type*} [CommRing K] {a : ℕ → K}
    (n : ℕ) (ha : a 0 = 1) : (Matrix (Fin n) (Fin n) K)ˣ where
  val := Shields.toeplitzLower a n
  inv := Shields.toeplitzLower (Shields.recipCoeff a) n
  val_inv := by
    rw [Shields.toeplitzLower_mul, Shields.convCoeff_recipCoeff ha, Shields.toeplitzLower_one]
  inv_val := by
    rw [(finite_toeplitz_commute (Shields.recipCoeff a) a n).eq,
      Shields.toeplitzLower_mul, Shields.convCoeff_recipCoeff ha, Shields.toeplitzLower_one]

/-- Extend a finite column by zero for use as a Toeplitz coefficient sequence. -/
def columnCoefficients {K : Type*} [Zero K] {n : ℕ} (v : Fin n → K) (k : ℕ) : K :=
  if hk : k < n then v ⟨k, hk⟩ else 0

private theorem column_coefficients_at_fin {K : Type*} [Zero K] {n : ℕ}
    (v : Fin n → K) (i : Fin n) : columnCoefficients v i.val = v i := by
  simp [columnCoefficients, i.isLt]

private theorem toeplitz_eq_of_coeffs {K : Type*} [CommRing K] {n : ℕ}
    (a b : ℕ → K) (h : ∀ k : Fin n, a k.val = b k.val) :
    Shields.toeplitzLower a n = Shields.toeplitzLower b n := by
  ext i j
  by_cases hij : j.val ≤ i.val
  · have hik : i.val - j.val < n := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_left hij,
      ite_eq_left hij, h ⟨i.val - j.val, hik⟩]
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_right hij,
      ite_eq_right hij]

section PhysicalGauge

variable {n : ℕ}
local notation "RawMat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

/-- The moving connection is the actual lower Toeplitz multiplier by `Q eₜ`.
The coefficients `a` are those of the actual creation column, not a second gauge. -/
theorem physical_toeplitz_connection (t : Fin (n + 1)) (ht : 0 < t.val) (P : RawMat)
    (a : ℕ → CohField) (ha : a 0 = 1)
    (hg : (fun i : Fin (n + 1) => a i.val) =
      creationColumn P (physicalRawMatrix (n + 1)) (Pi.single 0 1))
    (hP : matrixDerivative (rawLetterDerivation t.val) P =
      P * physicalShift (n + 1) t.val * P) :
    let G := toeplitzGaugeUnit (n + 1) ha
    (↑G⁻¹ : RawMat) * matrixDerivative (rawLetterDerivation t.val) (↑G : RawMat) =
      Shields.toeplitzLower
        (columnCoefficients (normalizedInverse G P *ᵥ Pi.single t 1)) (n + 1) := by
  let G := toeplitzGaugeUnit (n + 1) ha
  let d := rawLetterDerivation t.val
  let H := physicalRawMatrix (n + 1)
  let e : Fin (n + 1) → CohField := Pi.single 0 1
  let b := Shields.convCoeff (Shields.recipCoeff a) (fun k => d (a k))
  change (↑G⁻¹ : RawMat) * matrixDerivative d (↑G : RawMat) =
    Shields.toeplitzLower (columnCoefficients (normalizedInverse G P *ᵥ Pi.single t 1)) (n + 1)
  have hH : matrixDerivative d H = physicalShift (n + 1) t.val :=
    matrix_derivative_physical_raw (n + 1) t.val ht
  have hp : matrixDerivative d P = P * matrixDerivative d H * P := by rw [hH]; exact hP
  have hG : (↑G : RawMat) *ᵥ e = creationColumn P H e :=
    (toeplitz_lower_mulVec_first a n).trans hg
  have hcomm : Commute (G : RawMat) (matrixDerivative d H) := by
    rw [hH]
    exact finite_toeplitz_commute a _ (n + 1)
  have hM : (↑G⁻¹ : RawMat) * matrixDerivative d (↑G : RawMat) =
      Shields.toeplitzLower b (n + 1) := by
    change Shields.toeplitzLower (Shields.recipCoeff a) (n + 1) *
      matrixDerivative d (Shields.toeplitzLower a (n + 1)) = _
    rw [matrix_derivative_toeplitz_lower, Shields.toeplitzLower_mul]
  have hcol : (fun i : Fin (n + 1) => b i.val) = normalizedInverse G P *ᵥ Pi.single t 1 := by
    calc
      _ = Shields.toeplitzLower b (n + 1) *ᵥ e := (toeplitz_lower_mulVec_first b n).symm
      _ = (↑G⁻¹ : RawMat) *ᵥ (matrixDerivative d (↑G : RawMat) *ᵥ e) := by
        rw [Matrix.mulVec_mulVec, hM]
      _ = (↑G⁻¹ : RawMat) *ᵥ columnDerivative d (creationColumn P H e) := by
        change (↑G⁻¹ : RawMat) *ᵥ
          (matrixDerivative d (Shields.toeplitzLower a (n + 1)) *ᵥ Pi.single 0 1) = _
        rw [matrix_derivative_toeplitz_mulVec_first, hg]
      _ = normalizedInverse G P *ᵥ (matrixDerivative d H *ᵥ e) :=
        normalized_creation_column_derivative d G P H e (column_derivative_basis d 0)
          hp hG hcomm
      _ = _ := by rw [hH]; exact congrArg _ (physical_shift_mulVec_first t)
  rw [hM]
  apply toeplitz_eq_of_coeffs
  intro k
  exact (congrFun hcol k).trans (by simp [columnCoefficients, k.isLt])

/-- Deleting the actual column at zero makes the constant creation coefficient one. -/
theorem embedded_creation_coefficient_zero {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I CohField)
    (hcols : ∀ c, cols c ≠ 0) :
    columnCoefficients
        (creationColumn (embeddedNegativeInverse rows cols B) (physicalRawMatrix (n + 1))
          (Pi.single 0 1)) 0 = 1 := by
  let P := embeddedNegativeInverse rows cols B
  have hE (c : C) : ((1 : RawMat).submatrix cols id).transpose 0 c = 0 :=
    Matrix.one_apply_ne (hcols c)
  have hP (j : Fin (n + 1)) : P 0 j = 0 := by
    change (-(((1 : RawMat).submatrix cols id).transpose * B *
      (1 : RawMat).submatrix rows id)) 0 j = 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, hE, zero_mul, Finset.sum_const_zero, neg_zero]
  let g := creationColumn P (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  change columnCoefficients g 0 = 1
  calc
    _ = g 0 := column_coefficients_at_fin g 0
    _ = 1 := by
      change creationColumn P (physicalRawMatrix (n + 1)) (Pi.single 0 1) 0 = 1
      simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct, hP,
        zero_mul, Finset.sum_const_zero, add_zero]

/-- The physical differential and static identities in the actual creation gauge
(`a24cap:physical-Q`, `a24cap:log-gradient`, `a24cap:Q-identities`).
Here `B` inverts the restricted raw matrix on its two retained flag lists; the
absence of the exterior column at zero normalizes the gauge. -/
theorem physical_embedded_inverse_identities {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin (n + 1)) (cols : C ↪ Fin (n + 1)) (B : Matrix C I CohField)
    (hcols : ∀ c, cols c ≠ 0) (t : Fin (n + 1)) (ht : 0 < t.val)
    (hAB : (physicalRawMatrix (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (n + 1)).submatrix rows cols = 1) :
    let H := physicalRawMatrix (n + 1)
    let P := embeddedNegativeInverse rows cols B
    let e₀ : Fin (n + 1) → CohField := Pi.single 0 1
    let g := creationColumn P H e₀
    let G := toeplitzGaugeUnit (a := columnCoefficients g) (n + 1)
      (embedded_creation_coefficient_zero rows cols B hcols)
    let Q := normalizedInverse G P
    let T := physicalShift (n + 1) t.val
    let L := Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single t 1)) (n + 1)
    let d := rawLetterDerivation t.val
    columnDerivative d g = P *ᵥ (T *ᵥ g) ∧
      (↑G⁻¹ : RawMat) *ᵥ columnDerivative d g = Q *ᵥ Pi.single t 1 ∧
      matrixDerivative d Q = Q * T * Q + (Q * L - L * Q) ∧
      Q * H * Q = -Q ∧ Q *ᵥ (H *ᵥ e₀) = 0 := by
  let H := physicalRawMatrix (n + 1)
  let P := embeddedNegativeInverse rows cols B
  let e₀ : Fin (n + 1) → CohField := Pi.single 0 1
  let g := creationColumn P H e₀
  let a := columnCoefficients g
  have ha₀ : a 0 = 1 := embedded_creation_coefficient_zero rows cols B hcols
  let G := toeplitzGaugeUnit (a := a) (n + 1) ha₀
  let Q := normalizedInverse G P
  let T := physicalShift (n + 1) t.val
  let L := Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single t 1)) (n + 1)
  let d := rawLetterDerivation t.val
  change columnDerivative d g = P *ᵥ (T *ᵥ g) ∧
    (↑G⁻¹ : RawMat) *ᵥ columnDerivative d g = Q *ᵥ Pi.single t 1 ∧
    matrixDerivative d Q = Q * T * Q + (Q * L - L * Q) ∧
    Q * H * Q = -Q ∧ Q *ᵥ (H *ᵥ e₀) = 0
  have ha : (fun i : Fin (n + 1) => a i.val) = g := by
    funext i
    exact column_coefficients_at_fin g i
  have hG : (↑G : RawMat) *ᵥ e₀ = g :=
    (toeplitz_lower_mulVec_first a n).trans ha
  have hH : matrixDerivative d H = T := matrix_derivative_physical_raw (n + 1) t.val ht
  have hP : matrixDerivative d P = P * T * P :=
    physical_embedded_inverse_derivative ht rows cols B hAB hBA
  have hPd : matrixDerivative d P = P * matrixDerivative d H * P := by
    rw [hH]
    exact hP
  have htG : Commute (G : RawMat) (matrixDerivative d H) := by
    rw [hH]
    exact finite_toeplitz_commute a _ (n + 1)
  have hHG : Commute (G : RawMat) H :=
    finite_toeplitz_commute a physicalLetters (n + 1)
  have hstatic : P * H * P = -P :=
    embedded_negative_inverse_contract rows cols H B hAB
  have he₀ : columnDerivative d e₀ = 0 := column_derivative_basis d 0
  have hL : (↑G⁻¹ : RawMat) * matrixDerivative d (↑G : RawMat) = L :=
    physical_toeplitz_connection t ht P a ha₀ ha hP
  refine ⟨?_, ?_, ?_, normalized_inverse_contract G P H hHG hstatic,
    normalized_inverse_annihilates_raw G P H e₀ hHG hstatic hG⟩
  · rw [← hH]
    exact creation_column_derivative d P H e₀ he₀ hPd
  · calc
      _ = Q *ᵥ (matrixDerivative d H *ᵥ e₀) :=
        normalized_creation_column_derivative d G P H e₀ he₀ hPd hG htG
      _ = _ := by
        rw [hH]
        exact congrArg (fun v => Q *ᵥ v) (physical_shift_mulVec_first t)
  · simpa only [hH, hL] using normalized_inverse_derivative_from_raw d G P H hPd htG

end PhysicalGauge

end SkewRestorationBash
