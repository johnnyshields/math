/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CoframeProductGradient

/-!
# The converse from the weighted physical inverse sum

In `a25mixed:Q-equivalence` it suffices to take the weighted Euler combination
of the positive physical derivatives. This uses the row-minus-column weight
of each actual raw entry and avoids a separate constant-field theorem.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)
open SkewCoframeRigidity.FixedCap (letterDeriv_apply_letter)

noncomputable local instance (priority := 1100) coframeEulerIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] :
    Module ℤ K := Algebra.toModule

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

private noncomputable def eulerWeight (t : Fin (n + 1)) : CohField :=
  (t.val : CohField) * physicalLetters t.val

private def positiveCoordinates (n : ℕ) : Finset (Fin (n + 1)) := Finset.univ.erase 0

/-- The finite physical Euler derivation, with no contribution from the fixed unit. -/
noncomputable def physicalEuler (n : ℕ) : Derivation ℤ CohField CohField :=
  ∑ t ∈ positiveCoordinates n, eulerWeight t • rawLetterDerivation t.val

private theorem physical_euler_apply (x : CohField) :
    physicalEuler n x =
      ∑ t ∈ positiveCoordinates n, eulerWeight t * rawLetterDerivation t.val x := by
  change (Derivation.coeFnAddMonoidHom
    (∑ t ∈ positiveCoordinates n, eulerWeight t • rawLetterDerivation t.val)) x = _
  rw [map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem physical_euler_letter (k : ℕ) (hk : k < n + 1) :
    physicalEuler n (physicalLetters k) = (k : CohField) * physicalLetters k := by
  by_cases h0 : k = 0
  · subst k
    simp [physicalLetters]
  · let j : Fin (n + 1) := ⟨k, hk⟩
    have hj : j ∈ positiveCoordinates n := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
      intro hz
      exact h0 (congrArg Fin.val hz)
    rw [physical_euler_apply, physicalLetters, ite_eq_right h0]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [j, eulerWeight, letterDeriv_apply_letter, physicalLetters, h0]
    · intro i _ hij
      have hi : k ≠ i.val := fun he => hij (Fin.ext he.symm)
      rw [raw_letter_derivation_apply, letterDeriv_apply_letter, ite_eq_right hi, mul_zero]

private noncomputable def degreeDiagonal (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField :=
  Matrix.diagonal (fun i => (i.val : CohField))

private noncomputable def flagDegrees {I : Type*} [DecidableEq I] (e : I ↪ Fin (n + 1)) :
    Matrix I I CohField := Matrix.diagonal (fun i => ((e i).val : CohField))

private theorem euler_raw_matrix :
    matrixDerivative (physicalEuler n) (physicalRawMatrix (n + 1)) =
      degreeDiagonal n * physicalRawMatrix (n + 1) -
        physicalRawMatrix (n + 1) * degreeDiagonal n := by
  ext i j
  rw [Matrix.sub_apply, degreeDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change physicalEuler n (physicalRawMatrix (n + 1) i j) =
    (i.val : CohField) * physicalRawMatrix (n + 1) i j -
      physicalRawMatrix (n + 1) i j * (j.val : CohField)
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left hji, physical_euler_letter _ ((Nat.sub_le _ _).trans_lt i.isLt),
      Nat.cast_sub hji, sub_mul, mul_comm (j.val : CohField)]
  · simp [hji]

private theorem euler_raw_submatrix {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] (e : I ↪ Fin (n + 1)) (f : C ↪ Fin (n + 1)) :
    let A := (physicalRawMatrix (n + 1)).submatrix e f
    matrixDerivative (physicalEuler n) A = flagDegrees e * A - A * flagDegrees f := by
  dsimp only
  rw [matrix_derivative_submatrix, euler_raw_matrix]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, degreeDiagonal, flagDegrees,
    Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem degree_row_selector {I : Type*} [Fintype I] [DecidableEq I]
    (e : I ↪ Fin (n + 1)) :
    flagDegrees e * (1 : Mat).submatrix e id = (1 : Mat).submatrix e id * degreeDiagonal n := by
  ext i j
  rw [flagDegrees, degreeDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : e i = j
  · subst j
    exact mul_comm _ _
  · have h : (1 : Mat).submatrix e id i j = 0 := Matrix.one_apply_ne hij
    rw [h, mul_zero, zero_mul]

private theorem degree_col_inclusion {I : Type*} [Fintype I] [DecidableEq I]
    (e : I ↪ Fin (n + 1)) :
    ((1 : Mat).submatrix e id).transpose * flagDegrees e =
      degreeDiagonal n * ((1 : Mat).submatrix e id).transpose := by
  have h := congrArg Matrix.transpose (degree_row_selector e)
  simpa only [Matrix.transpose_mul, flagDegrees, degreeDiagonal, Matrix.diagonal_transpose] using h

private theorem euler_inverse_submatrix {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] (e : I ↪ Fin (n + 1)) (f : C ↪ Fin (n + 1))
    (B : Matrix C I CohField) (hAB : (physicalRawMatrix (n + 1)).submatrix e f * B = 1)
    (hBA : B * (physicalRawMatrix (n + 1)).submatrix e f = 1) :
    matrixDerivative (physicalEuler n) B = flagDegrees f * B - B * flagDegrees e := by
  let A := (physicalRawMatrix (n + 1)).submatrix e f
  have hAB' : A * B = 1 := hAB
  have hBA' : B * A = 1 := hBA
  have hdA : matrixDerivative (physicalEuler n) A = flagDegrees e * A - A * flagDegrees f :=
    euler_raw_submatrix e f
  have hp : B * (A * flagDegrees f) * B = flagDegrees f * B := by
    rw [← Matrix.mul_assoc B A, hBA', Matrix.one_mul]
  have hm : B * (flagDegrees e * A) * B = B * flagDegrees e := by
    calc
      _ = (B * flagDegrees e) * (A * B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAB', Matrix.mul_one]
  rw [matrix_inverse_derivative (physicalEuler n) A B hAB' hBA', hdA,
    Matrix.mul_sub, Matrix.sub_mul, neg_sub, hp, hm]

private theorem euler_embedded (C : PhysicalCoframeCap n) :
    matrixDerivative (physicalEuler n) C.negativeInverse =
      degreeDiagonal n * C.negativeInverse - C.negativeInverse * degreeDiagonal n := by
  let e := C.rowEmbedding
  let f := C.colEmbedding
  let B := C.inverse
  let U := ((1 : Mat).submatrix f id).transpose
  let V := (1 : Mat).submatrix e id
  let N := degreeDiagonal n
  let d := physicalEuler n
  have hU : matrixDerivative d U = 0 := by simp [U]
  have hV : matrixDerivative d V = 0 := by simp [V]
  have hB : matrixDerivative d B = flagDegrees f * B - B * flagDegrees e :=
    euler_inverse_submatrix e f B C.raw_mul_inverse C.inverse_mul_raw
  have hfirst : U * (flagDegrees f * B) * V = N * (U * B * V) := by
    calc
      _ = (U * flagDegrees f) * B * V := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [degree_col_inclusion f]
        simp only [Matrix.mul_assoc, N, U]
  have hlast : U * (B * flagDegrees e) * V = (U * B * V) * N := by
    calc
      _ = U * (B * (flagDegrees e * V)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [degree_row_selector e]
        simp only [Matrix.mul_assoc, V, N]
  change matrixDerivative d (-(U * B * V)) = N * (-(U * B * V)) - (-(U * B * V)) * N
  rw [matrix_derivative_neg, matrix_derivative_mul, matrix_derivative_mul, hU, hV,
    Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, hB,
    Matrix.mul_sub, Matrix.sub_mul, hfirst, hlast, Matrix.mul_neg, Matrix.neg_mul, neg_sub]
  abel

private theorem degree_derivative_mul (d : Derivation ℤ CohField CohField) (N A B : Mat)
    (ha : matrixDerivative d A = N * A - A * N)
    (hb : matrixDerivative d B = N * B - B * N) :
    matrixDerivative d (A * B) = N * (A * B) - (A * B) * N := by
  rw [matrix_derivative_mul, ha, hb, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

private theorem euler_creation (C : PhysicalCoframeCap n) :
    let g := creationColumn C.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1)
    columnDerivative (physicalEuler n) g = degreeDiagonal n *ᵥ g := by
  let P := C.negativeInverse
  let H := physicalRawMatrix (n + 1)
  let d := physicalEuler n
  let N := degreeDiagonal n
  let e : Fin (n + 1) → CohField := Pi.single 0 1
  have hPH : matrixDerivative d (P * H) = N * (P * H) - (P * H) * N :=
    degree_derivative_mul d N P H (euler_embedded C) euler_raw_matrix
  have he : columnDerivative d e = 0 := column_derivative_basis d 0
  have hNe : N *ᵥ e = 0 := by
    change Matrix.diagonal (fun i : Fin (n + 1) => (i.val : CohField)) *ᵥ Pi.single 0 1 = 0
    simp
  change columnDerivative d (creationColumn P H e) = N *ᵥ creationColumn P H e
  calc
    _ = (N * (P * H) - (P * H) * N) *ᵥ e := by
      rw [creationColumn, Matrix.mulVec_mulVec, column_derivative_add, he, zero_add,
        column_derivative_mulVec, he, Matrix.mulVec_zero, add_zero, hPH]
    _ = _ := by
      rw [Matrix.sub_mulVec, creationColumn, Matrix.mulVec_add, hNe, zero_add,
        ← Matrix.mulVec_mulVec ((e : Fin (n + 1) → CohField)) (P * H) N, hNe,
        Matrix.mulVec_zero, sub_zero]
      simp only [Matrix.mulVec_mulVec]

private theorem euler_gauge (C : PhysicalCoframeCap n) :
    matrixDerivative (physicalEuler n) (C.gauge : Mat) =
      degreeDiagonal n * (C.gauge : Mat) - (C.gauge : Mat) * degreeDiagonal n := by
  change matrixDerivative (physicalEuler n) (Shields.toeplitzLower C.coefficients (n + 1)) = _
  rw [matrix_derivative_toeplitz_lower]
  change Shields.toeplitzLower (fun k => physicalEuler n (C.coefficients k)) (n + 1) =
    degreeDiagonal n * Shields.toeplitzLower C.coefficients (n + 1) -
      Shields.toeplitzLower C.coefficients (n + 1) * degreeDiagonal n
  ext i j
  rw [Matrix.sub_apply, degreeDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hji : j.val ≤ i.val
  · let k : Fin (n + 1) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hg := congrFun (euler_creation C) k
    change physicalEuler n ((creationColumn C.negativeInverse
      (physicalRawMatrix (n + 1)) (Pi.single 0 1)) k) =
        (degreeDiagonal n *ᵥ creationColumn C.negativeInverse
          (physicalRawMatrix (n + 1)) (Pi.single 0 1)) k at hg
    rw [degreeDiagonal, Matrix.mulVec_diagonal] at hg
    have hc : C.coefficients (i.val - j.val) =
        creationColumn C.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1) k := by
      exact dite_eq_left k.isLt
    simp only [Shields.toeplitzLower_apply, ite_eq_left hji, hc]
    rw [hg]
    change (((i.val - j.val : ℕ) : CohField) * _) = _
    rw [Nat.cast_sub hji, sub_mul, mul_comm (j.val : CohField)]
  · simp [hji]

private def unitFirstRow (A : Mat) : Prop := ∀ j, A 0 j = (1 : Mat) 0 j

private theorem unit_first_row_mul {A B : Mat} (ha : unitFirstRow A) (hb : unitFirstRow B) :
    unitFirstRow (A * B) := by
  intro j
  calc
    _ = ((1 : Mat) * B) 0 j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [ha k]
    _ = _ := by rw [Matrix.one_mul]; exact hb j

private theorem unit_first_row_gauge (C : PhysicalCoframeCap n) : unitFirstRow (C.gauge : Mat) := by
  intro j
  change Shields.toeplitzLower C.coefficients (n + 1) 0 j = (1 : Mat) 0 j
  by_cases hj : j = 0
  · subst j
    rw [Shields.toeplitzLower_apply, ite_eq_left (le_refl _), Nat.sub_self, Matrix.one_apply_eq]
    exact embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero
  · have hle : ¬ j.val ≤ (0 : Fin (n + 1)).val :=
      fun h => hj (Fin.ext (Nat.le_zero.mp h))
    rw [Shields.toeplitzLower_apply, ite_eq_right hle, Matrix.one_apply_ne (Ne.symm hj)]

private def weightedGaugeShape (A : Mat) : Prop :=
  matrixDerivative (physicalEuler n) A = degreeDiagonal n * A - A * degreeDiagonal n ∧
    unitFirstRow A

private theorem weighted_gauge_shape_one : weightedGaugeShape (1 : Mat) :=
  ⟨by simp, fun _ => rfl⟩

private theorem weighted_gauge_shape_mul {A B : Mat}
    (ha : weightedGaugeShape A) (hb : weightedGaugeShape B) : weightedGaugeShape (A * B) :=
  ⟨degree_derivative_mul _ _ A B ha.1 hb.1, unit_first_row_mul ha.2 hb.2⟩

private theorem weighted_gauge_shape_pow (C : PhysicalCoframeCap n) (k : ℕ) :
    weightedGaugeShape (↑(C.gauge ^ k) : Mat) := by
  simp only [Units.val_pow_eq_pow_val]
  induction k with
  | zero => rw [pow_zero]; exact weighted_gauge_shape_one
  | succ k ih =>
    rw [pow_succ]
    exact weighted_gauge_shape_mul ih ⟨euler_gauge C, unit_first_row_gauge C⟩

private theorem weighted_product_shape {ι : Type*} (s : Finset ι) (weight : ι → ℕ)
    (caps : ι → PhysicalCoframeCap n) :
    weightedGaugeShape (weightedCoframeProduct s weight caps : Mat) := by
  unfold weightedCoframeProduct
  apply Finset.noncommProd_induction (p := fun W : Matˣ => weightedGaugeShape (W : Mat))
  · intro A B ha hb
    exact weighted_gauge_shape_mul ha hb
  · exact weighted_gauge_shape_one
  · intro i _
    exact weighted_gauge_shape_pow (caps i) (weight i)

private theorem connections_eq_of_normalized_eq {ι ι' : Type*} (s : Finset ι) (s' : Finset ι')
    (a : ι → ℕ) (b : ι' → ℕ) (C : ι → PhysicalCoframeCap n) (D : ι' → PhysicalCoframeCap n)
    (hq : (∑ i ∈ s, a i • (C i).normalized) = ∑ j ∈ s', b j • (D j).normalized)
    (t : Fin (n + 1)) :
    (∑ i ∈ s, a i • (C i).connection t) = ∑ j ∈ s', b j • (D j).connection t := by
  ext i j
  by_cases hji : j.val ≤ i.val
  · have hdiff : i.val - j.val < n + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    let k : Fin (n + 1) := ⟨i.val - j.val, hdiff⟩
    have hv := congrArg (fun A : Mat => (A *ᵥ Pi.single t 1) k) hq
    simp only [Matrix.sum_apply, Matrix.smul_apply, PhysicalCoframeCap.connection,
      Shields.toeplitzLower_apply, ite_eq_left hji, columnCoefficients, dite_eq_left hdiff]
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply] using hv
  · simp only [Matrix.sum_apply, Matrix.smul_apply, PhysicalCoframeCap.connection,
      Shields.toeplitzLower_apply, ite_eq_right hji, smul_zero, Finset.sum_const_zero]

private theorem euler_factor_of_positive_derivatives (A : Mat) (L : Fin (n + 1) → Mat)
    (h : ∀ t : Fin (n + 1), 0 < t.val →
      matrixDerivative (rawLetterDerivation t.val) A = A * L t) :
    matrixDerivative (physicalEuler n) A =
      A * ∑ t ∈ positiveCoordinates n, eulerWeight t • L t := by
  calc
    _ = ∑ t ∈ positiveCoordinates n,
        eulerWeight t • matrixDerivative (rawLetterDerivation t.val) A := by
      ext i j
      simp only [matrixDerivative, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        physical_euler_apply, smul_eq_mul]
    _ = ∑ t ∈ positiveCoordinates n, A * (eulerWeight t • L t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht0 := (Finset.mem_erase.mp ht).1
      have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun he => ht0 (Fin.ext he))
      rw [h t hpos, mul_smul_comm]
    _ = _ := (Matrix.mul_sum _ _ _).symm

private theorem commutator_eq_factor {A M : Mat} (ha : weightedGaugeShape A)
    (he : matrixDerivative (physicalEuler n) A = A * M) :
    degreeDiagonal n * A = A * (M + degreeDiagonal n) := by
  have h := ha.1.symm.trans he
  calc
    _ = (degreeDiagonal n * A - A * degreeDiagonal n) + A * degreeDiagonal n :=
      (sub_add_cancel _ _).symm
    _ = _ := by rw [h, Matrix.mul_add]

private theorem toeplitz_zero_coeff_of_unit_first_row (A : Mat) (a : ℕ → CohField)
    (hA : A = Shields.toeplitzLower a (n + 1)) (h : unitFirstRow A) : a 0 = 1 := by
  have hd := h (0 : Fin (n + 1))
  rw [hA, Shields.toeplitzLower_apply] at hd
  simpa using hd

private theorem degree_commute_toeplitz_one (A : Mat) (a : ℕ → CohField)
    (hA : A = Shields.toeplitzLower a (n + 1)) (ha : a 0 = 1)
    (h : degreeDiagonal n * A = A * degreeDiagonal n) : A = 1 := by
  have hcoeff (k : Fin (n + 1)) : a k.val = if k.val = 0 then 1 else 0 := by
    by_cases hz : k.val = 0
    · rw [hz, ite_eq_left rfl]
      exact ha
    · rw [ite_eq_right hz]
      have hk := congrArg (fun M : Mat => M k 0) h
      have hk' : (k.val : CohField) * a k.val = 0 := by
        simpa [degreeDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, hA] using hk
      exact (mul_eq_zero.mp hk').resolve_left (Nat.cast_ne_zero.mpr hz)
  rw [hA, ← Shields.toeplitzLower_one]
  ext i j
  by_cases hji : j.val ≤ i.val
  · let k : Fin (n + 1) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    simp only [Shields.toeplitzLower_apply, ite_eq_left hji]
    exact hcoeff k
  · simp only [Shields.toeplitzLower_apply, ite_eq_right hji]

/-- The converse of `a25mixed:Q-equivalence` for two finite weighted cap families.
Equality of the complete weighted physical operators forces equality of their
native-precision coefficient products. -/
theorem coframe_product_eq_of_weighted_normalized_eq {ι ι' : Type*}
    (s : Finset ι) (s' : Finset ι') (a : ι → ℕ) (b : ι' → ℕ)
    (C : ι → PhysicalCoframeCap n) (D : ι' → PhysicalCoframeCap n)
    (hq : (∑ i ∈ s, a i • (C i).normalized) = ∑ j ∈ s', b j • (D j).normalized) :
    coframeCoefficients (weightedCoframeProduct s a C) =
      coframeCoefficients (weightedCoframeProduct s' b D) := by
  let W := weightedCoframeProduct s a C
  let V := weightedCoframeProduct s' b D
  let N := degreeDiagonal n
  let L (t : Fin (n + 1)) : Mat := ∑ i ∈ s, a i • (C i).connection t
  let M : Mat := ∑ t ∈ positiveCoordinates n, eulerWeight t • L t
  have hW : matrixDerivative (physicalEuler n) (W : Mat) = (W : Mat) * M :=
    euler_factor_of_positive_derivatives (W : Mat) L
      (fun t ht => weighted_product_derivative_factor s a C t ht)
  have hV : matrixDerivative (physicalEuler n) (V : Mat) = (V : Mat) * M := by
    apply euler_factor_of_positive_derivatives (V : Mat) L
    intro t ht
    have hc : L t = ∑ j ∈ s', b j • (D j).connection t :=
      connections_eq_of_normalized_eq s s' a b C D hq t
    rw [hc]
    exact weighted_product_derivative_factor s' b D t ht
  have hWN : N * (W : Mat) = (W : Mat) * (M + N) :=
    commutator_eq_factor (weighted_product_shape s a C) hW
  have hVN : N * (V : Mat) = (V : Mat) * (M + N) :=
    commutator_eq_factor (weighted_product_shape s' b D) hV
  let Winv : Mat := ↑W⁻¹
  have hWinvW : Winv * (W : Mat) = 1 := W.inv_mul
  have hWWinv : (W : Mat) * Winv = 1 := W.mul_inv
  have hWinv : (M + N) * Winv = Winv * N := by
    calc
      _ = (Winv * (W : Mat)) * (M + N) * Winv := by rw [hWinvW, Matrix.one_mul]
      _ = Winv * ((W : Mat) * (M + N)) * Winv := by simp only [Matrix.mul_assoc]
      _ = Winv * (N * (W : Mat)) * Winv := by rw [← hWN]
      _ = (Winv * N) * ((W : Mat) * Winv) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWWinv, Matrix.mul_one]
  let R : Mat := (V : Mat) * Winv
  have hNR : N * R = R * N := by
    calc
      _ = (N * (V : Mat)) * Winv := by simp only [R, Matrix.mul_assoc]
      _ = (V : Mat) * ((M + N) * Winv) := by rw [hVN, Matrix.mul_assoc]
      _ = _ := by rw [hWinv]; simp only [R, Matrix.mul_assoc]
  obtain ⟨u, hu : (W : Mat) = Shields.toeplitzLower u (n + 1)⟩ := weighted_product_toeplitz s a C
  obtain ⟨v, hv : (V : Mat) = Shields.toeplitzLower v (n + 1)⟩ := weighted_product_toeplitz s' b D
  have hu₀ : u 0 = 1 := toeplitz_zero_coeff_of_unit_first_row (W : Mat) u hu
    (weighted_product_shape s a C).2
  have hv₀ : v 0 = 1 := toeplitz_zero_coeff_of_unit_first_row (V : Mat) v hv
    (weighted_product_shape s' b D).2
  let c := Shields.convCoeff v (Shields.recipCoeff u)
  have hWinvT : Winv = Shields.toeplitzLower (Shields.recipCoeff u) (n + 1) := by
    change (↑W⁻¹ : Mat) = _
    rw [Matrix.coe_units_inv, hu]
    exact Shields.inv_toeplitzLower (Shields.convCoeff_recipCoeff hu₀) (n + 1)
  have hR : R = Shields.toeplitzLower c (n + 1) := by
    change (V : Mat) * Winv = _
    rw [hv, hWinvT, Shields.toeplitzLower_mul]
  have hc₀ : c 0 = 1 := by simp [c, Shields.convCoeff, hv₀]
  have hR1 := degree_commute_toeplitz_one R c hR hc₀ hNR
  have hRV : R * (W : Mat) = (V : Mat) := by
    change ((V : Mat) * Winv) * (W : Mat) = (V : Mat)
    rw [Matrix.mul_assoc, hWinvW, Matrix.mul_one]
  have hWV : (W : Mat) = (V : Mat) := by
    simpa only [hR1, Matrix.one_mul] using hRV
  exact congrArg (fun A : Mat => A *ᵥ Pi.single 0 1) hWV

end SkewRestorationBash
