/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.NoncommProd
import SkewRestorationBash.CoframeCentering
import SkewRestorationBash.PositiveShift
import SkewRestorationBash.UpperRecognition

/-!
# The weighted coframe product gradient

The first-column coefficient model represents the product modulo the actual
coordinate cutoff. Differentiation at one tied positive raw gives each positive
column of the weighted normalized inverse. The actual unit entry of the raw
column then determines column zero, without an independent derivative at zero.
This is the product-to-matrix entrance of `a24cap:native-power`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

-- Use the same algebra-module instance as the bundled physical derivation.
noncomputable local instance (priority := 1100) coframeProductIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] :
    Module ℤ K := Algebra.toModule

/-- One complete weak cap, with its independently placed row and column flags and
an inverse of their actual raw submatrix. -/
structure PhysicalCoframeCap (n : ℕ) where
  rows : Finset (Fin (n + 1))
  cols : Finset (Fin (n + 1))
  row_zero_absent : 0 ∉ rows
  column_zero_absent : 0 ∉ cols
  inverse : Matrix (↥cols) (↥rows) CohField
  raw_mul_inverse :
    (physicalRawMatrix (n + 1)).submatrix (Subtype.val : ↥rows → Fin (n + 1))
      (Subtype.val : ↥cols → Fin (n + 1)) * inverse = (1 : Matrix (↥rows) (↥rows) CohField)
  inverse_mul_raw :
    inverse * (physicalRawMatrix (n + 1)).submatrix (Subtype.val : ↥rows → Fin (n + 1))
      (Subtype.val : ↥cols → Fin (n + 1)) = (1 : Matrix (↥cols) (↥cols) CohField)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

private theorem toeplitz_commute_product (a b : ℕ → CohField) :
    Commute (Shields.toeplitzLower a (n + 1)) (Shields.toeplitzLower b (n + 1)) := by
  change Shields.toeplitzLower a (n + 1) * Shields.toeplitzLower b (n + 1) = _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun j => b (k - j) * a j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range_succ_iff.1 hj
  rw [show k + 1 - 1 - j = k - j from by omega, show k - (k - j) = j from by omega, mul_comm]

namespace PhysicalCoframeCap

/-- The physical inclusion of the retained rows. -/
def rowEmbedding (B : PhysicalCoframeCap n) : (↥B.rows) ↪ Fin (n + 1) :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The physical inclusion of the retained columns. -/
def colEmbedding (B : PhysicalCoframeCap n) : (↥B.cols) ↪ Fin (n + 1) :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The row embedding has precisely the retained physical rows as its range. -/
theorem range_rowEmbedding (B : PhysicalCoframeCap n) :
    Set.range B.rowEmbedding = (↑B.rows : Set (Fin (n + 1))) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact i.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The column embedding has precisely the retained physical columns as its range. -/
theorem range_colEmbedding (B : PhysicalCoframeCap n) :
    Set.range B.colEmbedding = (↑B.cols : Set (Fin (n + 1))) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact i.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The exterior column is not a retained flag. -/
theorem colEmbedding_ne_zero (B : PhysicalCoframeCap n) (c : ↥B.cols) :
    B.colEmbedding c ≠ 0 := by
  intro h
  have hc : B.colEmbedding c ∈ B.cols := c.property
  rw [h] at hc
  exact B.column_zero_absent hc

/-- Column zero is absent from the range of the physical inclusion. -/
theorem zero_notMem_range_colEmbedding (B : PhysicalCoframeCap n) :
    (0 : Fin (n + 1)) ∉ Set.range B.colEmbedding := by
  rintro ⟨c, hc⟩
  exact B.colEmbedding_ne_zero c hc

/-- The actual embedded negative inverse of the cap. -/
noncomputable def negativeInverse (B : PhysicalCoframeCap n) : Mat :=
  embeddedNegativeInverse B.rowEmbedding B.colEmbedding B.inverse

/-- Its actual creation coefficients, extended by zero above the cutoff. -/
noncomputable def coefficients (B : PhysicalCoframeCap n) : ℕ → CohField :=
  columnCoefficients (creationColumn B.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1))

private theorem coefficients_zero (B : PhysicalCoframeCap n) : B.coefficients 0 = 1 :=
  embedded_creation_coefficient_zero B.rowEmbedding B.colEmbedding B.inverse B.colEmbedding_ne_zero

/-- The existing own Toeplitz gauge, with its actual creation column. -/
noncomputable def gauge (B : PhysicalCoframeCap n) : Matˣ :=
  physicalCapGauge (physicalRawMatrix (n + 1)) B.rowEmbedding B.colEmbedding B.inverse
    B.zero_notMem_range_colEmbedding

/-- The normalized physical inverse of this cap. -/
noncomputable def normalized (B : PhysicalCoframeCap n) : Mat :=
  normalizedInverse B.gauge B.negativeInverse

/-- The Toeplitz multiplier of the normalized response to the retained input `t`. -/
noncomputable def connection (B : PhysicalCoframeCap n) (t : Fin (n + 1)) : Mat :=
  Shields.toeplitzLower (columnCoefficients (B.normalized *ᵥ Pi.single t 1)) (n + 1)

/-- Reading the first column of the connection recovers the retained `Q` response. -/
theorem connection_mulVec_first (B : PhysicalCoframeCap n) (t : Fin (n + 1)) :
    B.connection t *ᵥ Pi.single 0 1 = B.normalized *ᵥ Pi.single t 1 := by
  rw [connection, toeplitz_lower_mulVec_first]
  funext i
  exact dite_eq_left i.isLt

/-- The normalized inverse annihilates the actual raw column, whose first entry is the unit. -/
theorem normalized_raw_zero (B : PhysicalCoframeCap n) :
    B.normalized *ᵥ (physicalRawMatrix (n + 1) *ᵥ Pi.single 0 1) = 0 := by
  have hG : (B.gauge : Mat) *ᵥ Pi.single 0 1 =
      creationColumn B.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1) := by
    change Shields.toeplitzLower B.coefficients (n + 1) *ᵥ Pi.single 0 1 = _
    rw [toeplitz_lower_mulVec_first]
    funext i
    exact dite_eq_left i.isLt
  apply normalized_inverse_annihilates_raw B.gauge B.negativeInverse (physicalRawMatrix (n + 1))
    (Pi.single 0 1) _ _ hG
  · exact toeplitz_commute_product B.coefficients physicalLetters
  · exact embedded_negative_inverse_contract B.rowEmbedding B.colEmbedding
      (physicalRawMatrix (n + 1)) B.inverse B.raw_mul_inverse

private theorem gauge_derivative_factor (B : PhysicalCoframeCap n) (t : Fin (n + 1))
    (ht : 0 < t.val) :
    matrixDerivative (rawLetterDerivation t.val) (B.gauge : Mat) =
      (B.gauge : Mat) * B.connection t := by
  have hP := physical_embedded_inverse_derivative ht B.rowEmbedding B.colEmbedding B.inverse
    B.raw_mul_inverse B.inverse_mul_raw
  have ha : (fun i : Fin (n + 1) => B.coefficients i.val) =
      creationColumn B.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1) := by
    funext i
    exact dite_eq_left i.isLt
  have hL : (↑(B.gauge)⁻¹ : Mat) * matrixDerivative (rawLetterDerivation t.val) (B.gauge : Mat) =
      B.connection t :=
    physical_toeplitz_connection t ht B.negativeInverse B.coefficients B.coefficients_zero ha hP
  calc
    _ = (B.gauge : Mat) * ((↑(B.gauge)⁻¹ : Mat) *
        matrixDerivative (rawLetterDerivation t.val) (B.gauge : Mat)) := by
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    _ = _ := by rw [hL]

end PhysicalCoframeCap

private theorem gauges_commute (A B : PhysicalCoframeCap n) : Commute A.gauge B.gauge := by
  change A.gauge * B.gauge = B.gauge * A.gauge
  apply Units.ext
  exact (toeplitz_commute_product A.coefficients B.coefficients (n := n)).eq

private theorem connection_commute_gauge (A B : PhysicalCoframeCap n) (t : Fin (n + 1)) :
    Commute (A.connection t) (B.gauge : Mat) :=
  toeplitz_commute_product _ B.coefficients

variable {ι : Type*}

private theorem weighted_gauge_pairwise (s : Finset ι) (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) :
    (↑s : Set ι).Pairwise (Function.onFun Commute (fun i => (B i).gauge ^ weight i)) := by
  intro i _ j _ _
  exact ((gauges_commute (B i) (B j)).pow_left _).pow_right _

/-- The unit product is independent of the order of the finite index set, since
all factors are powers of actual Toeplitz multipliers. -/
noncomputable def weightedCoframeProduct (s : Finset ι) (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) : Matˣ :=
  s.noncommProd (fun i => (B i).gauge ^ weight i) (weighted_gauge_pairwise s weight B)

private theorem weighted_coframe_product_empty (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) : weightedCoframeProduct ∅ weight B = 1 :=
  Finset.noncommProd_empty (fun i => (B i).gauge ^ weight i) (weighted_gauge_pairwise ∅ weight B)

private theorem weighted_coframe_product_insert [DecidableEq ι] (s : Finset ι) (i : ι)
    (hi : i ∉ s) (weight : ι → ℕ) (B : ι → PhysicalCoframeCap n) :
    weightedCoframeProduct (insert i s) weight B =
      (B i).gauge ^ weight i * weightedCoframeProduct s weight B := by
  exact Finset.noncommProd_insert_of_notMem s i (fun j => (B j).gauge ^ weight j)
    (weighted_gauge_pairwise (insert i s) weight B) hi

private theorem connection_commute_product (A : PhysicalCoframeCap n) (t : Fin (n + 1))
    (s : Finset ι) (weight : ι → ℕ) (B : ι → PhysicalCoframeCap n) :
    Commute (A.connection t) (weightedCoframeProduct s weight B : Mat) := by
  unfold weightedCoframeProduct
  apply Finset.noncommProd_induction (p := fun W : Matˣ => Commute (A.connection t) (W : Mat))
  · intro X Y hX hY
    exact hX.mul_right hY
  · exact Commute.one_right _
  · intro j _
    rw [Units.val_pow_eq_pow_val]
    exact (connection_commute_gauge A (B j) t).pow_right _

private theorem derivative_mul_of_factors (t : ℕ) (A B L M : Mat)
    (hA : matrixDerivative (rawLetterDerivation t) A = A * L)
    (hB : matrixDerivative (rawLetterDerivation t) B = B * M) (hLB : Commute L B) :
    matrixDerivative (rawLetterDerivation t) (A * B) = (A * B) * (L + M) := by
  rw [matrix_derivative_mul, hA, hB, Matrix.mul_add, Matrix.mul_assoc A L B, hLB.eq]
  simp only [Matrix.mul_assoc]

private theorem gauge_power_derivative (A : PhysicalCoframeCap n) (t : Fin (n + 1))
    (ht : 0 < t.val) (k : ℕ) :
    matrixDerivative (rawLetterDerivation t.val) (↑(A.gauge ^ k) : Mat) =
      (↑(A.gauge ^ k) : Mat) * (k • A.connection t) := by
  simp only [Units.val_pow_eq_pow_val]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    apply derivative_mul_of_factors t.val _ _ _ _ ih (A.gauge_derivative_factor t ht)
    change (k • A.connection t) * (A.gauge : Mat) = (A.gauge : Mat) * (k • A.connection t)
    rw [smul_mul_assoc, mul_smul_comm, (connection_commute_gauge A A t).eq]

/-- Leibniz over the actual finite product of powers: multiplying its derivative
on the left by the product inverse yields the weighted sum of connections. -/
theorem weighted_product_derivative_factor (s : Finset ι) (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) (t : Fin (n + 1)) (ht : 0 < t.val) :
    matrixDerivative (rawLetterDerivation t.val) (weightedCoframeProduct s weight B : Mat) =
      (weightedCoframeProduct s weight B : Mat) * ∑ i ∈ s, weight i • (B i).connection t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [weighted_coframe_product_empty, Units.val_one, matrix_derivative_one,
      Finset.sum_empty, Matrix.mul_zero]
  | @insert i s hi ih =>
    rw [weighted_coframe_product_insert s i hi, Units.val_mul, Finset.sum_insert hi]
    apply derivative_mul_of_factors t.val _ _ _ _ (gauge_power_derivative (B i) t ht _) ih
    change (weight i • (B i).connection t) * (weightedCoframeProduct s weight B : Mat) = _
    rw [smul_mul_assoc, mul_smul_comm, (connection_commute_product (B i) t s weight B).eq]

private theorem toeplitz_product_exists (A B : Mat)
    (ha : ∃ a, A = Shields.toeplitzLower a (n + 1))
    (hb : ∃ b, B = Shields.toeplitzLower b (n + 1)) :
    ∃ c, A * B = Shields.toeplitzLower c (n + 1) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨Shields.convCoeff a b, Shields.toeplitzLower_mul a b (n + 1)⟩

private theorem toeplitz_one_exists : ∃ a, (1 : Mat) = Shields.toeplitzLower a (n + 1) :=
  ⟨_, (Shields.toeplitzLower_one (n + 1)).symm⟩

private theorem gauge_power_toeplitz (A : PhysicalCoframeCap n) (k : ℕ) :
    ∃ a, (↑(A.gauge ^ k) : Mat) = Shields.toeplitzLower a (n + 1) := by
  simp only [Units.val_pow_eq_pow_val]
  induction k with
  | zero => rw [pow_zero]; exact toeplitz_one_exists
  | succ k ih =>
    rw [pow_succ]
    exact toeplitz_product_exists _ _ ih ⟨A.coefficients, rfl⟩

/-- An actual finite product of powers of coframe multipliers remains lower Toeplitz. -/
theorem weighted_product_toeplitz (s : Finset ι) (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) :
    ∃ a, (weightedCoframeProduct s weight B : Mat) = Shields.toeplitzLower a (n + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [weighted_coframe_product_empty, Units.val_one]
    exact toeplitz_one_exists
  | @insert i s hi ih =>
    rw [weighted_coframe_product_insert s i hi, Units.val_mul]
    exact toeplitz_product_exists _ _ (gauge_power_toeplitz (B i) _) ih

private theorem toeplitz_eq_of_first_coord (A B : Mat)
    (ha : ∃ a, A = Shields.toeplitzLower a (n + 1))
    (hb : ∃ b, B = Shields.toeplitzLower b (n + 1))
    (h : A *ᵥ Pi.single 0 1 = B *ᵥ Pi.single 0 1) : A = B := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [toeplitz_lower_mulVec_first, toeplitz_lower_mulVec_first] at h
  ext i j
  by_cases hij : j.val ≤ i.val
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_left hij, ite_eq_left hij]
    exact congrFun h (⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (n + 1))
  · simp only [Shields.toeplitzLower_apply, ite_eq_right hij]

/-- The retained coefficients of a multiplier are its value on the constant series. -/
noncomputable def coframeCoefficients (G : Matˣ) : Fin (n + 1) → CohField :=
  (G : Mat) *ᵥ Pi.single 0 1

/-- For lower Toeplitz matrices, the retained coefficients of multiplication are
exactly the truncated product of the two coefficient vectors. -/
private theorem coframe_coefficients_mul (G U : Matˣ)
    (hG : ∃ a, (G : Mat) = Shields.toeplitzLower a (n + 1)) :
    coframeCoefficients (G * U) = truncatedMul (coframeCoefficients G) (coframeCoefficients U) := by
  obtain ⟨a, ha⟩ := hG
  change ((G : Mat) * (U : Mat)) *ᵥ Pi.single 0 1 =
    truncatedMul ((G : Mat) *ᵥ Pi.single 0 1) ((U : Mat) *ᵥ Pi.single 0 1)
  rw [← Matrix.mulVec_mulVec, ha, toeplitz_lower_mulVec_first]
  exact toeplitz_lower_mulVec_eq_truncated_mul a _

/-- A coframe power is computed by repeated multiplication modulo `z^(n+1)`. -/
theorem coframe_power_coefficients_succ (B : PhysicalCoframeCap n) (k : ℕ) :
    coframeCoefficients (B.gauge ^ (k + 1)) =
      truncatedMul (coframeCoefficients (B.gauge ^ k)) (coframeCoefficients B.gauge) := by
  rw [pow_succ]
  exact coframe_coefficients_mul _ _ (gauge_power_toeplitz B k)

/-- Inserting one weighted factor multiplies the retained series by its actual power
modulo `z^(n+1)`. -/
theorem weighted_coframe_coefficients_insert [DecidableEq ι] (s : Finset ι) (i : ι)
    (hi : i ∉ s) (weight : ι → ℕ) (B : ι → PhysicalCoframeCap n) :
    coframeCoefficients (weightedCoframeProduct (insert i s) weight B) =
      truncatedMul (coframeCoefficients ((B i).gauge ^ weight i))
        (coframeCoefficients (weightedCoframeProduct s weight B)) := by
  rw [weighted_coframe_product_insert s i hi]
  exact coframe_coefficients_mul _ _ (gauge_power_toeplitz (B i) (weight i))

/-- For the actual finite weighted product and native power, equality at the retained
coefficient precision is exactly equality of their Toeplitz multipliers. -/
theorem weighted_coframe_coefficients_eq_iff (s : Finset ι) (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) (base : PhysicalCoframeCap n) :
    coframeCoefficients (weightedCoframeProduct s weight B) =
      coframeCoefficients (base.gauge ^ (∑ i ∈ s, weight i)) ↔
      (weightedCoframeProduct s weight B : Mat) =
        (↑(base.gauge ^ (∑ i ∈ s, weight i)) : Mat) := by
  constructor
  · intro h
    exact toeplitz_eq_of_first_coord _ _ (weighted_product_toeplitz s weight B)
      (gauge_power_toeplitz base _) h
  · intro h
    exact congrArg (fun A : Mat => A *ᵥ Pi.single 0 1) h

/-- The original weighted coframe product identity modulo `z^(n+1)` gives the complete
weighted physical `Q` equality (`a24cap:native-power`). No derivative at the unit occurs. -/
theorem weighted_normalized_eq_of_coframe_product (s : Finset ι) (weight : ι → ℕ)
    (B : ι → PhysicalCoframeCap n) (base : PhysicalCoframeCap n)
    (hproduct : coframeCoefficients (weightedCoframeProduct s weight B) =
      coframeCoefficients (base.gauge ^ (∑ i ∈ s, weight i))) :
    (∑ i ∈ s, weight i • (B i).normalized) = (∑ i ∈ s, weight i) • base.normalized := by
  let D : Mat := (∑ i ∈ s, weight i • (B i).normalized) - (∑ i ∈ s, weight i) • base.normalized
  let h := physicalRawMatrix (n + 1) *ᵥ Pi.single 0 1
  have hunit : h 0 = 1 := by
    change (Shields.toeplitzLower physicalLetters (n + 1) *ᵥ Pi.single 0 1) 0 = 1
    exact congrFun (toeplitz_lower_mulVec_first physicalLetters n) 0
  have hraw : D *ᵥ h = 0 := by
    simp only [D, h, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      PhysicalCoframeCap.normalized_raw_zero, smul_zero, Finset.sum_const_zero, sub_zero]
  have hcols (t : Fin (n + 1)) (ht : t ≠ 0) : D *ᵥ Pi.single t 1 = 0 := by
    have hpos : 0 < t.val := Nat.pos_of_ne_zero (fun hz => ht (Fin.ext hz))
    let W := weightedCoframeProduct s weight B
    let V := base.gauge ^ (∑ i ∈ s, weight i)
    have hWV : (W : Mat) = (V : Mat) :=
      (weighted_coframe_coefficients_eq_iff s weight B base).1 hproduct
    have hder := (weighted_product_derivative_factor s weight B t hpos).symm.trans
      ((congrArg (matrixDerivative (rawLetterDerivation t.val)) hWV).trans
        (gauge_power_derivative base t hpos (∑ i ∈ s, weight i)))
    have hlog : (∑ i ∈ s, weight i • (B i).connection t) =
        (∑ i ∈ s, weight i) • base.connection t := by
      change (W : Mat) * (∑ i ∈ s, weight i • (B i).connection t) =
        (V : Mat) * ((∑ i ∈ s, weight i) • base.connection t) at hder
      rw [← hWV] at hder
      exact (Units.mul_right_inj W).1 hder
    have hv := congrArg (fun A : Mat => A *ᵥ Pi.single 0 1) hlog
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec,
      PhysicalCoframeCap.connection_mulVec_first] at hv
    simp only [D, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, hv, sub_self]
  exact sub_eq_zero.mp (matrix_eq_zero_of_mulVec_and_basis_columns D h 0 hunit hraw hcols)

end SkewRestorationBash
