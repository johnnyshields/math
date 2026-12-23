-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Zero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Zero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Zero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Pulse
import SkewRibbonRecognition.Comparison.ResponseMap
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The neutral order `F_0` is outside independent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` ("The complete neutral `F_0` is
mark-only: its inverse row has zero private part by the triangular native matrix").

At order zero the fixed symbol is the constant matrix `D_0 = (h_{B_b - C_c})`.  An entry with a low
row `B_b ≤ v` and a high column `C_c > v` has a negative index, so `D_0` and its inverse are block
triangular for the splitting of the native rows at the width `v`.  The row `ρ_0 = (h_{s - C_c})`
lives on the low columns, so the order-zero left record vanishes at the high rows and a derivation
that kills the letters `h_m`, `m ≤ v`, kills it at the low rows.

* `coeff_zero_leftRecord_high`, `der_coeff_zero_leftRecord`: the order-zero left record.
* `der_coeffZ_zero_kindF`: the response of either kind at order zero.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Zero0

variable {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ}

/-- The constant matrix of the fixed symbol. -/
def fixedConst (h : ℤ → K) (B₀ C₀ : Fin k → ℤ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun b c => h (B₀ b - C₀ c)

theorem map_fixedBlock_constantCoeff (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    (fixedBlock h r B₀ C₀).map (PowerSeries.constantCoeff (R := K)) = fixedConst h B₀ C₀ := by
  refine Matrix.ext fun b c => ?_
  simp [fixedBlock, fixedConst, respSeries]

theorem isUnit_fixedConst (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) : IsUnit (fixedConst h B₀ C₀).det := by
  rw [← map_fixedBlock_constantCoeff h r B₀ C₀,
    show ((fixedBlock h r B₀ C₀).map (PowerSeries.constantCoeff (R := K))).det
      = PowerSeries.constantCoeff (fixedBlock h r B₀ C₀).det from
      (RingHom.map_det (PowerSeries.constantCoeff (R := K)) _).symm]
  exact hD.map _

theorem coeff_zero_leftRecord (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    PowerSeries.constantCoeff (leftRecord h r s B₀ C₀ b)
      = Matrix.vecMul (fun c => h (s - C₀ c)) (fixedConst h B₀ C₀)⁻¹ b := by
  have hinv := map_nonsing_inv (PowerSeries.constantCoeff (R := K)) (fixedBlock h r B₀ C₀) hD
  rw [map_fixedBlock_constantCoeff] at hinv
  unfold leftRecord
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hinv]
  simp [respSeries]

variable (h : ℤ → K) (v : ℤ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)

theorem fixedConst_blockTriangular (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) :
    Matrix.BlockTriangular (fixedConst h B₀ C₀) (fun i : Fin k => if B₀ i ≤ v then 1 else 0) := by
  intro i j hij
  simp only [fixedConst, Matrix.of_apply]
  by_cases hi : B₀ i ≤ v
  · by_cases hj : B₀ j ≤ v
    · simp [hi, hj] at hij
    · have hj' : ¬ C₀ j ≤ v := fun h' => hj ((hlo j).mpr h')
      exact hneg _ (by omega)
  · simp [hi] at hij

variable {h v s B₀ C₀}

/-- The order-zero left record vanishes at the high rows. -/
theorem coeff_zero_leftRecord_high (r : ℕ) (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hs : s ≤ v)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) (hb : ¬ B₀ b ≤ v) :
    PowerSeries.constantCoeff (leftRecord h r s B₀ C₀ b) = 0 := by
  have hD0 := isUnit_fixedConst h r B₀ C₀ hD
  haveI := Matrix.invertibleOfIsUnitDet _ hD0
  have hbt := Matrix.blockTriangular_inv_of_blockTriangular
    (fixedConst_blockTriangular h v B₀ C₀ hneg hv hlo)
  rw [coeff_zero_leftRecord h r s B₀ C₀ hD]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : B₀ c ≤ v
  · rw [hbt (i := c) (j := b) (by simp [hc, hb]), mul_zero]
  · have hc' : ¬ C₀ c ≤ v := fun h' => hc ((hlo c).mpr h')
    rw [hneg _ (by omega), zero_mul]

/-- A derivation killing the letters `h_m`, `m ≤ v`, kills the order-zero left record. -/
theorem der_coeff_zero_leftRecord (d : Derivation ℚ K K) (r : ℕ)
    (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v) (hz : ∀ m, m ≤ v → d (h m) = 0)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hs : s ≤ v) (hC0 : ∀ c, 0 ≤ C₀ c)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    d (PowerSeries.constantCoeff (leftRecord h r s B₀ C₀ b)) = 0 := by
  have hD0 := isUnit_fixedConst h r B₀ C₀ hD
  haveI := Matrix.invertibleOfIsUnitDet _ hD0
  have hbt := Matrix.blockTriangular_inv_of_blockTriangular
    (fixedConst_blockTriangular h v B₀ C₀ hneg hv hlo)
  set M := (fixedConst h B₀ C₀)⁻¹ with hM
  have hdD : ∀ x y, B₀ x ≤ v → d (fixedConst h B₀ C₀ x y) = 0 := fun x y hx => by
    simp only [fixedConst, Matrix.of_apply]
    exact hz _ (by have := hC0 y; omega)
  have hdM : ∀ c b', B₀ c ≤ v → d (M c b') = 0 := by
    intro c b' hc
    have := derivation_inv d (fixedConst h B₀ C₀) hD0
    have h1 : derMatrix d M c b' = d (M c b') := rfl
    rw [← h1, hM, this]
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    have : ∀ x, M c x * derMatrix d (fixedConst h B₀ C₀) x y = 0 := by
      intro x
      by_cases hx : B₀ x ≤ v
      · simp only [derMatrix, Matrix.map_apply]; rw [hdD x y hx, mul_zero]
      · rw [hbt (i := c) (j := x) (by simp [hc, hx]), zero_mul]
    rw [Finset.sum_eq_zero fun x _ => this x, zero_mul]
  rw [coeff_zero_leftRecord h r s B₀ C₀ hD]
  simp only [Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : B₀ c ≤ v
  · rw [hdM c b hc, hz (s - C₀ c) (by have := hC0 c; omega)]
    simp
  · have hc' : ¬ C₀ c ≤ v := fun h' => hc ((hlo c).mpr h')
    rw [hneg _ (by omega)]
    simp

theorem der_coeff_zero_rowRecordAt (d : Derivation ℚ K K) (r : ℕ)
    (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v) (hz : ∀ m, m ≤ v → d (h m) = 0)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hs : s ≤ v) (hC0 : ∀ c, 0 ≤ C₀ c)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : ℤ) :
    d (PowerSeries.constantCoeff (rowRecordAt h r s B₀ C₀ β)) = 0 := by
  classical
  unfold rowRecordAt
  by_cases hβ : ∃ b, B₀ b = β
  · rw [dif_pos hβ]; exact der_coeff_zero_leftRecord d r hneg hv hz hlo hs hC0 hD _
  · rw [dif_neg hβ]; simp

/-- **The response of either kind at order zero is independent of a derivation killing the low
letters.** -/
theorem der_coeffZ_zero_kindF (d : Derivation ℚ K K) (r : ℕ)
    (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v) (hz : ∀ m, m ≤ v → d (h m) = 0)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hs : s ≤ v) (hC0 : ∀ c, 0 ≤ C₀ c)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (κ : Bool) (δ i : ℤ)
    (hi : κ = false → 0 ≤ i - δ) :
    d (coeffZ 0 (kindF κ h r s δ B₀ C₀ i)) = 0 := by
  have h0 : ∀ f : K⟦X⟧, coeffZ 0 f = PowerSeries.constantCoeff f := fun f => by
    simp [coeffZ]
  rw [h0]
  cases κ
  · have hx := hi rfl
    simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG, thetaSeries]
    simp only [map_sub, map_sum, map_mul, Derivation.leibniz, smul_eq_mul]
    have hr0 : ∀ y, PowerSeries.constantCoeff (respSeries h r y) = h y := fun y => by
      simp [respSeries]
    simp only [hr0]
    rw [hz (s - (i - δ)) (by omega)]
    rw [zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [der_coeff_zero_leftRecord d r hneg hv hz hlo hs hC0 hD x, mul_zero, add_zero]
    by_cases hbx : B₀ x ≤ v
    · rw [hz _ (by omega), mul_zero]
    · rw [coeff_zero_leftRecord_high r hneg hv hlo hs hD x hbx, zero_mul]
  · simp only [kindF, ite_true, ordinaryFP, lambdaSeries]
    split_ifs with hb
    · simp
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow_mul']
      split_ifs with hq
      · have hq0 : ((i - δ) / (r : ℤ)).toNat = 0 := by omega
        simp only [hq0, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        unfold lambdaBase
        split_ifs
        · simp
        · exact der_coeff_zero_rowRecordAt d r hneg hv hz hlo hs hC0 hD _
      · simp

end Zero0

end SkewRibbonRecognition.Comparison
