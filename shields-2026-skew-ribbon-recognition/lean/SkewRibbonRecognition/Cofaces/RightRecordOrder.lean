/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.RowRecordOrder

/-!
# The right record of the fixed block, to order one

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`): the two-period block system
`D₂ = [[D₀, 0], [D₁, D₀]]` of the fixed block `D(u) = D₀ + u D₁ + ⋯` solves the right-hand side
`b(u) = b₀ + u b₁` as the first two coefficients of the series `D(u)⁻¹ b(u)`.

* `solveBlock`: the solution `x₀ = D₀⁻¹ b₀`, `x₁ = D₀⁻¹ (b₁ - D₁ x₀)` of `D₂ x = b`.
* `fixedBlock_mulVec_inv_coeff`: for the fixed block of an alphabet `hk`, the coefficients of
  `D(u)⁻¹ *ᵥ (b₀ + u b₁)` at orders zero and one are `x₀`, `x₁`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- The solution of the two-period block system `[[D₀, 0], [D₁, D₀]] (x₀, x₁) = (b₀, b₁)`. -/
noncomputable def solveBlock (D₀ D₁ : Matrix (Fin k) (Fin k) K) (b₀ b₁ : Fin k → K) :
    (Fin k → K) × (Fin k → K) :=
  (D₀⁻¹ *ᵥ b₀, D₀⁻¹ *ᵥ (b₁ - D₁ *ᵥ (D₀⁻¹ *ᵥ b₀)))

theorem solveBlock_spec (D₀ D₁ : Matrix (Fin k) (Fin k) K) (hD : D₀.det ≠ 0) (b₀ b₁ : Fin k → K) :
    D₀ *ᵥ (solveBlock D₀ D₁ b₀ b₁).1 = b₀ ∧
      D₁ *ᵥ (solveBlock D₀ D₁ b₀ b₁).1 + D₀ *ᵥ (solveBlock D₀ D₁ b₀ b₁).2 = b₁ := by
  have hu : IsUnit D₀.det := isUnit_iff_ne_zero.mpr hD
  unfold solveBlock
  simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  exact ⟨trivial, by abel⟩

/-- The solution of the block system is unique. -/
theorem solveBlock_unique (D₀ D₁ : Matrix (Fin k) (Fin k) K) (hD : D₀.det ≠ 0) (b₀ b₁ x₀ x₁ : Fin k → K)
    (h0 : D₀ *ᵥ x₀ = b₀) (h1 : D₁ *ᵥ x₀ + D₀ *ᵥ x₁ = b₁) :
    x₀ = (solveBlock D₀ D₁ b₀ b₁).1 ∧ x₁ = (solveBlock D₀ D₁ b₀ b₁).2 := by
  have hu : IsUnit D₀.det := isUnit_iff_ne_zero.mpr hD
  have e0 : x₀ = D₀⁻¹ *ᵥ b₀ := by
    rw [← h0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  refine ⟨e0, ?_⟩
  have e1 : D₀ *ᵥ x₁ = b₁ - D₁ *ᵥ x₀ := by rw [← h1]; abel
  have : x₁ = D₀⁻¹ *ᵥ (b₁ - D₁ *ᵥ x₀) := by
    rw [← e1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [this, e0]
  rfl

/-- **The right record to order one.**  For the fixed block of an alphabet `hk` with `D₀` invertible,
the series `D(u)⁻¹ *ᵥ (b₀ + u b₁)` has constant and linear coefficients `solveBlock D₀ D₁ b₀ b₁`. -/
theorem fixedBlock_inv_mulVec_coeff (hk : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (h0 : IsUnit (blockZero hk B₀ C₀).det) (b₀ b₁ : Fin k → K) :
    (fun c => PowerSeries.coeff 0
        (((fixedBlock hk r B₀ C₀)⁻¹ *ᵥ fun c => PowerSeries.C (b₀ c) +
          PowerSeries.X * PowerSeries.C (b₁ c)) c)) =
        (solveBlock (blockZero hk B₀ C₀) (blockOne hk r B₀ C₀) b₀ b₁).1 ∧
    (fun c => PowerSeries.coeff 1
        (((fixedBlock hk r B₀ C₀)⁻¹ *ᵥ fun c => PowerSeries.C (b₀ c) +
          PowerSeries.X * PowerSeries.C (b₁ c)) c)) =
        (solveBlock (blockZero hk B₀ C₀) (blockOne hk r B₀ C₀) b₀ b₁).2 := by
  have hD := fixedBlock_det_isUnit hk r B₀ C₀ h0
  set bser : Fin k → PowerSeries K := fun c => PowerSeries.C (b₀ c) +
    PowerSeries.X * PowerSeries.C (b₁ c) with hbser
  set x := (fixedBlock hk r B₀ C₀)⁻¹ *ᵥ bser with hx
  have hsol : fixedBlock hk r B₀ C₀ *ᵥ x = bser := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec]
  have e0 : ∀ b, ∑ c, (blockZero hk B₀ C₀) b c * PowerSeries.coeff 0 (x c) = b₀ b := by
    intro b
    have := congrArg (PowerSeries.coeff 0) (congrFun hsol b)
    simp only [Matrix.mulVec, dotProduct, map_sum, PowerSeries.coeff_mul, hbser, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at this
    simpa [fixedBlock, blockZero, respSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      using this
  have e1 : ∀ b, ∑ c, (blockOne hk r B₀ C₀) b c * PowerSeries.coeff 0 (x c) +
      ∑ c, (blockZero hk B₀ C₀) b c * PowerSeries.coeff 1 (x c) = b₁ b := by
    intro b
    have := congrArg (PowerSeries.coeff 1) (congrFun hsol b)
    simp only [Matrix.mulVec, dotProduct, map_sum, PowerSeries.coeff_mul, hbser, map_add] at this
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at this
    simp [fixedBlock, blockZero, blockOne, respSeries, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C] at this
    simp only [blockOne, blockZero, Matrix.of_apply, ← Finset.sum_add_distrib,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show (r : ℤ) + B₀ b - C₀ c = r + (B₀ b - C₀ c) by ring]
    ring
  have := solveBlock_unique (blockZero hk B₀ C₀) (blockOne hk r B₀ C₀)
    (isUnit_iff_ne_zero.mp h0) b₀ b₁ (fun c => PowerSeries.coeff 0 (x c))
    (fun c => PowerSeries.coeff 1 (x c)) (funext fun b => by simpa [Matrix.mulVec, dotProduct] using e0 b)
    (funext fun b => by simpa [Matrix.mulVec, dotProduct, Pi.add_apply] using e1 b)
  exact ⟨this.1, this.2⟩

end SkewRibbonRecognition.Comparison
