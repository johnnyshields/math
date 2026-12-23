-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/InverseCoeff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/InverseCoeff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/InverseCoeff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceGeneric
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The first two coefficients of the inverse of a one-period block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the response series before `ph:finite-block`, and
`ph:mixed-native`): the row record `ℓ = e_σ^T D(u)^{-1}` of the fixed block
`D(u) = (ℋ_{b - c}(u))`, `ℋ_d(u) = ∑_n h_{n r + d} u^n`, has
`[u^0] ℓ = e_σ^T D_0^{-1}` and `[u^1] ℓ = -e_σ^T D_0^{-1} D_1 D_0^{-1}`, with
`D_0 = JT_h(B₀, C₀)` and `D_1 = JT_h(r + B₀, C₀)`.

* `inv_coeff_zero`, `inv_coeff_one`: for a square matrix of power series over a field whose
  constant term `D_0` is invertible, the constant and linear terms of the inverse are `D_0^{-1}` and
  `-D_0^{-1} D_1 D_0^{-1}`.
* `mixedEll_coeff_zero`, `mixedEll_coeff_one`: the same for the mixed row record.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

/-- The matrix of `n`-th coefficients. -/
noncomputable def coeffMat (n : ℕ) (D : Matrix (Fin k) (Fin k) (PowerSeries K)) :
    Matrix (Fin k) (Fin k) K :=
  D.map (PowerSeries.coeff n)

theorem coeffMat_zero_mul (A B : Matrix (Fin k) (Fin k) (PowerSeries K)) :
    coeffMat 0 (A * B) = coeffMat 0 A * coeffMat 0 B := by
  have e : ∀ A : Matrix (Fin k) (Fin k) (PowerSeries K),
      coeffMat 0 A = A.map (PowerSeries.constantCoeff : PowerSeries K →+* K) := fun A => by
    ext i j; simp [coeffMat]
  rw [e, e, e]
  exact Matrix.map_mul

theorem coeffMat_one_mul (A B : Matrix (Fin k) (Fin k) (PowerSeries K)) :
    coeffMat 1 (A * B) = coeffMat 0 A * coeffMat 1 B + coeffMat 1 A * coeffMat 0 B := by
  ext i j
  simp only [coeffMat, map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

/-- **The constant and linear terms of the inverse.** -/
theorem inv_coeff (D : Matrix (Fin k) (Fin k) (PowerSeries K)) (h0 : (coeffMat 0 D).det ≠ 0) :
    coeffMat 0 D⁻¹ = (coeffMat 0 D)⁻¹ ∧
      coeffMat 1 D⁻¹ = -((coeffMat 0 D)⁻¹ * coeffMat 1 D * (coeffMat 0 D)⁻¹) := by
  have hdet : IsUnit D.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    refine isUnit_iff_ne_zero.mpr ?_
    convert h0 using 2
    ext i j
    simp [coeffMat]
  have hDE : D * D⁻¹ = 1 := mul_nonsing_inv D hdet
  have h1 : coeffMat 0 (D * D⁻¹) = 1 := by
    rw [hDE]; ext i j
    by_cases hij : i = j <;> simp [coeffMat, Matrix.one_apply, hij]
  have h2 : coeffMat 1 (D * D⁻¹) = 0 := by
    rw [hDE]; ext i j
    by_cases hij : i = j <;> simp [coeffMat, hij]
  rw [coeffMat_zero_mul] at h1
  rw [coeffMat_one_mul] at h2
  have hE0 : coeffMat 0 D⁻¹ = (coeffMat 0 D)⁻¹ := (Matrix.inv_eq_right_inv h1).symm
  refine ⟨hE0, ?_⟩
  have hu : IsUnit (coeffMat 0 D).det := isUnit_iff_ne_zero.mpr h0
  have e : coeffMat 1 D⁻¹ = (coeffMat 0 D)⁻¹ * (coeffMat 0 D * coeffMat 1 D⁻¹) := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [e, eq_neg_of_add_eq_zero_left h2, hE0, Matrix.mul_neg, Matrix.mul_assoc]

/-- The constant term of the fixed block is `JT_h(B₀, C₀)`. -/
theorem coeffMat_zero_fixedBlock (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    coeffMat 0 (fixedBlock h r B₀ C₀) = jtG h B₀ C₀ := by
  ext i j; simp [coeffMat, fixedBlock, respSeries, jtG]

/-- The linear term of the fixed block is `JT_h(r + B₀, C₀)`. -/
theorem coeffMat_one_fixedBlock (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    coeffMat 1 (fixedBlock h r B₀ C₀) = jtG h (fun i => (r : ℤ) + B₀ i) C₀ := by
  ext i j; simp [coeffMat, fixedBlock, respSeries, jtG]; ring_nf

/-- **`[u^0] ℓ = e_σ^T D_0^{-1}`.** -/
theorem mixedEll_coeff_zero (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ b : Fin k)
    (h0 : (jtG h B₀ C₀).det ≠ 0) :
    PowerSeries.coeff 0 (mixedEll h r B₀ C₀ σ b) = (jtG h B₀ C₀)⁻¹ σ b := by
  have := (inv_coeff (fixedBlock h r B₀ C₀) (by rwa [coeffMat_zero_fixedBlock])).1
  rw [coeffMat_zero_fixedBlock] at this
  have e := congrFun (congrFun this σ) b
  simpa [coeffMat, mixedEll] using e

/-- **`[u^1] ℓ = -e_σ^T D_0^{-1} D_1 D_0^{-1}`.** -/
theorem mixedEll_coeff_one (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) (σ b : Fin k)
    (h0 : (jtG h B₀ C₀).det ≠ 0) :
    PowerSeries.coeff 1 (mixedEll h r B₀ C₀ σ b) =
      -((jtG h B₀ C₀)⁻¹ * jtG h (fun i => (r : ℤ) + B₀ i) C₀ * (jtG h B₀ C₀)⁻¹) σ b := by
  have := (inv_coeff (fixedBlock h r B₀ C₀) (by rwa [coeffMat_zero_fixedBlock])).2
  rw [coeffMat_zero_fixedBlock, coeffMat_one_fixedBlock] at this
  have e := congrFun (congrFun this σ) b
  simpa [coeffMat, mixedEll] using e

end SkewRibbonRecognition
