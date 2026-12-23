-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftRing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftRing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLeftRing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLamPoint
import SkewRibbonRecognition.Cofaces.OrdinaryF1Value

/-!
# The left record of an ordinary finer over a commutative ring

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:row-value`: the
order-zero and order-one coefficients of the left record as matrix expressions
`L0 = ρ0 D0⁻¹`, `L1 = (ρ1 - L0 D1) D0⁻¹` over any commutative ring of letters, their agreement with
`leftRecord` over a field with invertible constant block, and their compatibility with ring maps
into fields.  The extended row `lamR` and the value `-∑_x λ_x h_{x-d}` follow.

* `L0R`, `L1R`, `coeff0_leftRecord_eq`, `coeff1_leftRecord_eq`, `L0R_map`, `L1R_map`.
* `lamR`, `lamR_map`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix
open scoped Matrix

section Ring

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The order-zero left record `ρ0 D0⁻¹`, `ρ0_c = h_{s - C c}`. -/
noncomputable def L0R (hR : ℤ → R) (s : ℤ) (B C : Fin k → ℤ) : Fin k → R :=
  (fun c => hR (s - C c)) ᵥ* (blockZero hR B C)⁻¹

/-- The order-one left record `(ρ1 - L0 D1) D0⁻¹`. -/
noncomputable def L1R (hR : ℤ → R) (r : ℕ) (s : ℤ) (B C : Fin k → ℤ) : Fin k → R :=
  (fun c => hR ((r : ℤ) + s - C c) - ∑ b, L0R hR s B C b * hR ((r : ℤ) + B b - C c)) ᵥ*
    (blockZero hR B C)⁻¹

/-- **A vector times an inverse commutes with ring maps** when the determinant is a unit. -/
theorem vecMul_inv_map {F : Type*} [CommRing F] (ψ : R →+* F) (A : Matrix (Fin k) (Fin k) R)
    (hA : IsUnit A.det) (v : Fin k → R) :
    (fun i => ψ ((v ᵥ* A⁻¹) i)) = (fun i => ψ (v i)) ᵥ* (A.map ψ)⁻¹ := by
  have hA' : IsUnit (A.map ψ).det := by
    have : (A.map ψ).det = ψ A.det := (RingHom.map_det ψ A).symm
    rw [this]; exact hA.map ψ
  have hx : (v ᵥ* A⁻¹) ᵥ* A = v := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hA, Matrix.vecMul_one]
  have hx' : (fun i => ψ ((v ᵥ* A⁻¹) i)) ᵥ* (A.map ψ) = fun i => ψ (v i) := by
    funext j
    have := congrArg ψ (congrFun hx j)
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul] at this ⊢
    exact this
  rw [← hx', Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hA', Matrix.vecMul_one]

end Ring

section Field

variable {K : Type*} [Field K] {k : ℕ}

/-- The order-zero coefficient of the left record is `L0R`. -/
theorem coeff0_leftRecord_eq (h : ℤ → K) (r : ℕ) (s : ℤ) (B C : Fin k → ℤ)
    (h0 : (blockZero h B C).det ≠ 0) (b : Fin k) :
    PowerSeries.coeff 0 (Comparison.leftRecord h r s B C b) = L0R h s B C b := by
  have hu : IsUnit (blockZero h B C).det := isUnit_iff_ne_zero.mpr h0
  have key : (fun b => PowerSeries.coeff 0 (Comparison.leftRecord h r s B C b)) = L0R h s B C := by
    have e : (fun b => PowerSeries.coeff 0 (Comparison.leftRecord h r s B C b)) ᵥ* blockZero h B C =
        fun c => h (s - C c) := by
      funext c
      have := leftRecord_order_zero h r s B C hu c
      simpa [Matrix.vecMul, dotProduct, blockZero] using this
    unfold L0R
    rw [← e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  exact congrFun key b

/-- The order-one coefficient of the left record is `L1R`. -/
theorem coeff1_leftRecord_eq (h : ℤ → K) (r : ℕ) (s : ℤ) (B C : Fin k → ℤ)
    (h0 : (blockZero h B C).det ≠ 0) (b : Fin k) :
    PowerSeries.coeff 1 (Comparison.leftRecord h r s B C b) = L1R h r s B C b := by
  have hu : IsUnit (blockZero h B C).det := isUnit_iff_ne_zero.mpr h0
  have hL0 : ∀ b, PowerSeries.coeff 0 (Comparison.leftRecord h r s B C b) = L0R h s B C b :=
    fun b => coeff0_leftRecord_eq h r s B C h0 b
  have e : (fun b => PowerSeries.coeff 1 (Comparison.leftRecord h r s B C b)) ᵥ* blockZero h B C =
      fun c => h ((r : ℤ) + s - C c) - ∑ b, L0R h s B C b * h ((r : ℤ) + B b - C c) := by
    funext c
    have := leftRecord_order_one h r s B C hu c
    simp only [hL0] at this
    rw [Finset.sum_add_distrib] at this
    simp only [Matrix.vecMul, dotProduct, blockZero, Matrix.of_apply]
    linear_combination this
  have key : (fun b => PowerSeries.coeff 1 (Comparison.leftRecord h r s B C b)) = L1R h r s B C := by
    unfold L1R
    rw [← e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  exact congrFun key b

end Field

section Map

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {k : ℕ}

theorem blockZero_map (ψ : R →+* F) (hR : ℤ → R) (B C : Fin k → ℤ) :
    (blockZero hR B C).map ψ = blockZero (fun m => ψ (hR m)) B C := by
  ext i j; simp [blockZero]

/-- `L0R` commutes with ring maps. -/
theorem L0R_map (ψ : R →+* F) (hR : ℤ → R) (s : ℤ) (B C : Fin k → ℤ)
    (hu : IsUnit (blockZero hR B C).det) (b : Fin k) :
    ψ (L0R hR s B C b) = L0R (fun m => ψ (hR m)) s B C b := by
  have := congrFun (vecMul_inv_map ψ (blockZero hR B C) hu (fun c => hR (s - C c))) b
  rw [blockZero_map] at this
  exact this

/-- `L1R` commutes with ring maps. -/
theorem L1R_map (ψ : R →+* F) (hR : ℤ → R) (r : ℕ) (s : ℤ) (B C : Fin k → ℤ)
    (hu : IsUnit (blockZero hR B C).det) (b : Fin k) :
    ψ (L1R hR r s B C b) = L1R (fun m => ψ (hR m)) r s B C b := by
  have := congrFun (vecMul_inv_map ψ (blockZero hR B C) hu
    (fun c => hR ((r : ℤ) + s - C c) - ∑ b, L0R hR s B C b * hR ((r : ℤ) + B b - C c))) b
  rw [blockZero_map] at this
  unfold L1R
  rw [this]
  congr 1
  funext c
  simp only [map_sub, map_sum, map_mul]
  congr 1
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [L0R_map ψ hR s B C hu]

/-- The extended row over a ring. -/
noncomputable def lamR (hR : ℤ → R) (r : ℕ) (s : ℤ) (B C : Fin k → ℤ) (x : ℤ) : R :=
  (if x = (r : ℤ) + s then -1 else 0) +
    ∑ β, (if B β = x then L1R hR r s B C β else 0) +
    ∑ β, (if (r : ℤ) + B β = x then L0R hR s B C β else 0)

/-- **The extended row over a ring commutes with ring maps into fields**, and is the extended row
of the left record of the mapped letters. -/
theorem lamR_map (ψ : R →+* F) (hR : ℤ → R) (r : ℕ) (s : ℤ) (B C : Fin k → ℤ)
    (hu : IsUnit (blockZero hR B C).det) (x : ℤ) :
    ψ (lamR hR r s B C x) = lamE (fun m => ψ (hR m)) r s B C x := by
  classical
  have hdet : (blockZero (fun m => ψ (hR m)) B C).det ≠ 0 := by
    rw [← blockZero_map]
    have : ((blockZero hR B C).map ψ).det = ψ (blockZero hR B C).det := (RingHom.map_det ψ _).symm
    rw [this]; exact (hu.map ψ).ne_zero
  unfold lamR lamE
  simp only [map_add, map_sum, apply_ite ψ, map_neg, map_one, map_zero]
  simp only [coeff0_leftRecord_eq _ r s B C hdet, coeff1_leftRecord_eq _ r s B C hdet,
    L1R_map ψ hR r s B C hu, L0R_map ψ hR s B C hu]

end Map

end SkewRibbonRecognition
