-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedBlockConst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedBlockConst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedBlockConst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The constant term of the fixed block and of the left record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`,
`ph:ordinary-two-copy`: the fixed block `D(u) = fixedBlock h r B₀ C₀` is a unit of the matrix ring
over `K⟦u⟧` exactly when its constant term `D₀ = (h(B₀ b - C₀ c))` is invertible, and the constant
term of the left record `ℓ = ℋ_{s - C₀} D⁻¹` solves `ℓ₀ D₀ = h(s - C₀ ·)`.

* `isUnit_det_fixedBlock`: `D₀.det ≠ 0 → IsUnit D.det`.
* `leftRecord_const_mul`: `ℓ₀ ᵥ* D₀ = (h(s - C₀ c))_c`.
* `leftRecord_coeff_zero_lower`: if `D₀` is block lower-triangular for a predicate `p` (`p`-rows
  vanish on `¬p`-columns), the right-hand side vanishes on the `¬p`-columns and the `¬p`-block of
  `D₀` is invertible, then `[u⁰] ℓ_b = 0` for `¬ p b`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

theorem constantCoeff_fixedBlock (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    (fixedBlock h r B₀ C₀).map (constantCoeff : PowerSeries K →+* K) =
      Matrix.of fun b c => h (B₀ b - C₀ c) := by
  ext b c
  simp [fixedBlock, respSeries]

theorem isUnit_det_fixedBlock (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hdet : (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0) :
    IsUnit (fixedBlock h r B₀ C₀).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h1 : constantCoeff (fixedBlock h r B₀ C₀).det =
      ((fixedBlock h r B₀ C₀).map (constantCoeff : PowerSeries K →+* K)).det :=
    RingHom.map_det _ _
  rw [h1, constantCoeff_fixedBlock]
  exact isUnit_iff_ne_zero.mpr hdet

theorem leftRecord_const_mul (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) :
    (fun b => constantCoeff (leftRecord h r s B₀ C₀ b)) ᵥ*
        (Matrix.of fun b c => h (B₀ b - C₀ c)) = fun c => h (s - C₀ c) := by
  have h1 : leftRecord h r s B₀ C₀ ᵥ* fixedBlock h r B₀ C₀ =
      fun c => respSeries h r (s - C₀ c) := by
    unfold leftRecord
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hD, Matrix.vecMul_one]
  funext c
  have := congrArg (fun v => constantCoeff (v c)) h1
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul] at this
  simpa [fixedBlock, respSeries, Matrix.vecMul, dotProduct] using this

theorem leftRecord_coeff_zero_lower (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (p : Fin k → Prop) [DecidablePred p] (hD : IsUnit (fixedBlock h r B₀ C₀).det)
    (hzero : ∀ b c, p b → ¬ p c → h (B₀ b - C₀ c) = 0) (hrhs : ∀ c, ¬ p c → h (s - C₀ c) = 0)
    (hB : (Matrix.of fun (b c : {i // ¬ p i}) => h (B₀ b - C₀ c)).det ≠ 0) (b : Fin k)
    (hb : ¬ p b) : coeff 0 (leftRecord h r s B₀ C₀ b) = 0 := by
  classical
  have key := leftRecord_const_mul h r s B₀ C₀ hD
  set y : {i // ¬ p i} → K := fun i => constantCoeff (leftRecord h r s B₀ C₀ i.val) with hy
  have hy0 : y ᵥ* (Matrix.of fun (b c : {i // ¬ p i}) => h (B₀ b - C₀ c)) = 0 := by
    funext c
    have h1 := congrFun key c.val
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at h1 ⊢
    rw [hrhs c.val c.property] at h1
    have h2 : ∑ i : Fin k, constantCoeff (leftRecord h r s B₀ C₀ i) * h (B₀ i - C₀ c.val) =
        ∑ i : {i // ¬ p i}, y i * h (B₀ i.val - C₀ c.val) := by
      rw [← Fintype.sum_subtype_add_sum_subtype p
        (fun i => constantCoeff (leftRecord h r s B₀ C₀ i) * h (B₀ i - C₀ c.val))]
      have h0 : ∑ i : {i // p i}, constantCoeff (leftRecord h r s B₀ C₀ i.val) *
          h (B₀ i.val - C₀ c.val) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hzero i.val c.val i.property c.property, mul_zero]
      rw [h0, zero_add]
    simpa [h2] using h1
  have := Matrix.eq_zero_of_vecMul_eq_zero hB hy0
  simpa using congrFun this ⟨b, hb⟩

end SkewRibbonRecognition
