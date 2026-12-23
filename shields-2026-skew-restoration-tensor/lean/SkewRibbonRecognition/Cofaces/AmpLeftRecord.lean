-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpLeftRecord.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpLeftRecord.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpLeftRecord.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ReturnedChart
import Mathlib.Tactic

/-!
# The coefficients of the left record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the left record
`L = ℋ_{s - C₀} D(u)⁻¹` of the fixed block satisfies `L D(u) = ℋ_{s - C₀}`, i.e. in every order `n`
and at every column `c`,
`∑_b ∑_{p + q = n} [u^p] L_b · h(q r + B₀ b - C₀ c) = h(n r + s - C₀ c)`.

* `leftRecord_coeff`: the identity, whenever the fixed block has a unit determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {K : Type*} [CommRing K] {k : ℕ}

theorem leftRecord_mul (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hu : IsUnit (fixedBlock h r B₀ C₀).det) :
    Matrix.vecMul (leftRecord h r s B₀ C₀) (fixedBlock h r B₀ C₀) =
      fun c => respSeries h r (s - C₀ c) := by
  unfold leftRecord
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]

theorem leftRecord_coeff (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hu : IsUnit (fixedBlock h r B₀ C₀).det) (n : ℕ) (c : Fin k) :
    ∑ b, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (leftRecord h r s B₀ C₀ b) * h ((p.2 : ℤ) * r + B₀ b - C₀ c) =
        h ((n : ℤ) * r + s - C₀ c) := by
  have := congrFun (leftRecord_mul h r s B₀ C₀ hu) c
  have := congrArg (PowerSeries.coeff n) this
  simp only [Matrix.vecMul, dotProduct, fixedBlock, Matrix.of_apply, map_sum,
    PowerSeries.coeff_mul, respSeries, PowerSeries.coeff_mk] at this
  rw [show (n : ℤ) * r + s - C₀ c = n * r + (s - C₀ c) by ring, ← this]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => ?_
  rw [show (p.2 : ℤ) * r + B₀ b - C₀ c = p.2 * r + (B₀ b - C₀ c) by ring]

end SkewRibbonRecognition.Comparison
