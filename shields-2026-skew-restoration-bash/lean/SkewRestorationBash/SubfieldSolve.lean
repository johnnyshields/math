/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A uniquely determined unknown of a rational linear system is rational

If a square linear system has coefficients and right-hand side in a subfield `F` of `K`, and its
determinant is nonzero, its unique solution in `K` has all entries in `F`.  This is the closing
step of the coarse-only conclusion for the grid quotient `U`: the contact conditions are linear
over the original coarse field, and the full native block on the retained flags is invertible, so
each `U_j` lies in that field.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

namespace Rational

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι] [DecidableEq ι]

/-- The unique `K`-solution of an `F`-rational system with nonzero determinant is `F`-rational. -/
theorem solution_mem_subfield (M : Matrix ι ι F) (b : ι → F) (hdet : M.det ≠ 0) (u : ι → K)
    (hu : (M.map (algebraMap F K)) *ᵥ u = fun i => algebraMap F K (b i)) :
    ∃ v : ι → F, u = fun i => algebraMap F K (v i) := by
  refine ⟨M⁻¹ *ᵥ b, ?_⟩
  have hdetK : (M.map (algebraMap F K)).det ≠ 0 := by
    have h := (algebraMap F K).map_det M
    change _ = (M.map (algebraMap F K)).det at h
    rw [← h]
    exact (map_ne_zero _).mpr hdet
  have hU : IsUnit (M.map (algebraMap F K)).det := isUnit_iff_ne_zero.mpr hdetK
  have hv : (M.map (algebraMap F K)) *ᵥ (fun i => algebraMap F K ((M⁻¹ *ᵥ b) i)) =
      fun i => algebraMap F K (b i) := by
    have h1 : (fun i => algebraMap F K ((M⁻¹ *ᵥ b) i)) =
        (M⁻¹.map (algebraMap F K)) *ᵥ (fun i => algebraMap F K (b i)) := by
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum]
    rw [h1, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr hdet), Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have hinj : Function.Injective ((M.map (algebraMap F K)).mulVec) := by
    intro x y hxy
    have := congrArg (fun z => (M.map (algebraMap F K))⁻¹ *ᵥ z) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU] using this
  exact hinj (hu.trans hv.symm)

end Rational

end SkewRestorationBash
