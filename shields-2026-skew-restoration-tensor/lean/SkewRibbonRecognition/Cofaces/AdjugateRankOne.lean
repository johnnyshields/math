-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AdjugateRankOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AdjugateRankOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AdjugateRankOne.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp

/-!
# The adjugate of a singular matrix with one-dimensional kernels is rank one

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("neutralize the
unique coarse top letter using its nonzero proper corner; the full adjugate becomes
`𝒜_V(j,k) = κ G_k C_{M-j}`"): if `det A = 0` and the right kernel of `A` is spanned by `v` and
its left kernel by `w`, then `adj A = c · v wᵀ`.

* `adjugate_eq_outer`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **A singular matrix with one-dimensional kernels has a rank-one adjugate.** -/
theorem adjugate_eq_outer (A : Matrix n n K) (hdet : A.det = 0) (v w : n → K)
    (hv : ∀ x, A *ᵥ x = 0 → ∃ c : K, x = c • v)
    (hw : ∀ y, y ᵥ* A = 0 → ∃ c : K, y = c • w) (i0 : n) (hvi : v i0 ≠ 0) :
    ∃ c : K, ∀ i j, A.adjugate i j = c * v i * w j := by
  -- the columns of the adjugate lie in the kernel
  have hcol : ∀ j, ∃ l : K, ∀ i, A.adjugate i j = l * v i := fun j => by
    obtain ⟨l, hl⟩ := hv (fun i => A.adjugate i j) (by
      funext i
      have := congrFun (congrFun (mul_adjugate A) i) j
      simp only [hdet, zero_smul, Matrix.zero_apply] at this
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this)
    exact ⟨l, fun i => by simpa using congrFun hl i⟩
  -- the rows lie in the left kernel
  have hrow : ∀ i, ∃ m : K, ∀ j, A.adjugate i j = m * w j := fun i => by
    obtain ⟨m, hm⟩ := hw (fun j => A.adjugate i j) (by
      funext j
      have := congrFun (congrFun (adjugate_mul A) i) j
      simp only [hdet, zero_smul, Matrix.zero_apply] at this
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this)
    exact ⟨m, fun j => by simpa using congrFun hm j⟩
  obtain ⟨m0, hm0⟩ := hrow i0
  refine ⟨m0 / v i0, fun i j => ?_⟩
  obtain ⟨l, hl⟩ := hcol j
  have h1 : l * v i0 = m0 * w j := by rw [← hl i0, hm0 j]
  have h2 : l = m0 * w j / v i0 := eq_div_of_mul_eq hvi h1
  rw [hl i, h2]
  field_simp

end SkewRibbonRecognition
