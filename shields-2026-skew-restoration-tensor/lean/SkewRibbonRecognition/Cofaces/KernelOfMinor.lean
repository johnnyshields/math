-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/KernelOfMinor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/KernelOfMinor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/KernelOfMinor.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import SkewRibbonRecognition.Cofaces.AdjugateRankOne

/-!
# A nonsingular minor pins down the kernel

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` (the adjugate of the
neutralized coherent matrix is `κ G_k C_{M-j}`): if a square matrix has a nonsingular minor
(the rows other than `i₀`, the columns other than `j₀`, matched by a bijection), then any vector
annihilated by the rows other than `i₀` is a multiple of an explicit vector `v`, with `v j₀ = 1`.

* `kernel_of_minor`: the right kernel.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- **The right kernel from a nonsingular minor.** -/
theorem kernel_of_minor (A : Matrix ι ι K) (i₀ j₀ : ι) (e : {i // i ≠ i₀} ≃ {j // j ≠ j₀})
    (hM : IsUnit (Matrix.of fun a b : {j // j ≠ j₀} => A (e.symm a).1 b.1).det) :
    ∃ v : ι → K, v j₀ = 1 ∧ ∀ x : ι → K, (∀ i, i ≠ i₀ → (A *ᵥ x) i = 0) → x = x j₀ • v := by
  classical
  set M : Matrix {j // j ≠ j₀} {j // j ≠ j₀} K :=
    Matrix.of fun a b => A (e.symm a).1 b.1 with hMdef
  set c : {j // j ≠ j₀} → K := fun a => A (e.symm a).1 j₀ with hc
  set u : {j // j ≠ j₀} → K := M⁻¹ *ᵥ c with hu
  refine ⟨fun j => if h : j = j₀ then 1 else -u ⟨j, h⟩, by simp, fun x hx => ?_⟩
  funext j
  by_cases hj : j = j₀
  · subst hj; simp
  · simp only [hj, dite_false, Pi.smul_apply, smul_eq_mul]
    -- the equations for the rows `e.symm a`
    have hrow : M *ᵥ (fun b : {j // j ≠ j₀} => x b.1) = -(x j₀) • c := by
      funext a
      have h1 := hx (e.symm a).1 (e.symm a).2
      simp only [Matrix.mulVec, dotProduct] at h1 ⊢
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀] at h1
      simp only [hMdef, hc, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      linear_combination h1
    have hx' : (fun b : {j // j ≠ j₀} => x b.1) = -(x j₀) • u := by
      have := congrArg (fun y => M⁻¹ *ᵥ y) hrow
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_neg] at this
      rw [this, hu]
    have := congrFun hx' ⟨j, hj⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at this
    rw [this]; ring

/-- **The left kernel from a nonsingular minor.** -/
theorem kernel_of_minor_left (A : Matrix ι ι K) (i₀ j₀ : ι) (e : {i // i ≠ i₀} ≃ {j // j ≠ j₀})
    (hM : IsUnit (Matrix.of fun a b : {j // j ≠ j₀} => A (e.symm a).1 b.1).det) :
    ∃ w : ι → K, w i₀ = 1 ∧ ∀ y : ι → K, (∀ j, j ≠ j₀ → (y ᵥ* A) j = 0) → y = y i₀ • w := by
  classical
  have hM' : IsUnit (Matrix.of fun a b : {i // i ≠ i₀} => A.transpose (e a).1 b.1).det := by
    have : (Matrix.of fun a b : {i // i ≠ i₀} => A.transpose (e a).1 b.1) =
        ((Matrix.of fun a b : {j // j ≠ j₀} => A (e.symm a).1 b.1).transpose).submatrix e e := by
      ext a b
      simp [Matrix.transpose_apply]
    rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
    exact hM
  obtain ⟨w, hw1, hw⟩ := kernel_of_minor A.transpose j₀ i₀ e.symm (by simpa using hM')
  exact ⟨w, hw1, fun y hy => hw y fun j hj => by simpa [Matrix.mulVec_transpose] using hy j hj⟩

/-- **The adjugate of a singular matrix with a nonsingular minor is an outer product.**  Here
`v j₀ = 1`, `w i₀ = 1` and `c` is the scalar of `adjugate_eq_outer`; the minor is the one deleting
row `i₀` and column `j₀`.  (For the neutralized coherent matrix this is the minor `κ`.) -/
theorem adjugate_eq_outer_of_minor (A : Matrix ι ι K) (hdet : A.det = 0) (i₀ j₀ : ι)
    (e : {i // i ≠ i₀} ≃ {j // j ≠ j₀})
    (hM : IsUnit (Matrix.of fun a b : {j // j ≠ j₀} => A (e.symm a).1 b.1).det) :
    ∃ (v w : ι → K) (c : K), v j₀ = 1 ∧ w i₀ = 1 ∧ ∀ i j, A.adjugate i j = c * v i * w j := by
  obtain ⟨v, hv1, hv⟩ := kernel_of_minor A i₀ j₀ e hM
  obtain ⟨w, hw1, hw⟩ := kernel_of_minor_left A i₀ j₀ e hM
  obtain ⟨c, hc⟩ := adjugate_eq_outer A hdet v w
    (fun x hx => ⟨x j₀, hv x fun i _ => by rw [hx]; rfl⟩)
    (fun y hy => ⟨y i₀, hw y fun j _ => by rw [hy]; rfl⟩) j₀ (by rw [hv1]; exact one_ne_zero)
  exact ⟨v, w, c, hv1, hw1, hc⟩

end SkewRibbonRecognition
