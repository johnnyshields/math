/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# The skewness cancellation in the endpoint scalar

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: "Multiply by the
actual outside coordinates and sum.  Skewness cancels the matrix".  For a skew matrix `A` with zero
diagonal, the quadratic form `x ᵀ A x` vanishes, so `∑ᵢ xᵢ Fᵢ = ∑ᵢ xᵢ cᵢ` for `F = A x + c`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Completion

open Finset

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- A skew matrix with zero diagonal has vanishing quadratic form, over any commutative ring. -/
theorem sum_quadratic_skew (A : ι → ι → R) (hA : ∀ i j, A i j = -A j i) (hd : ∀ i, A i i = 0)
    (x : ι → R) : ∑ i, x i * ∑ j, A i j * x j = 0 := by
  classical
  have e : ∑ i, x i * ∑ j, A i j * x j = ∑ p : ι × ι, x p.1 * (A p.1 p.2 * x p.2) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [mul_sum]
  rw [e]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    rw [hA p.1 p.2]
    simp only
    ring
  · intro p _ hne h
    apply hne
    have h1 : p.2 = p.1 := (Prod.mk.inj h).1
    simp [h1, hd]
  · intro p _; simp
  · intro p _; simp

/-- **Skewness cancels the matrix.**  If `F = A x + c` with `A` skew of zero diagonal, then
`∑ xᵢ Fᵢ = ∑ xᵢ cᵢ`. -/
theorem sum_mul_affine_skew (A : ι → ι → R) (hA : ∀ i j, A i j = -A j i) (hd : ∀ i, A i i = 0)
    (x c F : ι → R) (hF : ∀ i, F i = ∑ j, A i j * x j + c i) :
    ∑ i, x i * F i = ∑ i, x i * c i := by
  simp only [hF, mul_add, sum_add_distrib]
  rw [sum_quadratic_skew A hA hd x, zero_add]

/-- The same, in the split form of the endpoint argument: coordinates `u` on one index type
(`P`) and `w` on another (`G`), and responses `FP`, `FG` of the affine shape.  The pairing
`∑ uᵢ FPᵢ + ∑ wⱼ FGⱼ` equals the pairing with the intercepts. -/
theorem sum_split_affine_skew {κ : Type*} [Fintype κ] (A : ι ⊕ κ → ι ⊕ κ → R)
    (hA : ∀ i j, A i j = -A j i) (hd : ∀ i, A i i = 0) (u : ι → R) (w : κ → R) (cP : ι → R)
    (cG : κ → R) (FP : ι → R) (FG : κ → R)
    (hP : ∀ i, FP i = ∑ j, A (.inl i) j * Sum.elim u w j + cP i)
    (hG : ∀ k, FG k = ∑ j, A (.inr k) j * Sum.elim u w j + cG k) :
    ∑ i, u i * FP i + ∑ k, w k * FG k = ∑ i, u i * cP i + ∑ k, w k * cG k := by
  have := sum_mul_affine_skew A hA hd (Sum.elim u w) (Sum.elim cP cG) (Sum.elim FP FG)
    (fun i => by rcases i with i | k <;> [simpa using hP i; simpa using hG k])
  simpa [Fintype.sum_sum_type] using this

end SkewRibbonRecognition.Completion
