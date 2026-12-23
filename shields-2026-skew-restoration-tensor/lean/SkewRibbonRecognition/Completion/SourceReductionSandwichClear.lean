-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionCoarseJet

/-!
# Clearing the main-channel sandwich

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("The normalized mask
budget"): the main channel entry is `(adj 𝖳 · 𝖱⁻¹ · 𝒦 · 𝖲⁻¹ · adj 𝖳)(y₀, x₀)`.  With
`𝖳 = a⁻¹ (G_{x-y})`, a diagonal `𝖱⁻¹` and `𝖲⁻¹` coming from `Λ`, and a kernel from `Λ`, its
`a^{2(m-1)}` multiple is the image of the cleared double sum
`∑_{x,y} rl x · sl y · adj(G)(y₀, x) · adj(G)(y, x₀) · κ_{xy}` (`sandwich_clear`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section sandwichClear

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem sand_expand {R : Type*} [CommRing R] (P Q P' : Matrix m m R) (r s : m → R) (i j : m) :
    (P * diagonal r * Q * diagonal s * P') i j =
      ∑ x, ∑ y, P i x * r x * Q x y * s y * P' y j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_diagonal]

/-- **The cleared sandwich.** -/
theorem sandwich_clear (G Kn : Matrix m m Lambda) (rl sl : m → Lambda) (a : Lambda)
    (ha : algebraMap Lambda (FractionRing Lambda) a ≠ 0) (y0 x0 : m) :
    algebraMap Lambda (FractionRing Lambda)
        (∑ x, ∑ y, rl x * sl y * (adjugate G) y0 x * (adjugate G) y x0 * Kn x y) =
      algebraMap Lambda (FractionRing Lambda) a ^ (2 * (Fintype.card m - 1)) *
        (adjugate ((algebraMap Lambda (FractionRing Lambda) a)⁻¹ •
            G.map (algebraMap Lambda (FractionRing Lambda))) *
          diagonal (fun i => algebraMap Lambda (FractionRing Lambda) (rl i)) *
          Kn.map (algebraMap Lambda (FractionRing Lambda)) *
          diagonal (fun i => algebraMap Lambda (FractionRing Lambda) (sl i)) *
          adjugate ((algebraMap Lambda (FractionRing Lambda) a)⁻¹ •
            G.map (algebraMap Lambda (FractionRing Lambda)))) y0 x0 := by
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  have hadj : (G.map f).adjugate = (adjugate G).map f := (f.map_adjugate G).symm
  rw [Matrix.adjugate_smul, hadj]
  have hcancel : f a ^ (Fintype.card m - 1) * (f a)⁻¹ ^ (Fintype.card m - 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  rw [sand_expand]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_sum, map_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e : f a ^ (2 * (Fintype.card m - 1)) =
      (f a ^ (Fintype.card m - 1)) ^ 2 := by rw [← pow_mul]; ring_nf
  have key : (f a ^ (Fintype.card m - 1) * (f a)⁻¹ ^ (Fintype.card m - 1)) ^ 2 = 1 := by
    rw [hcancel, one_pow]
  calc f (rl x) * f (sl y) * f (adjugate G y0 x) * f (adjugate G y x0) * f (Kn x y)
      = (f a ^ (Fintype.card m - 1) * (f a)⁻¹ ^ (Fintype.card m - 1)) ^ 2 *
        (f (rl x) * f (sl y) * f (adjugate G y0 x) * f (adjugate G y x0) * f (Kn x y)) := by
        rw [key, one_mul]
    _ = _ := by rw [e]; ring

end sandwichClear

end SkewRibbonRecognition
