/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.TwoCopyCoframes

/-!
# The first two periods of the two-copy solve

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:ordinary-two-copy`): the fixed matrix
`D₂ = [[D₀, 0, 0], [D₁, D₀, 0], [E₂, E₁, K₀]]` is block lower triangular, so on its first two block
rows the solution of `D₂ y = b` is the solution of the two-period system alone,
`y₀ = D₀⁻¹ b₀`, `y₁ = D₀⁻¹ (b₁ - D₁ y₀)`.

* `twoCopy_first_second`: the first- and second-period components of `D₂⁻¹ *ᵥ b`, which are the
  entries of the right coframe vector `v₀ = -D₂⁻¹ b` of `coframe_twoCopy_records`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {L : Type*} [Field L] {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

/-- **The first two periods of `D₂⁻¹ b`**: with `y = D₂⁻¹ *ᵥ b`, the components
`y₀ = y (inl (inl ·))`, `y₁ = y (inl (inr ·))` satisfy the two-period system. -/
theorem twoCopy_first_second (D₀ D₁ : Matrix n n L) (E₂ E₁ : Matrix k n L) (K₀ : Matrix k k L)
    (h₀ : IsUnit D₀.det) (hK : IsUnit K₀.det) (b : (n ⊕ n) ⊕ k → L) :
    D₀ *ᵥ (fun x => ((twoCopyBlocks D₀ D₁ E₂ E₁ K₀)⁻¹ *ᵥ b) (Sum.inl (Sum.inl x))) =
        (fun x => b (Sum.inl (Sum.inl x))) ∧
      D₁ *ᵥ (fun x => ((twoCopyBlocks D₀ D₁ E₂ E₁ K₀)⁻¹ *ᵥ b) (Sum.inl (Sum.inl x))) +
        D₀ *ᵥ (fun x => ((twoCopyBlocks D₀ D₁ E₂ E₁ K₀)⁻¹ *ᵥ b) (Sum.inl (Sum.inr x))) =
        (fun x => b (Sum.inl (Sum.inr x))) := by
  set D₂ := twoCopyBlocks D₀ D₁ E₂ E₁ K₀ with hD₂def
  have hD₂ : IsUnit D₂.det := by
    rw [hD₂def, det_two_copy_blocks]; exact (h₀.pow 2).mul hK
  set y := D₂⁻¹ *ᵥ b with hy
  have hsol : D₂ *ᵥ y = b := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD₂, Matrix.one_mulVec]
  have hyd : y = Sum.elim (Sum.elim (fun x => y (Sum.inl (Sum.inl x)))
      (fun x => y (Sum.inl (Sum.inr x)))) (fun e => y (Sum.inr e)) := by
    funext z
    rcases z with (z | z) | z <;> rfl
  rw [hyd, hD₂def, twoCopyBlocks, Matrix.fromBlocks_mulVec] at hsol
  have hsol1 := congrArg (fun f => fun x => f (Sum.inl x)) hsol
  simp only [Sum.elim_inl, Matrix.zero_mulVec, add_zero] at hsol1
  rw [Matrix.fromBlocks_mulVec] at hsol1
  constructor
  · funext a
    have := congrFun hsol1 (Sum.inl a)
    simpa [Matrix.zero_mulVec] using this
  · funext a
    have := congrFun hsol1 (Sum.inr a)
    simpa [Matrix.zero_mulVec, add_comm] using this

end SkewRibbonRecognition
