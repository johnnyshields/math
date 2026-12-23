/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionSelectors
import SkewRibbonRecognition.Completion.SourceReductionNativeBlocks

/-!
# The leading form of an adjugate entry of a graded matrix with even and odd vertices

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Its critical paths stay in marked blocks ...  The private determinants cancel."  For a
square matrix `𝐌` over `Λ` whose entry `(a, b)` has even pivot weight at most `ρ a - γ b`, where
the row potential `ρ` and the column potential `γ` have the same parity at every index, the leading
form matrix `topMat ρ γ 𝐌` is block diagonal for the parity of the potential, so the part of exact
weight `∑ρ - ∑γ - ρ i + γ c` of an adjugate entry `(c, i)` between two even vertices is the
determinant of the odd block of the leading form times the adjugate entry of its even block
(`ztop_adjugate_parity`).  For the bordered matrix of the source (`ρ'`, `γ'` the potentials of the
labels, the ports even) the even vertices are the marked native vertices and all the ports, and the
odd block is the private block of the native matrix.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section paritytop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r v : ℤ}

/-- The even vertices of a potential. -/
def EvenAt (ρ : ι → ℤ) (a : ι) : Prop := ρ a % 2 = 0

instance (ρ : ι → ℤ) (a : ι) : Decidable (EvenAt ρ a) := inferInstanceAs (Decidable (_ % 2 = 0))

/-- **The leading form of a block diagonal graded matrix is block diagonal.** -/
theorem topMat_blockDiag (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ)
    (hM : ∀ a b, ZDeg (pivW r v) (ρ a - γ b) (M a b)) (hE : ∀ a b, EvenW r v (M a b))
    (hpar : ∀ a, ρ a % 2 = γ a % 2) :
    ∀ a b, (EvenAt ρ a ↔ ¬ EvenAt ρ b) → topMat (pivW r v) ρ γ M a b = 0 := by
  intro a b hab
  have h1 : (ρ a - γ b) % 2 = 1 := by
    have := hpar b
    unfold EvenAt at hab
    omega
  simp only [topMat, Matrix.of_apply]
  exact ztop_eq_zero_of_zdeg_lt ((hM a b).of_even_odd (hE a b) h1) (by omega)

/-- **The leading form of an adjugate entry between even vertices.** -/
theorem ztop_adjugate_parity (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ)
    (hM : ∀ a b, ZDeg (pivW r v) (ρ a - γ b) (M a b)) (hE : ∀ a b, EvenW r v (M a b))
    (hpar : ∀ a, ρ a % 2 = γ a % 2) {c i : ι} (hc : EvenAt ρ c) (hi : EvenAt ρ i) :
    ztop (pivW r v) (∑ a, ρ a - ∑ b, γ b - ρ i + γ c) ((Matrix.adjugate M) c i) =
      (blockOfNot (EvenAt ρ) (topMat (pivW r v) ρ γ M)).det *
        (Matrix.adjugate (blockOf (EvenAt ρ) (topMat (pivW r v) ρ γ M))) ⟨c, hc⟩ ⟨i, hi⟩ := by
  rw [ztop_adjugate_entry M ρ γ hM]
  exact adjugate_blockDiag _ _ (topMat_blockDiag M ρ γ hM hE hpar) hc hi

/-- **The leading form of the determinant of a graded matrix with even and odd vertices.** -/
theorem ztop_det_parity (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ)
    (hM : ∀ a b, ZDeg (pivW r v) (ρ a - γ b) (M a b)) (hE : ∀ a b, EvenW r v (M a b))
    (hpar : ∀ a, ρ a % 2 = γ a % 2) :
    ztop (pivW r v) (∑ a, ρ a - ∑ b, γ b) M.det =
      (blockOf (EvenAt ρ) (topMat (pivW r v) ρ γ M)).det *
        (blockOfNot (EvenAt ρ) (topMat (pivW r v) ρ γ M)).det := by
  rw [ztop_det M ρ γ hM]
  exact det_eq_of_blockDiag _ _ (topMat_blockDiag M ρ γ hM hE hpar)

end paritytop

end SkewRibbonRecognition
