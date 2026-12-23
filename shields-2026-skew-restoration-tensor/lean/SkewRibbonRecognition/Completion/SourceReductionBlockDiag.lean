-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBlockDiag.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBlockDiag.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBlockDiag.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Determinants and adjugates of a matrix that is block diagonal for a predicate

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "The private determinants cancel in these marked-to-marked Cramer ratios."  If a square
matrix `M` over a commutative ring has `M a b = 0` whenever exactly one of `a`, `b` satisfies a
predicate `p`, then `det M` is the product of the determinants of the two diagonal blocks
(`det_eq_of_blockDiag`), and the adjugate entry `(c, i)` with `p c` and `p i` is the determinant of
the block of the complement times the adjugate entry of the block of `p` (`adjugate_blockDiag`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section blockdiag

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (p : ι → Prop) [DecidablePred p]

/-- The diagonal block of `M` on the indices satisfying `p`. -/
def blockOf (M : Matrix ι ι R) : Matrix {a // p a} {a // p a} R :=
  M.submatrix Subtype.val Subtype.val

/-- The diagonal block of `M` on the indices not satisfying `p`. -/
def blockOfNot (M : Matrix ι ι R) : Matrix {a // ¬ p a} {a // ¬ p a} R :=
  M.submatrix Subtype.val Subtype.val

/-- **The determinant of a block diagonal matrix.** -/
theorem det_eq_of_blockDiag (M : Matrix ι ι R) (h : ∀ a b, (p a ↔ ¬ p b) → M a b = 0) :
    M.det = (blockOf p M).det * (blockOfNot p M).det := by
  have e := Equiv.sumCompl p
  have h1 : M.submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      Matrix.fromBlocks (blockOf p M) 0 0 (blockOfNot p M) := by
    ext (i | i) (j | j)
    · rfl
    · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact h _ _ ⟨fun _ => j.2, fun _ => i.2⟩
    · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact h _ _ ⟨fun hh => absurd hh i.2, fun hh => absurd j.2 hh⟩
    · rfl
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCompl p), h1, Matrix.det_fromBlocks_zero₂₁]

/-- **The adjugate of a block diagonal matrix**, at a pair of indices satisfying `p`. -/
theorem adjugate_blockDiag (M : Matrix ι ι R) (h : ∀ a b, (p a ↔ ¬ p b) → M a b = 0) {c i : ι}
    (hc : p c) (hi : p i) :
    (Matrix.adjugate M) c i =
      (blockOfNot p M).det * (Matrix.adjugate (blockOf p M)) ⟨c, hc⟩ ⟨i, hi⟩ := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  have hM' : ∀ a b, (p a ↔ ¬ p b) → (M.updateRow i (Pi.single c 1)) a b = 0 := by
    intro a b hab
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.updateRow_self]
      have : b ≠ c := fun hbc => by subst hbc; exact (hab.1 hi) hc
      exact Pi.single_eq_of_ne this _
    · simp only [Matrix.updateRow_ne ha]; exact h a b hab
  rw [det_eq_of_blockDiag p _ hM']
  have hNot : blockOfNot p (M.updateRow i (Pi.single c 1)) = blockOfNot p M := by
    ext a b
    have : (a : ι) ≠ i := fun h' => a.2 (h' ▸ hi)
    simp [blockOfNot, Matrix.updateRow_ne this]
  have hP : blockOf p (M.updateRow i (Pi.single c 1)) =
      (blockOf p M).updateRow ⟨i, hi⟩ (Pi.single ⟨c, hc⟩ 1) := by
    ext a b
    by_cases ha : a = ⟨i, hi⟩
    · subst ha
      by_cases hb : b = ⟨c, hc⟩
      · subst hb; simp [blockOf]
      · have : (b : ι) ≠ c := fun h' => hb (Subtype.ext h')
        simp [blockOf, hb, this]
    · have : (a : ι) ≠ i := fun h' => ha (Subtype.ext h')
      simp [blockOf, Matrix.updateRow_ne ha, Matrix.updateRow_ne this]
  rw [hNot, hP, mul_comm]

end blockdiag

end SkewRibbonRecognition
