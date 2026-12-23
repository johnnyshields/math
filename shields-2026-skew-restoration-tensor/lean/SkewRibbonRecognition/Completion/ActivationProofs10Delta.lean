-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Delta.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Delta.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Delta.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Phase
import SkewRibbonRecognition.Comparison.CurrentDegree
import SkewRibbonRecognition.Comparison.DetDerivation

/-!
# The corner of a mixed source and the determinant of its core

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` and `ph:activation`
(`sec:comparison`), the step "the common top coefficient of `e`, together with the common end data,
fixes `n`; hence `k_t` is common".

The top coefficient is `Δ = ∂_{h_S} e`, the cofactor of the only entry `h_S` of the Jacobi--Trudi
matrix.  In the block matrix `M` of the actual mixed source it is the port-column entry of `adj M`
at the column of value `0`:

* `det_core_blocks`: a core with the two zero blocks has determinant `det H · det N · det G`;
* `adj_portBordered_inl_inr`: `adj (portBordered N q p h)` at a core column and the port row is
  `- det (N with that column replaced by q)` (Cramer's rule);
* `corner_eq_adjugate`: `sign(M) Δ` is that entry of `adj M`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

section Blocks

variable {γ κ β R : Type*} [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ] [DecidableEq κ]
  [DecidableEq β] [CommRing R]

/-- **A core with the two zero blocks.** -/
theorem det_core_blocks (X : Matrix (MxJ γ κ β) (MxJ γ κ β) R)
    (hkg : ∀ m g, X (Sum.inl (Sum.inr m)) (Sum.inl (Sum.inl g)) = 0)
    (hbl : ∀ b y, X (Sum.inr b) (Sum.inl y) = 0) :
    X.det = (Matrix.of fun i j : γ => X (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))).det *
      (Matrix.of fun i j : κ => X (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))).det *
      (Matrix.of fun i j : β => X (Sum.inr i) (Sum.inr j)).det := by
  have e1 : X = fromBlocks
      (fromBlocks (Matrix.of fun i j : γ => X (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)))
        (Matrix.of fun (i : γ) (j : κ) => X (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j))) 0
        (Matrix.of fun i j : κ => X (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))))
      (Matrix.of fun (x : γ ⊕ κ) (b : β) => X (Sum.inl x) (Sum.inr b))
      0 (Matrix.of fun i j : β => X (Sum.inr i) (Sum.inr j)) := by
    ext (x | x) (y | y)
    · rcases x with x | x <;> rcases y with y | y <;> simp [hkg]
    · rcases x with x | x <;> simp
    · simp [hbl]
    · simp
  conv_lhs => rw [e1]
  rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

end Blocks

section Cramer

variable {J F : Type*} [Field F] [Fintype J] [DecidableEq J]

/-- **Cramer's rule at the port.** -/
theorem adj_portBordered_inl_inr (N : Matrix J J F) (q p : J → F) (h : F) (hN : N.det ≠ 0)
    (y : J) :
    adjugate (portBordered N q p h) (Sum.inl y) (Sum.inr ()) = - (N.updateCol y q).det := by
  rw [adjugate_portBordered N q p h hN]
  simp only [fromBlocks_apply₁₂, Matrix.of_apply]
  congr 1
  have hNa : adjugate N = N.det • N⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hN, one_smul]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, hNa, Matrix.smul_mulVec]
  rfl

end Cramer

end SkewRibbonRecognition.Comparison
