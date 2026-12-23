-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/EffectiveCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/EffectiveCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/EffectiveCurrent.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# The effective current: Schur-complement differentiation of the source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:effective-current`).

For the source matrix `M = [[A, B], [C, D]]` with `D` invertible and Schur complement
`S = A - B D⁻¹ C` invertible, the raised trace is
`tr (adj M * K) = det M * (tr (S⁻¹ * (W K U)) + tr (D⁻¹ K₂₂))`,
with `W K U = K₁₁ - B D⁻¹ K₂₁ - K₁₂ D⁻¹ C + B D⁻¹ K₂₂ D⁻¹ C` the `W = (I, -B D⁻¹)`,
`U = (I; -D⁻¹ C)` compression of `K`.  For two sources with the same fixed blocks `B, C, D` and the
same whole determinant, the difference of the raised traces is
`det M * tr ((S⁻¹ - S'⁻¹) * (W K U))`: the common fixed trace cancels.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {α : Type*} [CommRing α] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- The compression `W K U` of `K` by `W = (I, -B D⁻¹)` and `U = (I; -D⁻¹ C)`. -/
def compress (B : Matrix m n α) (C : Matrix n m α) (D' : Matrix n n α)
    (K11 : Matrix m m α) (K12 : Matrix m n α) (K21 : Matrix n m α) (K22 : Matrix n n α) :
    Matrix m m α :=
  K11 - B * D' * K21 - K12 * D' * C + B * D' * K22 * D' * C

/-- The block inverse of `[[A, B], [C, D]]` in terms of `D⁻¹` and `S⁻¹`. -/
def blockInv (B : Matrix m n α) (C : Matrix n m α) (D' : Matrix n n α) (S' : Matrix m m α) :
    Matrix (m ⊕ n) (m ⊕ n) α :=
  fromBlocks S' (-(S' * B * D')) (-(D' * C * S')) (D' + D' * C * S' * B * D')

theorem fromBlocks_mul_blockInv (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D D' : Matrix n n α) (S' : Matrix m m α) (hD : D * D' = 1)
    (hS : (A - B * D' * C) * S' = 1) :
    fromBlocks A B C D * blockInv B C D' S' = 1 := by
  unfold blockInv
  rw [fromBlocks_multiply, ← fromBlocks_one]
  have e11 : A * S' + B * -(D' * C * S') = 1 := by
    rw [← hS]
    simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have e12 : A * -(S' * B * D') + B * (D' + D' * C * S' * B * D') = 0 := by
    have : A * -(S' * B * D') + B * (D' + D' * C * S' * B * D')
        = -(((A - B * D' * C) * S') * B * D') + B * D' := by
      simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.neg_mul]
      abel
    rw [this, hS]
    simp
  have e21 : C * S' + D * -(D' * C * S') = 0 := by
    have : C * S' + D * -(D' * C * S') = C * S' - (D * D') * (C * S') := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rw [this, hD]
    simp
  have e22 : C * -(S' * B * D') + D * (D' + D' * C * S' * B * D') = 1 := by
    have : C * -(S' * B * D') + D * (D' + D' * C * S' * B * D')
        = D * D' + ((D * D') - 1) * (C * S' * B * D') := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul]
      abel
    rw [this, hD]
    simp
  rw [e11, e12, e21, e22]

/-- The adjugate of a block matrix in terms of the Schur complement inverse. -/
theorem adjugate_fromBlocks_eq (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D D' : Matrix n n α) (S' : Matrix m m α) (hD : D * D' = 1)
    (hS : (A - B * D' * C) * S' = 1) :
    adjugate (fromBlocks A B C D) = (fromBlocks A B C D).det • blockInv B C D' S' := by
  have h1 := fromBlocks_mul_blockInv A B C D D' S' hD hS
  calc adjugate (fromBlocks A B C D)
      = adjugate (fromBlocks A B C D) * (fromBlocks A B C D * blockInv B C D' S') := by
        rw [h1, Matrix.mul_one]
    _ = (adjugate (fromBlocks A B C D) * fromBlocks A B C D) * blockInv B C D' S' := by
        rw [Matrix.mul_assoc]
    _ = _ := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

theorem trace_fromBlocks' (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D : Matrix n n α) : trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

/-- **`ph:effective-current`, trace form.** -/
theorem trace_adjugate_fromBlocks (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D D' : Matrix n n α) (S' : Matrix m m α) (hD : D * D' = 1)
    (hS : (A - B * D' * C) * S' = 1)
    (K11 : Matrix m m α) (K12 : Matrix m n α) (K21 : Matrix n m α) (K22 : Matrix n n α) :
    trace (adjugate (fromBlocks A B C D) * fromBlocks K11 K12 K21 K22)
      = (fromBlocks A B C D).det *
          (trace (S' * compress B C D' K11 K12 K21 K22) + trace (D' * K22)) := by
  rw [adjugate_fromBlocks_eq A B C D D' S' hD hS, smul_mul_assoc, trace_smul, smul_eq_mul]
  congr 1
  unfold blockInv compress
  rw [fromBlocks_multiply, trace_fromBlocks']
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    trace_add, trace_sub, trace_neg]
  have c1 : trace (D' * C * S' * K12) = trace (S' * (K12 * D' * C)) := by
    have := Matrix.trace_mul_comm (D' * C) (S' * K12)
    simpa [Matrix.mul_assoc] using this
  have c2 : trace (D' * C * S' * B * D' * K22) = trace (S' * (B * D' * K22 * D' * C)) := by
    have := Matrix.trace_mul_comm (D' * C) (S' * B * D' * K22)
    simpa [Matrix.mul_assoc] using this
  simp only [Matrix.mul_assoc] at c1 c2 ⊢
  rw [c1, c2]
  ring

theorem adjugate_eq_det_smul_of_mul_eq_one {S S' : Matrix m m α} (h : S * S' = 1) :
    adjugate S = S.det • S' := by
  calc adjugate S = adjugate S * (S * S') := by rw [h, Matrix.mul_one]
    _ = (adjugate S * S) * S' := by rw [Matrix.mul_assoc]
    _ = _ := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

/-- **`ph:effective-current`.**  Two sources with the same fixed blocks `B, C, D`, the same whole
determinant `e ≠ 0` and the same raised trace have equal compressed traces against the inverses of
their Schur complements; with equal Schur determinants this is
`∑_{j,k} (𝒜_V - 𝒜_{V'})(j, k) (W K U)_{j,k} = 0` for the Schur adjugates. -/
theorem effective_current [IsDomain α] (A A' : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α)
    (D D' : Matrix n n α) (S' S'' : Matrix m m α) (hD : D * D' = 1)
    (hS : (A - B * D' * C) * S' = 1) (hS' : (A' - B * D' * C) * S'' = 1)
    (K11 : Matrix m m α) (K12 : Matrix m n α) (K21 : Matrix n m α) (K22 : Matrix n n α)
    (hdet : (fromBlocks A B C D).det = (fromBlocks A' B C D).det)
    (he : (fromBlocks A B C D).det ≠ 0)
    (hcur : trace (adjugate (fromBlocks A B C D) * fromBlocks K11 K12 K21 K22)
      = trace (adjugate (fromBlocks A' B C D) * fromBlocks K11 K12 K21 K22)) :
    trace (S' * compress B C D' K11 K12 K21 K22) = trace (S'' * compress B C D' K11 K12 K21 K22) := by
  rw [trace_adjugate_fromBlocks A B C D D' S' hD hS,
    trace_adjugate_fromBlocks A' B C D D' S'' hD hS', ← hdet] at hcur
  have := mul_left_cancel₀ he hcur
  exact add_right_cancel this

/-- The Schur-adjugate form: with equal Schur determinants `σ`, the coarse adjugates
`adj S = σ S'⁻¹`-style differences are orthogonal to the compression. -/
theorem effective_current_adjugate [IsDomain α] (S S' S'' T : Matrix m m α) (σ : α)
    (hS : S * S' = 1) (hT : T * S'' = 1) (hσ : S.det = σ) (hσT : T.det = σ)
    (W : Matrix m m α)
    (h : trace (S' * W) = trace (S'' * W)) :
    trace ((adjugate S - adjugate T) * W) = 0 := by
  rw [adjugate_eq_det_smul_of_mul_eq_one hS, adjugate_eq_det_smul_of_mul_eq_one hT, hσ, hσT,
    ← smul_sub, smul_mul_assoc, trace_smul, Matrix.sub_mul, trace_sub, h]
  simp

end SkewRibbonRecognition.Comparison
