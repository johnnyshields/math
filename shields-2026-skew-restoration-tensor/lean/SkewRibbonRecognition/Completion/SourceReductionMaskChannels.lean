-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskChannels.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskChannels.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskChannels.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The four channels of a bordered inverse sandwich

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget" and "All four channels and the tail observation").  For the bordered matrix
`𝐌 = [[N, Q₀], [P, H]]` with native block `N` and port block `H`, put
`V₀ = [−P N⁻¹, 1]` (the full rows `ℓ_x` of the paper), `U₀ = [−N⁻¹ Q₀; 1]` (the full columns `u_y`),
`S = H − P N⁻¹ Q₀` and `𝐍 = diag (N⁻¹, 0)`.  Then

* `inv_fromBlocks_channels`: `𝐌⁻¹ = U₀ S⁻¹ V₀ + 𝐍`;
* `four_channels`: for every raised matrix `K`, `𝐌⁻¹ K 𝐌⁻¹` is the sum of the main channel
  `U₀ S⁻¹ (V₀ K U₀) S⁻¹ V₀`, the native-left channel `𝐍 K U₀ S⁻¹ V₀`, the native-right channel
  `U₀ S⁻¹ V₀ K 𝐍` and the native/native channel `𝐍 K 𝐍`.

The restoration kernel is `V₀ K U₀`, whose `(x, y)` entry is `ℓ_x K u_y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section channels

variable {n m F : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Field F]

/-- The full rows `ℓ_x = (−h_{x, C_M} N⁻¹, e_xᵀ)`. -/
noncomputable def rowsV0 (N : Matrix n n F) (P : Matrix m n F) : Matrix m (n ⊕ m) F :=
  fromCols (-(P * N⁻¹)) 1

/-- The full columns `u_y = (−N⁻¹ h_{I_M, y}; e_y)`. -/
noncomputable def colsU0 (N : Matrix n n F) (Q0 : Matrix n m F) : Matrix (n ⊕ m) m F :=
  fromRows (-(N⁻¹ * Q0)) 1

/-- The Schur complement of the native block. -/
noncomputable def schurC (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (H : Matrix m m F) : Matrix m m F := H - P * N⁻¹ * Q0

/-- The native inverse extended by zero. -/
noncomputable def nativeInv (N : Matrix n n F) : Matrix (n ⊕ m) (n ⊕ m) F :=
  fromBlocks N⁻¹ 0 0 0

/-- The restoration kernel: its `(x, y)` entry is `ℓ_x K u_y`. -/
noncomputable def restoreKernel (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (K : Matrix (n ⊕ m) (n ⊕ m) F) : Matrix m m F :=
  rowsV0 N P * K * colsU0 N Q0

variable (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F) (H : Matrix m m F)

theorem restoreKernel_apply (K : Matrix (n ⊕ m) (n ⊕ m) F) (x y : m) :
    restoreKernel N Q0 P K x y =
      (rowsV0 N P x) ⬝ᵥ (K *ᵥ (fun a => colsU0 N Q0 a y)) := by
  unfold restoreKernel
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem inv_fromBlocks_channels (hN : IsUnit N.det) (hS : IsUnit (schurC N Q0 P H).det) :
    (fromBlocks N Q0 P H)⁻¹ =
      colsU0 N Q0 * (schurC N Q0 P H)⁻¹ * rowsV0 N P + nativeInv N := by
  have hNi : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hN
  have hSi : schurC N Q0 P H * (schurC N Q0 P H)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  set S := schurC N Q0 P H with hSdef
  have hH : H = S + P * N⁻¹ * Q0 := by rw [hSdef, schurC]; abel
  have L1 : ∀ Y : Matrix n m F, N * (N⁻¹ * Y) = Y :=
    fun Y => by rw [← Matrix.mul_assoc, hNi, Matrix.one_mul]
  have L2 : ∀ Y : Matrix m n F, S * (S⁻¹ * Y) = Y :=
    fun Y => by rw [← Matrix.mul_assoc, hSi, Matrix.one_mul]
  have L2' : ∀ Y : Matrix m m F, S * (S⁻¹ * Y) = Y :=
    fun Y => by rw [← Matrix.mul_assoc, hSi, Matrix.one_mul]
  have L1' : ∀ Y : Matrix n n F, N * (N⁻¹ * Y) = Y :=
    fun Y => by rw [← Matrix.mul_assoc, hNi, Matrix.one_mul]
  have hX : colsU0 N Q0 * S⁻¹ * rowsV0 N P + nativeInv N =
      fromBlocks (N⁻¹ + N⁻¹ * Q0 * S⁻¹ * P * N⁻¹) (-(N⁻¹ * Q0 * S⁻¹)) (-(S⁻¹ * P * N⁻¹)) S⁻¹ := by
    unfold colsU0 rowsV0 nativeInv
    rw [fromRows_mul, fromRows_mul_fromCols, fromBlocks_add]
    congr 1 <;> simp [Matrix.mul_assoc] <;> abel
  apply Matrix.inv_eq_right_inv
  rw [hX, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, L1, L1', hNi, Matrix.one_mul]
    abel
  · simp only [Matrix.mul_neg, Matrix.mul_assoc, L1, Matrix.one_mul]
    abel
  · rw [hH]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc, L2, L2', hSi,
      Matrix.one_mul]
    abel
  · rw [hH]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc, L2, L2', hSi,
      Matrix.mul_one, Matrix.one_mul]
    abel

/-- **The four channels.** -/
theorem four_channels (hN : IsUnit N.det) (hS : IsUnit (schurC N Q0 P H).det)
    (K : Matrix (n ⊕ m) (n ⊕ m) F) :
    (fromBlocks N Q0 P H)⁻¹ * K * (fromBlocks N Q0 P H)⁻¹ =
      colsU0 N Q0 * (schurC N Q0 P H)⁻¹ * restoreKernel N Q0 P K * (schurC N Q0 P H)⁻¹ *
          rowsV0 N P +
        (nativeInv N * K * colsU0 N Q0 * (schurC N Q0 P H)⁻¹ * rowsV0 N P +
          colsU0 N Q0 * (schurC N Q0 P H)⁻¹ * rowsV0 N P * K * nativeInv N) +
        nativeInv N * K * nativeInv N := by
  rw [inv_fromBlocks_channels N Q0 P H hN hS]
  unfold restoreKernel
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The inverse of a diagonal matrix with nonzero entries is the diagonal of the inverses. -/
theorem diagonal_inv_of_ne (d : n → F) (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

end channels

end SkewRibbonRecognition
