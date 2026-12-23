/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPairSum.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsReflect

/-!
# A first-row matrix with a first-row adjoint is a multiple of `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`): "Any included head whose reflection is included differs from its
reference by a multiple of `E_0`, by the two axes.  The paired sum at every internal index similarly
differs from `A + B` by a multiple of `E_0`: compare its positive rows with the initial sum and apply
the same comparison at the reflected index."

`firstRow_adj_E0`: if `e_0 ⊗ φ` and its adjoint are both supported on the first row, then
`e_0 ⊗ φ = c E_0` (the adjoint of `e_0 ⊗ φ` is `G⁻¹ φ ⊗ ρ`, supported on the first row only when
`G⁻¹ φ` is a multiple of `e_0`, i.e. `φ` is a multiple of `ρ`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem e0_vecMul_gram (W : K⟦X⟧) : e0 w ᵥ* gram w W = rhoRow w W := by
  funext j
  have : e0 w ᵥ* gram w W = (gram w W) 0 := by
    rw [e0]; exact Matrix.single_one_vecMul _ _
  rw [this]
  simp only [gram, rhoRow, Matrix.of_apply, Fin.val_zero, zero_add]
  split_ifs with h
  · rfl
  · exact absurd j.2 (by omega)

/-- **The two axes.** -/
theorem firstRow_adj_E0 {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (φ ψ : Fin (w + 1) → K)
    (h : adj (gram w W) (Matrix.vecMulVec (e0 w) φ) = Matrix.vecMulVec (e0 w) ψ) :
    ∃ c : K, Matrix.vecMulVec (e0 w) φ = c • E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set G := gram w W with hG
  -- the adjoint is `(G⁻¹ φ) ⊗ ρ`
  have hadj : adj G (Matrix.vecMulVec (e0 w) φ) = Matrix.vecMulVec (G⁻¹ *ᵥ φ) (rhoRow w W) := by
    unfold adj
    rw [Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [e0_vecMul_gram]
  rw [hadj] at h
  have hρw : rhoRow w W (Fin.last w) = constantCoeff W := by
    simp [rhoRow]
  have hv : ∀ i : Fin (w + 1), i ≠ 0 → (G⁻¹ *ᵥ φ) i = 0 := by
    intro i hi
    have := congrFun (congrFun h i) (Fin.last w)
    simp only [Matrix.vecMulVec_apply, hρw, e0, Pi.single_apply, if_neg hi, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right hW
  set c := (G⁻¹ *ᵥ φ) 0 with hc
  have hvec : G⁻¹ *ᵥ φ = c • e0 w := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [hc, e0]
    · rw [hv i hi]; simp [e0, Pi.single_apply, hi]
  have hφ : φ = c • (G *ᵥ e0 w) := by
    have : φ = G *ᵥ (G⁻¹ *ᵥ φ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
    rw [this, hvec, Matrix.mulVec_smul]
  refine ⟨c, ?_⟩
  rw [hφ, hG, gram_mulVec_e0]
  ext i j
  simp [E0, Matrix.vecMulVec_apply]
  ring


/-- **The paired sum differs from `A + A^*` by a multiple of `E_0`.**  `S` and its adjoint `S'` (the
paired sum at the reflected index) differ from the self-adjoint `A + A^*` in the first row only. -/
theorem pairSum_E0 {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A S S' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (φ ψ : Fin (w + 1) → K)
    (hS : S = A + adj (gram w W) A + Matrix.vecMulVec (e0 w) φ)
    (hS' : S' = A + adj (gram w W) A + Matrix.vecMulVec (e0 w) ψ)
    (hdual : S' = adj (gram w W) S) :
    ∃ μ : K, S = A + adj (gram w W) A + μ • E0 w W := by
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hT : adj (gram w W) (A + adj (gram w W) A) = A + adj (gram w W) A := by
    rw [adj_add, adj_adj hGu hsym]; exact add_comm _ _
  have h : adj (gram w W) (Matrix.vecMulVec (e0 w) φ) = Matrix.vecMulVec (e0 w) ψ := by
    have h1 : S' = adj (gram w W) (A + adj (gram w W) A) +
        adj (gram w W) (Matrix.vecMulVec (e0 w) φ) := by
      rw [hdual, hS, adj_add]
    rw [hT, hS'] at h1
    exact (add_left_cancel h1).symm
  obtain ⟨c, hc⟩ := firstRow_adj_E0 hW φ ψ h
  exact ⟨c, by rw [hS, hc]⟩

end SkewRestorationClock.Operators
