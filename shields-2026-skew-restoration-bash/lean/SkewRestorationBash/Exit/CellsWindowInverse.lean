/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsGridLabel
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowBlock

/-!
# The diagonal block of the whole inverse

Across two square cuts, the entries of the embedded negative inverse of the whole board
between the flags of the window are minus those of the inverse of the window's own board.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField letterOf)

/-- The window block of the embedded negative inverse is minus the inverse of the window board. -/
theorem cells_window_inverse_block {n N : ℕ} (rows cols : Fin n ↪ Fin (N + 1))
    (ρ γ : Fin n → ℕ) (hr : ∀ i, (rows i).val = ρ i) (hc : ∀ i, (cols i).val = γ i)
    (B : Matrix (Fin n) (Fin n) CohField)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (L₁ L₂ : ℕ) (h₁ : HasSquareCutBefore ρ γ L₁) (h₂ : HasSquareCutBefore ρ γ L₂)
    (j i : CutWindow ρ L₁ L₂) :
    embeddedNegativeInverse rows cols B (cols j.1.1) (rows i.1.1) =
      -((cutRawMatrix (letterOf physicalLetters) (fun k : CutWindow ρ L₁ L₂ => ρ k.1.1)
        (fun k : CutWindow ρ L₁ L₂ => γ k.1.1))⁻¹ j i) := by
  have hA : (physicalRawMatrix (N + 1)).submatrix rows cols =
      cutRawMatrix (letterOf physicalLetters) ρ γ := by
    ext a b
    simp only [Matrix.submatrix_apply, physical_raw_matrix_apply, cutRawMatrix, hr, hc]
  rw [hA] at hAB hBA
  have hneg : ∀ s : ℤ, s < 0 → letterOf physicalLetters s = 0 := by
    intro s hs
    simp [letterOf, hs]
  have hunit : IsUnit (cutRawMatrix (letterOf physicalLetters) ρ γ) :=
    ⟨⟨_, B, hAB, hBA⟩, rfl⟩
  have hBinv : (cutRawMatrix (letterOf physicalLetters) ρ γ)⁻¹ = B :=
    Matrix.inv_eq_right_inv hAB
  rw [embedded_inverse_apply_embed, ← (inverse_window_block (letterOf physicalLetters) hneg ρ γ
    L₁ L₂ h₁ h₂ hunit).2 j i, hBinv]

end SkewRestorationBash
