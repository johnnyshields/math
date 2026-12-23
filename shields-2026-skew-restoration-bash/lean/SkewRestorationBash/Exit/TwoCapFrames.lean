/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoCapSquare
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFrames

/-!
# The two-cap family is the band of the calibrated pin frames

For a balanced pair of bit allocations, the interior bands of the mate in the two directions are the
members `Z_σ + X_j^σ - ε_j U` of the family `capB`, with `Z_σ` the zero reference of the calibrated
frame of the direction, `ε_j` the common bit, `U = χ⁻¹ e₀ ρ`, and `X^+ = -X^-`.  The end caps are the
rank-one corrections `A_σ = e₀ (e₀ᵀ Z_σ)` and `C_σ = (Z_σ e_w) ρ`.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section Frames

variable {L : Type*} [Field L] {w : ℕ}

/-- The extended `X`: signed by the direction at interior pins and zero at the two ends. -/
noncomputable def frameX (M : ℕ) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (σ : Bool)
    (j : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  if 0 < j ∧ j < M then (if σ then -X j else X j) else 0

/-- The common bit, zero at the two ends. -/
noncomputable def frameEps (M : ℕ) (b : Bool → ℕ → Bool) (j : ℕ) : CohField :=
  if 0 < j ∧ j < M then eloopBit (b false j) else 0

/-- The row of a zero reference at the seat `0`, as the rank-one cap `A_σ = e₀ (e₀ᵀ Z)`. -/
noncomputable def capA (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  Matrix.vecMulVec (Pi.single 0 1) (fun j => Z 0 j)

/-- The last column of a zero reference, as the rank-one cap `C_σ = (Z e_w) ρ`. -/
noncomputable def capC (ρ : Fin (w + 1) → CohField)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  Matrix.vecMulVec (Z.mulVec (Pi.single (Fin.last w) 1)) ρ

/-- **The family is the band.**  Under balanced bits, the interior bands of the mate in the two
directions are the interior members of the two-cap family built from the calibrated frames. -/
theorem band_eq_capB_of_frames {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hNF : span F = N + 1)
    (hNH : span H = N + 1) (e : L[X] →+* CohField) (α : L)
    (ρ : Fin (w + 1) → CohField) (R : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (b bF : Bool → ℕ → Bool) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hfr : OrdinaryCalibratedPinFrames (M := M) (p := p) hF hH hNF hNH e α ρ R b bF X)
    (hbal : ∀ k, 0 < k → k < M → b true k = b false k) :
    ∃ Z : Bool → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField,
      ∀ σ k, 0 < k → k < M →
        oneTailBand (oneTailOriginalRead H hH hNH σ) p w k =
          capB M Z (frameX M X) (frameEps M b)
            ((e (Polynomial.X - C α))⁻¹ • Matrix.vecMulVec (Pi.single 0 1) ρ)
            (fun σ => capA (Z σ)) (fun σ => capC ρ (Z σ)) σ k := by
  obtain ⟨A, AF, -, -, hD, -⟩ := hfr
  refine ⟨fun σ => (A σ).zero, fun σ k hk hkM => ?_⟩
  rw [hD σ k hk hkM]
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ M := by omega
  simp only [capB, h0, h1, if_false, frameX, frameEps, hk, hkM, and_self, if_true]
  have hb : eloopBit (b σ k) = eloopBit (b false k) := by
    cases σ
    · rfl
    · rw [hbal k hk hkM]
  rw [hb]
  cases σ <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

end Frames

end SkewRestorationBash
