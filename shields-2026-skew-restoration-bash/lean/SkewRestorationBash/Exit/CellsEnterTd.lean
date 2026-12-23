/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterExact
import SkewRestorationBash.Exit.CellsRiccatiTd

/-!
# The entering equation on the tangent `t_d = e_d - ρ_d e_w`

The entering equation is linear in the raw index `a` through the stride shift and the two connection
columns.  Taking it at `a = d` and `a = w` and forming `E_d - ρ_d E_w` gives the equation with the
shift `T_d - ρ_d T_w` and the connection columns of the tangent.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

theorem connMat_smul {w : ℕ} (c : CohField) (u : Fin (w + 1) → CohField) :
    connMat (c • u) = c • connMat u := by
  ext i j
  simp only [connMat, Shields.toeplitzLower_apply, Matrix.smul_apply, columnCoefficients]
  split_ifs <;> simp

theorem enter_comb_algebra {w : ℕ} (X DB M1 M2 Td Tw : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (v δ ρ : Fin (w + 1) → CohField) (d : ℕ) (hd : d < w + 1)
    (hEd : X *ᵥ (Td *ᵥ δ) + DB *ᵥ (connMat (fun j => M1 j ⟨d, hd⟩) *ᵥ v) +
        X *ᵥ (connMat (fun j => M2 j ⟨d, hd⟩) *ᵥ v) +
        (2 : CohField) • (X *ᵥ (connMat (fun j => M1 j ⟨d, hd⟩) *ᵥ v)) -
        connMat (fun j => M1 j ⟨d, hd⟩) *ᵥ δ = 0)
    (hEw : X *ᵥ (Tw *ᵥ δ) + DB *ᵥ (connMat (fun j => M1 j (Fin.last w)) *ᵥ v) +
        X *ᵥ (connMat (fun j => M2 j (Fin.last w)) *ᵥ v) +
        (2 : CohField) • (X *ᵥ (connMat (fun j => M1 j (Fin.last w)) *ᵥ v)) -
        connMat (fun j => M1 j (Fin.last w)) *ᵥ δ = 0) :
    X *ᵥ ((Td - ρ ⟨d, hd⟩ • Tw) *ᵥ δ) + DB *ᵥ (connMat (M1 *ᵥ tdVec w d hd ρ) *ᵥ v) +
      X *ᵥ (connMat (M2 *ᵥ tdVec w d hd ρ) *ᵥ v) +
      (2 : CohField) • (X *ᵥ (connMat (M1 *ᵥ tdVec w d hd ρ) *ᵥ v)) -
      connMat (M1 *ᵥ tdVec w d hd ρ) *ᵥ δ = 0 := by
  have hcol (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
      M *ᵥ tdVec w d hd ρ = (fun j => M j ⟨d, hd⟩) - ρ ⟨d, hd⟩ • (fun j => M j (Fin.last w)) := by
    funext j
    simp only [tdVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      Matrix.mulVec_single_one, smul_eq_mul]
    rfl
  rw [hcol M1, hcol M2, connMat_sub, connMat_sub, connMat_smul, connMat_smul]
  have := congrArg₂ (fun a b => a - ρ ⟨d, hd⟩ • b) hEd hEw
  simp only [smul_zero, sub_zero] at this
  rw [← this]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_sub, smul_add, smul_comm (ρ ⟨d, hd⟩) (2 : CohField)]
  abel

end SkewRestorationBash
