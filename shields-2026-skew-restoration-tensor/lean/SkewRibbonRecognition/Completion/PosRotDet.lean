-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRotDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRotDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRotDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyPsi

/-!
# The Schur complement matrix and its adjugate in the alphabet `Φ_0 φ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": the Schur complement of the native block over the ports is
`Z_{xy} = Φ_0 φ_{x-y}`, the matrix `Φ_0 · ψ(JT(X_V, Y_V))`.  Its determinant is
`Φ_0^{m} ψ(s_V)` and its adjugate entries are `Φ_0^{m-1} ψ(adj JT(X_V, Y_V))`
(`posZmat_det`, `posZmat_adjugate`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section det

variable {F : Type} [Field F] [Algebra ℚ F] {n : ℕ}

/-- `Φ_0 · ψ(JT(P))`: the Schur-complement matrix of a profile in the alphabet `Φ_0 φ`. -/
noncomputable def posZmat (Φ : ℕ → F) (Φ0 : F) (P : Profile n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Φ0 • (psiOf Φ).toRingHom.mapMatrix (Comparison.jtMatrix P 0)

theorem posZmat_det (Φ : ℕ → F) (Φ0 : F) (P : Profile n) :
    (posZmat Φ Φ0 P).det = Φ0 ^ (n + 1) * psiOf Φ P.schur := by
  unfold posZmat
  rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, Comparison.det_jtMatrix_zero]
  rfl

theorem posZmat_adjugate (Φ : ℕ → F) (Φ0 : F) (P : Profile n) (i j : Fin (n + 1)) :
    Matrix.adjugate (posZmat Φ Φ0 P) i j =
      Φ0 ^ n * psiOf Φ (Matrix.adjugate (Comparison.jtMatrix P 0) i j) := by
  unfold posZmat
  rw [Matrix.adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel]
  have hm := RingHom.map_adjugate (psiOf Φ).toRingHom (Comparison.jtMatrix P 0)
  have := congrFun (congrFun hm i) j
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact this.symm

/-- The entries of `posZmat` are `Φ_0 Hl Φ (ξ_i - ζ_j)`. -/
theorem posZmat_apply (Φ : ℕ → F) (hΦ : Φ 0 = 1) (Φ0 : F) (P : Profile n) (i j : Fin (n + 1)) :
    posZmat Φ Φ0 P i j = Φ0 * Hl Φ (P.xi i - P.zeta j) := by
  unfold posZmat
  simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  change psiOf Φ (hh (0 + P.xi i - P.zeta j)) = _
  rw [zero_add, psi_hh Φ hΦ]

end det

end SkewRibbonRecognition
