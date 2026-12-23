-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MatrixPowersCoverProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MatrixPowersCoverProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MatrixPowersCoverProfile.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MatrixPowersPositivity
import SkewRibbonRecognition.Cofaces.CofaceBlocks

/-!
# The cover of `ph:matrix-powers` for the profile of a connected diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the beta lists of a
profile satisfy the interlacing used by `matrixPowersCover_of_interlacing`.

* `matrixPowersCover_profile`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem matrixPowersCover_profile {k : ℕ} (P : Profile k) :
    MatrixPowersCover (P.xi 0).toNat
      ((Finset.Ioo 0 (P.xi 0).toNat).filter fun m => ∀ i, (P.xi i).toNat ≠ m)
      ((Finset.univ.image fun j : Fin k => (P.zeta j.castSucc).toNat).filter
        fun m => 0 < m ∧ m < (P.xi 0).toNat) := by
  have := matrixPowersCover_of_interlacing k (fun i => (P.xi i).toNat)
    (fun j => (P.zeta j.castSucc).toNat)
    (fun j => by
      have h := P.xi_strictAnti (Fin.succ_pos j)
      have h0 := P.xi_pos j.succ
      omega)
    (fun j => by
      have h := P.zeta_le_xi_succ j
      have h0 := P.xi_pos j.succ
      omega)
    (fun j => by
      have h := P.zeta_strictAnti (Fin.castSucc_lt_last j)
      rw [Profile.zeta_last] at h
      omega)
  exact this

/-- **No row below the span means a single row.**  If no integer strictly between `0` and
`M = ξ_0` is a row beta value of the profile `P`, the profile has no proper row, that is `k = 0`:
the diagram is a single row. -/
theorem profile_single_row_of_no_row {k : ℕ} (P : Profile k)
    (h : ∀ m : ℤ, 0 < m → m < P.xi 0 → ∀ i, P.xi i ≠ m) : k = 0 := by
  by_contra hk
  have h1 : (0 : Fin (k + 1)) < (1 : Fin (k + 1)) := by
    rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_one']
    rcases k with _ | k
    · exact absurd rfl hk
    · simp
  have := P.xi_strictAnti h1
  exact h (P.xi 1) (P.xi_pos 1) this 1 rfl

end SkewRibbonRecognition
