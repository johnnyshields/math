-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkSolveCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedNormalization

/-!
# The one-period mark solve as a ratio of cofactors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`), the full one-period mark solve
`g_t = Γ / A_{s,0}(W)`, `Γ = A_{s,t}(W)`, at the level of lists.

For strictly decreasing rows `ρ` and columns `κ` of length `m + 2` with `κ` ending in `0`, a row
index `p` and a column index `k` below the last, the right coframe coordinate of the board with
rows `ρ` minus `p` and columns `κ` minus `0` is the quotient of the signed cofactors
`A_{ρ_p, κ_k} / A_{ρ_p, 0}` of the full Jacobi-Trudi matrix (`cofaceG_low_eq_adj`).  This is
Cramer's rule: the cofactors along the row `p` are the null vector of the matrix with that row
deleted.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

variable {m : ℕ}

/-- The entry of the adjugate of the full matrix, as a signed minor with the row `p` and the
column `k` removed. -/
theorem adjugate_jtF_entry (ρ κ : Fin (m + 1) → ℤ) (p k : Fin (m + 1)) :
    adjugate (jtF ρ κ) k p = (-1) ^ (p.val + k.val) *
      (jtF (fun i => ρ (p.succAbove i)) (fun j => κ (k.succAbove j))).det := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  rfl

/-- **`G_k` of the low board as a ratio of cofactors.** -/
theorem cofaceG_low_eq_adj (ρ κ : Fin (m + 2) → ℤ) (hκ : κ (Fin.last (m + 1)) = 0)
    (p : Fin (m + 2)) (k : Fin (m + 1))
    (hD : (jtF (fun i => ρ (p.succAbove i)) (fun j => κ j.castSucc)).det ≠ 0) :
    -(-1 : FractionRing Lambda) ^ (m - k.val) *
        (jtF (fun i => ρ (p.succAbove i)) (dropAppendZero (fun j => κ j.castSucc) k)).det /
      (jtF (fun i => ρ (p.succAbove i)) (fun j => κ j.castSucc)).det =
    adjugate (jtF ρ κ) k.castSucc p / adjugate (jtF ρ κ) (Fin.last (m + 1)) p := by
  have hdrop : dropAppendZero (fun j => κ j.castSucc) k = fun j => κ (k.castSucc.succAbove j) := by
    funext j
    unfold dropAppendZero
    by_cases hj : j.val < m
    · rw [dite_eq_left hj]
      change κ _ = κ _
      congr 1
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp_all
    · rw [dite_eq_right hj, ← hκ]
      congr 1
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
      have := j.isLt
      have := k.isLt
      split_ifs <;> simp_all <;> omega
  have hlast : (fun j : Fin (m + 1) => κ ((Fin.last (m + 1)).succAbove j)) =
      fun j => κ j.castSucc := by
    funext j; rw [Fin.succAbove_last]
  rw [adjugate_jtF_entry, adjugate_jtF_entry, hlast, ← hdrop]
  obtain ⟨d, hd⟩ : ∃ d, m = k.val + d := ⟨m - k.val, by have := k.isLt; omega⟩
  have h2 : ((-1 : FractionRing Lambda) ^ d) * (-1) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hsign : (-1 : FractionRing Lambda) ^ (p.val + k.val) =
      (-(-1) ^ (m - k.val)) * (-1) ^ (p.val + (Fin.last (m + 1)).val) := by
    have e1 : m - k.val = d := by omega
    have e2 : (-1 : FractionRing Lambda) ^ (p.val + (Fin.last (m + 1)).val) =
        (-1) ^ p.val * ((-1) ^ k.val * (-1) ^ d) * (-1) := by
      have hm : (-1 : FractionRing Lambda) ^ m = (-1) ^ k.val * (-1) ^ d := by
        rw [← pow_add, ← hd]
      rw [Fin.val_last, pow_add, pow_add, hm, pow_one]
      ring
    rw [e1, e2, pow_add]
    linear_combination (-((-1 : FractionRing Lambda) ^ p.val * (-1) ^ k.val)) * h2
  rw [Fin.val_castSucc, hsign]
  have hD' : ((-1 : FractionRing Lambda) ^ (p.val + (Fin.last (m + 1)).val)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp

end SkewRibbonRecognition
