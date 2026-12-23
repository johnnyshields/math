-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SpliceFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SpliceFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SpliceFlags.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import SkewRibbonRecognition.Comparison.SpliceDet
import SkewRibbonRecognition.Comparison.Currents

/-!
# The flag lists of the two-copy splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`), the flag formulas
`X_F = (Q + X) ∪ (X \ {S})`, `Y_F = (Q + (Y \ {0})) ∪ Y` and `s_F = ∑ ℓ_x R_y h_{Q+x-y}`.

For a profile `P` with beta lists `ξ`, `ζ` and `Q ∈ ℤ`, `flagRow P Q` and `flagCol P Q` are these
lists in the order top block (`Q + ξ`) then bottom block (`ξ` without its first entry), and left
block (`Q + ζ` without its last entry) then right block (`ζ`).  When `ξ_{k+1} - ζ_j < Q` for all
`k, j` below the last (the rectangular shape), the Jacobi--Trudi matrix of these lists is
`spliceMatrix A K` of `SpliceDet`, so its determinant is the global scalar `𝒢_Q`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Matrix

variable {n : ℕ}

/-- The row list `X_F` of the two-copy splice, top block first. -/
def flagRow (P : Profile n) (Q : ℤ) (a : Fin (n + 1 + n)) : ℤ :=
  if h : a.val < n + 1 then Q + P.xi ⟨a.val, h⟩ else P.xi ⟨a.val - n, by omega⟩

/-- The column list `Y_F` of the two-copy splice, left block first. -/
def flagCol (P : Profile n) (Q : ℤ) (b : Fin (n + 1 + n)) : ℤ :=
  if h : b.val < n then Q + P.zeta ⟨b.val, by omega⟩ else P.zeta ⟨b.val - n, by omega⟩

/-- The Jacobi--Trudi matrix of the flag lists `X_F`, `Y_F`. -/
noncomputable def flagMatrix (P : Profile n) (Q : ℤ) : Matrix (Fin (n + 1 + n)) (Fin (n + 1 + n)) Lambda :=
  Matrix.of fun a b => hh (flagRow P Q a - flagCol P Q b)

theorem symm_row (m : ℕ) (i : Fin ((m + 1) + (m + 1))) :
    (finSumFinEquiv : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin ((m + 1) + (m + 1))).symm i
      = if h : i.val < m + 1 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - (m + 1), by omega⟩ := by
  split_ifs with h
  · rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [finSumFinEquiv_apply_left])
  · rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [finSumFinEquiv_apply_right]; omega)

theorem val_succAbove_row (m : ℕ) (a : Fin (m + 1 + m)) :
    (((⟨m + 1, by omega⟩ : Fin ((m + 1) + (m + 1))).succAbove a : Fin _) : ℕ)
      = if a.val < m + 1 then a.val else a.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

theorem val_succAbove_col (m : ℕ) (b : Fin (m + 1 + m)) :
    (((⟨m, by omega⟩ : Fin ((m + 1) + (m + 1))).succAbove b : Fin _) : ℕ)
      = if b.val < m then b.val else b.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

/-- The Jacobi--Trudi matrix of the flag lists is the splice matrix of `A = JT(ξ, ζ)` and
`K = (h_{Q + ξ_i - ζ_j})`, under the rectangular-shape condition `ξ_{k+1} - ζ_j < Q`. -/
theorem flagMatrix_eq_spliceMatrix (P : Profile n) (Q : ℤ)
    (hshape : ∀ k j : Fin n, P.xi k.succ - P.zeta j.castSucc < Q) :
    flagMatrix P Q = spliceMatrix (jtMatrix P 0) (jtMatrix P Q) := by
  refine Matrix.ext fun a b => ?_
  unfold flagMatrix spliceMatrix spliceBig
  simp only [of_apply, submatrix_apply, reindex_apply, symm_row, val_succAbove_row,
    val_succAbove_col, flagRow, flagCol]
  split_ifs <;> try omega
  · rename_i ha hb
    rw [dif_pos (by omega)]
    simp [fromBlocks_apply₁₁, jtMatrix]
  · rename_i ha hb
    rw [dif_neg (by omega)]
    have e : (⟨b.val + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = ⟨b.val - n, by omega⟩ :=
      Fin.ext (by simp)
    simp [fromBlocks_apply₁₂, jtMatrix, e]
  · rename_i ha hb ha2
    rw [dif_pos (by omega)]
    have e : (⟨a.val - n - 1, by omega⟩ : Fin n).succ = ⟨a.val - n, by omega⟩ :=
      Fin.ext (by simp; omega)
    have e2 : (⟨b.val, hb⟩ : Fin n).castSucc = ⟨b.val, by omega⟩ := Fin.ext (by simp)
    have := hshape ⟨a.val - n - 1, by omega⟩ ⟨b.val, hb⟩
    rw [e, e2] at this
    have e3 : (⟨a.val + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = ⟨a.val - n, by omega⟩ :=
      Fin.ext (by simp)
    simp [fromBlocks_apply₂₁, e3]
    rw [hh_of_neg (by omega)]
  · rename_i ha hb ha2
    rw [dif_neg (by omega)]
    have e3 : (⟨a.val + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = ⟨a.val - n, by omega⟩ :=
      Fin.ext (by simp)
    have e : (⟨b.val + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = ⟨b.val - n, by omega⟩ :=
      Fin.ext (by simp)
    simp [fromBlocks_apply₂₂, jtMatrix, e3, e]

/-- The skew Schur function of a profile is nonzero. -/
theorem schur_ne_zero (P : Profile n) : P.schur ≠ 0 :=
  (irreducible_schur n P).ne_zero

/-- **`ph:rectangular-splice`, flag form.**  Under the rectangular shape, the Jacobi--Trudi
determinant of the flag lists `X_F`, `Y_F` is the global scalar `𝒢_Q`, i.e.
`∑ ℓ_x R_y h_{Q+x-y}` with `ℓ_x = cof_{x,0} A` and `R_y = cof_{S,y} A`. -/
theorem det_flagMatrix (P : Profile n) (Q : ℤ)
    (hshape : ∀ k j : Fin n, P.xi k.succ - P.zeta j.castSucc < Q) :
    (flagMatrix P Q).det = globalScalar P Q := by
  rw [flagMatrix_eq_spliceMatrix P Q hshape,
    det_spliceMatrix _ _ (by rw [det_jtMatrix_zero]; exact schur_ne_zero P)]
  rfl

/-- The global scalar as the double sum `∑_{x,y} ℓ_x h_{Q+x-y} R_y`, with `ℓ_x` the adjugate entry
`(adj A)_{ζ=0, x}` (the cofactor of the entry `(x, 0)`) and `R_y` the adjugate entry
`(adj A)_{y, ξ=S}` (the cofactor of the entry `(S, y)`). -/
theorem globalScalar_eq_sum (P : Profile n) (Q : ℤ) :
    globalScalar P Q = ∑ i, ∑ j, adjugate (jtMatrix P 0) (Fin.last n) i * jtMatrix P Q i j
      * adjugate (jtMatrix P 0) j 0 := by
  unfold globalScalar
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

end SkewRibbonRecognition.Comparison
