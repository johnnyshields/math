-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineRowProofsIdent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineRowProofsIdent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineRowProofsIdent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRowProofsCol

/-!
# The companion identity as a determinant expansion

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`), `rt:line-companion`.

For a profile `P` with beta lists `ξ`, `ζ`, an integer `Q` and a width `w ≥ 0` with
`ξ_0 = Q + w`, `ξ_i < Q` for `i ≠ 0`, `ζ_j > w` for `j` below the last, the Jacobi--Trudi matrix of
the lists `(Q + ξ) ∪ ξ` and `(Q + ζ) ∪ ζ` is the block matrix `[[A, K_Q], [L, A]]` where the lower
left block has the single nonzero entry `h_w` at the row of `ξ_0` and the column of the last `ζ`.
Its determinant is `det A ^ 2 - h_w · det (spliceMatrix A K_Q)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {n : ℕ}

/-- The row list `(Q + ξ) ∪ ξ`, top block first. -/
def rowC (P : Profile n) (Q : ℤ) (a : Fin ((n + 1) + (n + 1))) : ℤ :=
  if h : a.val < n + 1 then Q + P.xi ⟨a.val, h⟩ else P.xi ⟨a.val - (n + 1), by omega⟩

/-- The column list `(Q + ζ) ∪ ζ`, left block first. -/
def colC (P : Profile n) (Q : ℤ) (b : Fin ((n + 1) + (n + 1))) : ℤ :=
  if h : b.val < n + 1 then Q + P.zeta ⟨b.val, h⟩ else P.zeta ⟨b.val - (n + 1), by omega⟩

/-- The Jacobi--Trudi matrix of the lists `rowC`, `colC`. -/
noncomputable def colMatrix (P : Profile n) (Q : ℤ) :
    Matrix (Fin ((n + 1) + (n + 1))) (Fin ((n + 1) + (n + 1))) Lambda :=
  Matrix.of fun a b => hh (rowC P Q a - colC P Q b)

theorem spliceBig_apply (A K : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda)
    (a b : Fin ((n + 1) + (n + 1))) :
    spliceBig A K a b =
      if ha : a.val < n + 1 then
        (if hb : b.val < n + 1 then A ⟨a.val, ha⟩ ⟨b.val, hb⟩
          else K ⟨a.val, ha⟩ ⟨b.val - (n + 1), by omega⟩)
      else (if b.val < n + 1 then 0 else A ⟨a.val - (n + 1), by omega⟩ ⟨b.val - (n + 1), by omega⟩)
      := by
  unfold spliceBig
  simp only [reindex_apply, submatrix_apply, symm_row]
  split_ifs <;> simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂]

theorem zeta_nonneg_ident (P : Profile n) (j : Fin (n + 1)) : 0 ≤ P.zeta j := by
  have := P.zeta_strictAnti.antitone (Fin.le_last j)
  rw [P.zeta_last] at this
  exact this

/-- **The determinant of the column companion's matrix.** -/
theorem det_colMatrix (P : Profile n) (Q w : ℤ) (hS : P.xi 0 = Q + w)
    (hxQ : ∀ i : Fin (n + 1), i ≠ 0 → P.xi i < Q)
    (hzw : ∀ j : Fin (n + 1), j ≠ Fin.last n → w < P.zeta j) :
    (colMatrix P Q).det = (Comparison.jtMatrix P 0).det * (Comparison.jtMatrix P 0).det
      - hh w * (spliceMatrix (Comparison.jtMatrix P 0) (Comparison.jtMatrix P Q)).det := by
  set A := Comparison.jtMatrix P 0 with hA
  set K := Comparison.jtMatrix P Q with hK
  have hM : colMatrix P Q = updateRow (spliceBig A K) ⟨n + 1, by omega⟩
      (spliceBig A K ⟨n + 1, by omega⟩ + Pi.single ⟨n, by omega⟩ (hh w)) := by
    refine Matrix.ext fun a b => ?_
    unfold colMatrix
    rw [Matrix.of_apply]
    by_cases hra : a = ⟨n + 1, by omega⟩
    · subst hra
      rw [updateRow_self]
      simp only [Pi.add_apply]
      rw [spliceBig_apply, dif_neg (lt_irrefl _)]
      have e0 : (⟨n + 1, by omega⟩ : Fin ((n + 1) + (n + 1))).val - (n + 1) = 0 := by simp
      by_cases hb : b.val < n + 1
      · rw [if_pos hb, zero_add]
        have hrow : rowC P Q ⟨n + 1, by omega⟩ = P.xi 0 := by
          unfold rowC; rw [dif_neg (lt_irrefl _)]; congr 1; exact Fin.ext (by simp)
        have hcol : colC P Q b = Q + P.zeta ⟨b.val, hb⟩ := by unfold colC; rw [dif_pos hb]
        rw [hrow, hcol]
        by_cases hbn : b.val = n
        · have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
          have h1 : (⟨b.val, hb⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hbn
          have hsg : (Pi.single (⟨n, by omega⟩ : Fin ((n + 1) + (n + 1))) (hh w) :
              Fin ((n + 1) + (n + 1)) → Lambda) b = hh w := by
            rw [Pi.single_apply, if_pos hbe]
          rw [hsg, h1, P.zeta_last, hS]
          congr 1; ring
        · have hne : b ≠ ⟨n, by omega⟩ := fun h => hbn (by rw [h])
          rw [Pi.single_eq_of_ne hne]
          have hj : (⟨b.val, hb⟩ : Fin (n + 1)) ≠ Fin.last n := by
            intro h; apply hbn; have := congrArg Fin.val h; simpa using this
          have := hzw _ hj
          rw [hS]
          apply hh_of_neg
          omega
      · rw [if_neg hb]
        have hne : b ≠ ⟨n, by omega⟩ := fun h => hb (by rw [h]; exact Nat.lt_succ_self n)
        rw [Pi.single_eq_of_ne hne, add_zero]
        have hrow : rowC P Q ⟨n + 1, by omega⟩ = P.xi 0 := by
          unfold rowC; rw [dif_neg (lt_irrefl _)]; congr 1; exact Fin.ext (by simp)
        have hcol : colC P Q b = P.zeta ⟨b.val - (n + 1), by omega⟩ := by
          unfold colC; rw [dif_neg hb]
        rw [hrow, hcol]
        have e1 : (⟨n + 1 - (n + 1), by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
        simp only [e1, hA, Comparison.jtMatrix, Matrix.of_apply, zero_add]
    · rw [updateRow_ne hra]
      rw [spliceBig_apply]
      simp only [rowC, colC, hA, hK, Comparison.jtMatrix, Matrix.of_apply]
      by_cases ha : a.val < n + 1
      · by_cases hb : b.val < n + 1
        · simp only [ha, hb, dite_true]
          congr 1; ring
        · simp only [ha, hb, dite_true, dite_false]
      · have hapos : a.val ≠ n + 1 := fun h => hra (Fin.ext h)
        by_cases hb : b.val < n + 1
        · simp only [ha, hb, dite_true, dite_false]
          apply hh_of_neg
          have h1 := hxQ ⟨a.val - (n + 1), by omega⟩ (by
            intro h; apply hapos; have := congrArg Fin.val h; simp at this; omega)
          have h2 := zeta_nonneg_ident P ⟨b.val, hb⟩
          omega
        · simp only [ha, hb, dite_false]
          congr 1; ring
  have hBig : (spliceBig A K).det = A.det * A.det := by
    unfold spliceBig
    rw [det_reindex_self, det_fromBlocks_zero₂₁]
  have hadj : adjugate (spliceBig A K) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ =
      - (spliceMatrix A K).det := by
    have h := adjugate_fin_succ_eq_det_submatrix (spliceBig A K)
      (⟨n, by omega⟩ : Fin ((n + 1) + (n + 1))) (⟨n + 1, by omega⟩ : Fin ((n + 1) + (n + 1)))
    have hsign : ((-1 : Lambda) ^ (n + 1 + n)) = -1 := by
      rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
    simp only at h
    rw [h, hsign]
    unfold spliceMatrix
    simp
  have hsingle : (Pi.single (⟨n, by omega⟩ : Fin ((n + 1) + (n + 1))) (hh w) :
      Fin ((n + 1) + (n + 1)) → Lambda) = hh w • Pi.single ⟨n, by omega⟩ 1 := by
    ext b
    by_cases h : b = ⟨n, by omega⟩
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [hM, det_updateRow_add, updateRow_eq_self, hsingle, det_updateRow_smul, hBig,
    ← adjugate_apply, hadj]
  ring

end SkewRibbonRecognition
