-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CofactorSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CofactorSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CofactorSign.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AllJCrossed

/-!
# Equal cofactors have equal signs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the sign step in the proof of
`ph:mixed-upper-sign`: every single row and column deletion from the Jacobi–Trudi matrix of a
connected diagram is a weakly feasible board, so its determinant is a nonzero Schur product whose
lowest square-weight part is the diagonal product with coefficient one.  Two equal signed cofactors
`(-1)^{r + c} det` therefore carry the same cofactor parity (`even_of_adjugate_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Matrix MvPolynomial

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- A single row and column deletion of a connected diagram is weakly feasible. -/
theorem deletion_feasible (hD : D.Connected) (r c : Fin (n + 1)) (k : Fin n) :
    D.col (c.succAbove k) ≤ D.row (r.succAbove k) := by
  have e1 : k.castSucc ≤ c.succAbove k := by
    by_cases h : k.castSucc < c
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]; exact (Fin.castSucc_lt_succ (i := k)).le
  have e2 : r.succAbove k ≤ k.succ := by
    by_cases h : k.castSucc < r
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact (Fin.castSucc_lt_succ (i := k)).le
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
  have h1 : D.col (c.succAbove k) ≤ D.col k.castSucc := D.col_strictAnti.antitone e1
  have h2 : D.row k.succ ≤ D.row (r.succAbove k) := D.row_strictAnti.antitone e2
  have h3 : D.col k.castSucc ≤ D.row k.succ := hD.2 k.castSucc (by simp)
  omega

/-- **Equal cofactors of a connected diagram have equal cofactor parity.** -/
theorem even_of_adjugate_eq (hD : D.Connected) {r c r' c' : Fin (n + 1)}
    (h : adjugate (fm D) c r = adjugate (fm D) c' r') : Even ((r : ℕ) + c + r' + c') := by
  rw [adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix,
    letterBoard_submatrix, letterBoard_submatrix] at h
  have hp := congrArg SkewCoframeRigidity.Unshifted.physBack h
  simp only [map_mul, map_pow, map_neg, map_one, physBack_det_letterBoard] at hp
  have hu : ∀ x : Fin (n + 1), StrictAnti fun k => D.row (x.succAbove k) := fun x =>
    D.row_strictAnti.comp_strictMono (Fin.strictMono_succAbove x)
  have hv : ∀ x : Fin (n + 1), StrictAnti fun k => D.col (x.succAbove k) := fun x =>
    D.col_strictAnti.comp_strictMono (Fin.strictMono_succAbove x)
  by_contra hodd
  have hsign : ((-1 : CompleteRing) ^ ((r : ℕ) + c)) * (-1) ^ ((r' : ℕ) + c') = -1 := by
    rw [← pow_add, show (r : ℕ) + c + (r' + c') = (r : ℕ) + c + r' + c' by ring]
    exact (Nat.not_even_iff_odd.mp hodd).neg_one_pow
  have hsq : ((-1 : CompleteRing) ^ ((r : ℕ) + c)) * (-1) ^ ((r : ℕ) + c) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  apply betaBoard_det_ne_neg (hu r) (hv c) (deletion_feasible D hD r c)
    (hu r') (hv c') (deletion_feasible D hD r' c')
  linear_combination (-1 : CompleteRing) ^ ((r : ℕ) + c) * hp +
    (betaBoard (fun k => D.row (r'.succAbove k)) fun k => D.col (c'.succAbove k)).det * hsign -
    (betaBoard (fun k => D.row (r.succAbove k)) fun k => D.col (c.succAbove k)).det * hsq

end SkewRibbonRecognition.Endpoints
