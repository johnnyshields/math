-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AdjugateProper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AdjugateProper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AdjugateProper.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.KernelOfMinor
import SkewRibbonRecognition.Cofaces.CoframeOfFull

/-!
# The neutralized adjugate is the product of the two coframes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("neutralize the
unique coarse top letter using its nonzero proper corner. The full adjugate becomes
`𝒜_V(j,k) = κ G_k C_{M-j}`"): if the full Jacobi-Trudi matrix of a diagram is singular and its
proper block (top row and last column deleted) is nonsingular, then every adjugate entry is
`adj(last, 0)` times the product of the extended right and left coframe entries.

* `adjugate_eq_outer_proper`: the abstract statement for a matrix on `Fin (n+1)`.
* `adjugate_eq_coframes`: the identification with `coframeVecOf`, `leftVecOf`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap

section Abstract

variable {L : Type*} [Field L] {n : ℕ}

/-- The bijection between the rows other than the top and the columns other than the last. -/
def rowColEquiv (n : ℕ) : {i : Fin (n + 1) // i ≠ 0} ≃ {j : Fin (n + 1) // j ≠ Fin.last n} where
  toFun i := ⟨(i.1.pred i.2).castSucc, Fin.castSucc_ne_last _⟩
  invFun j := ⟨(j.1.castPred j.2).succ, Fin.succ_ne_zero _⟩
  left_inv i := by
    apply Subtype.ext
    simp
  right_inv j := by
    apply Subtype.ext
    simp

/-- The columns other than the last, as `Fin n`. -/
def subLastEquiv (n : ℕ) : {j : Fin (n + 1) // j ≠ Fin.last n} ≃ Fin n where
  toFun a := a.1.castPred a.2
  invFun k := ⟨k.castSucc, Fin.castSucc_ne_last _⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv k := by simp

/-- **Rank-one adjugate from a nonsingular proper block.** -/
theorem adjugate_eq_outer_proper (A : Matrix (Fin (n + 1)) (Fin (n + 1)) L) (hdet : A.det = 0)
    (hP : IsUnit (A.submatrix Fin.succ Fin.castSucc).det) :
    ∃ (v w : Fin (n + 1) → L), v (Fin.last n) = 1 ∧ w 0 = 1 ∧
      ∀ a b, A.adjugate a b = A.adjugate (Fin.last n) 0 * v a * w b := by
  have hM : IsUnit (Matrix.of fun a b : {j : Fin (n + 1) // j ≠ Fin.last n} =>
      A ((rowColEquiv n).symm a).1 b.1).det := by
    have : (Matrix.of fun a b : {j : Fin (n + 1) // j ≠ Fin.last n} =>
        A ((rowColEquiv n).symm a).1 b.1) =
        (A.submatrix Fin.succ Fin.castSucc).submatrix
          (fun a : {j : Fin (n + 1) // j ≠ Fin.last n} => a.1.castPred a.2)
          (fun a : {j : Fin (n + 1) // j ≠ Fin.last n} => a.1.castPred a.2) := by
      ext a b
      simp [rowColEquiv]
    rw [this]
    exact (Matrix.det_submatrix_equiv_self (subLastEquiv n)
      (A.submatrix Fin.succ Fin.castSucc)).symm ▸ hP
  obtain ⟨v, w, c, hv, hw, hc⟩ := adjugate_eq_outer_of_minor A hdet 0 (Fin.last n)
    (rowColEquiv n) hM
  refine ⟨v, w, hv, hw, fun a b => ?_⟩
  have h0 := hc (Fin.last n) 0
  rw [hv, hw] at h0
  rw [hc a b, h0]
  ring

end Abstract

section Coframes

variable {L : Type*} [Field L] {n : ℕ}

theorem adjugate_last_zero_ne_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) L)
    (hP : IsUnit (A.submatrix Fin.succ Fin.castSucc).det) : A.adjugate (Fin.last n) 0 ≠ 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hP.ne_zero

/-- **The neutralized adjugate is `adj(last, 0)` times the product of the extended coframes.** -/
theorem adjugate_eq_coframes (h : ℕ → L) (D : BetaDiagram (n + 1))
    (hT : IsUnit (properMatrixOf h D).det) (hdet : (fullMatrixOf h D).det = 0)
    (a b : Fin (n + 1)) :
    (fullMatrixOf h D).adjugate a b = (fullMatrixOf h D).adjugate (Fin.last n) 0 *
      (Fin.lastCases (1 : L) (fun j => coframeVecOf h D j) a) *
      (Fin.cases (1 : L) (fun i => leftVecOf h D i) b) := by
  have hP : IsUnit ((fullMatrixOf h D).submatrix Fin.succ Fin.castSucc).det := hT
  obtain ⟨v, w, hv, hw, hc⟩ := adjugate_eq_outer_proper (fullMatrixOf h D) hdet hP
  have hne := adjugate_last_zero_ne_zero (fullMatrixOf h D) hP
  have hG : ∀ j : Fin n, coframeVecOf h D j = v j.castSucc := fun j => by
    rw [coframeVecOf_eq_adjugate h D hT j, hc j.castSucc 0, hw]
    field_simp
  have hC : ∀ i : Fin n, leftVecOf h D i = w i.succ := fun i => by
    rw [leftVecOf_eq_adjugate h D hT i, hc (Fin.last n) i.succ, hv]
    field_simp
  rw [hc a b]
  congr 1
  · congr 1
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hv]
    · simp [hG]
  · refine Fin.cases ?_ (fun i => ?_) b
    · simp [hw]
    · simp [hC]

end Coframes

end SkewRibbonRecognition
