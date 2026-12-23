-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NeutralLetter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NeutralLetter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NeutralLetter.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AdjugateProper
import SkewRibbonRecognition.Cofaces.DetCorner

/-!
# The neutral value of the top letter

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("neutralize the
unique coarse top letter using its nonzero proper corner"): the top letter `H_M`, `M = span D`,
occurs in the full Jacobi-Trudi matrix of `D` only at the corner `(0, last)`, so the full
determinant is affine in it with the nonzero proper determinant as slope.  For any assignment of
the other letters there is a value `H_M^*` of the top letter making the full determinant vanish.

* `neutral_letter`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe

variable {L : Type*} [Field L] {n : ℕ}

theorem label_lt_largest (D : BetaDiagram (n + 1)) (i j : Fin (n + 1))
    (h : ¬ (i = 0 ∧ j = Fin.last n)) : D.row i - D.col j < D.largestLabel := by
  unfold BetaDiagram.largestLabel
  have hi : D.row i ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le i)
  have hj : D.col (Fin.last n) ≤ D.col j := D.col_strictAnti.antitone (Fin.le_last j)
  by_cases hi0 : i = 0
  · subst hi0
    have hj' : j ≠ Fin.last n := fun hj'' => h ⟨rfl, hj''⟩
    have : D.col (Fin.last n) < D.col j := D.col_strictAnti (lt_of_le_of_ne (Fin.le_last j) hj')
    omega
  · have : D.row i < D.row 0 := D.row_strictAnti (Fin.pos_iff_ne_zero.mpr hi0)
    omega

theorem largest_pos (D : BetaDiagram (n + 1)) : 0 < D.largestLabel := by
  unfold BetaDiagram.largestLabel
  have h1 := D.row_nonempty (Fin.last n)
  have h2 : D.row (Fin.last n) ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le _)
  omega

/-- **The top letter can be neutralized.** -/
theorem neutral_letter (h : ℕ → L) (D : BetaDiagram (n + 1))
    (hT : IsUnit (properMatrixOf h D).det) :
    ∃ t : L, (fullMatrixOf (Function.update h (span D) t) D).det = 0 := by
  classical
  set h0 := Function.update h (span D) 0 with hh0
  set A0 := fullMatrixOf h0 D with hA0
  have hspan : ((span D : ℕ) : ℤ) = D.largestLabel := by
    unfold span; exact Int.toNat_of_nonneg (largest_pos D).le
  have hrepl : ∀ t : L, fullMatrixOf (Function.update h (span D) t) D =
      A0 + Matrix.of fun i j => if i = 0 ∧ j = Fin.last n then t else 0 := fun t => by
    ext i j
    simp only [fullMatrixOf, Matrix.of_apply, Matrix.add_apply, hA0, letterOf]
    by_cases hc : i = 0 ∧ j = Fin.last n
    · obtain ⟨rfl, rfl⟩ := hc
      have hd : D.row 0 - D.col (Fin.last n) = D.largestLabel := rfl
      have hpos := largest_pos D
      rw [hd, if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩]
      have : D.largestLabel.toNat = span D := rfl
      rw [this, Function.update_self, hh0, Function.update_self]
      simp
    · rw [if_neg hc, add_zero]
      have := label_lt_largest D i j hc
      split_ifs with hneg
      · rfl
      · have hne : (D.row i - D.col j).toNat ≠ span D := by
          intro heq
          have : D.row i - D.col j = D.largestLabel := by
            rw [← hspan, ← heq]; exact (Int.toNat_of_nonneg (by omega)).symm
          omega
        rw [Function.update_of_ne hne, hh0, Function.update_of_ne hne]
  -- the proper block does not involve the top letter
  have hprop : properMatrixOf h0 D = properMatrixOf h D := by
    ext i j
    simp only [properMatrixOf, Matrix.of_apply, letterOf, hh0]
    have := label_lt_largest D i.succ j.castSucc (by
      rintro ⟨h1, -⟩; exact Fin.succ_ne_zero _ h1)
    split_ifs with hneg
    · rfl
    · have hne : (D.row i.succ - D.col j.castSucc).toNat ≠ span D := by
        intro heq
        have : D.row i.succ - D.col j.castSucc = D.largestLabel := by
          rw [← hspan, ← heq]; exact (Int.toNat_of_nonneg (by omega)).symm
        omega
      rw [Function.update_of_ne hne]
  have hdetP : (A0.submatrix Fin.succ Fin.castSucc).det = (properMatrixOf h D).det := by
    rw [← hprop]; rfl
  have hne0 : (-1 : L) ^ n * (properMatrixOf h D).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hT.ne_zero
  refine ⟨-A0.det / ((-1) ^ n * (properMatrixOf h D).det), ?_⟩
  rw [hrepl, det_add_single, Fin.succAbove_zero, Fin.succAbove_last]
  have e : ((0 : Fin (n + 1)).val + (Fin.last n).val) = n := by simp
  rw [e]
  have hsub : (A0.submatrix Fin.succ Fin.castSucc).det = (properMatrixOf h D).det := hdetP
  rw [hsub]
  have : (-1 : L) ^ n * (-A0.det / ((-1) ^ n * (properMatrixOf h D).det)) *
      (properMatrixOf h D).det = -A0.det := by
    have hP0 : (properMatrixOf h D).det ≠ 0 := hT.ne_zero
    have hm1 : ((-1 : L) ^ n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    field_simp
  rw [this]
  ring

/-- **Schur-equal diagrams have equal full determinants at every letter assignment.** -/
theorem det_full_eq_of_cohSchur_eq {L' : Type*} [Field L'] [CharZero L'] {m : ℕ}
    (D D' : BetaDiagram m) (hD : cohSchur D = cohSchur D') (h : ℕ → L') :
    (fullMatrixOf h D).det = (fullMatrixOf h D').det := by
  have hev : ∀ E : BetaDiagram m, MvPolynomial.eval₂Hom (Rat.castHom L') h (cohSchur E) =
      (fullMatrixOf h E).det := fun E => by
    unfold cohSchur schurOf
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fullMatrixOf, Matrix.of_apply, letterOf]
    split_ifs with hneg
    · simp
    · simp
  rw [← hev D, ← hev D', hD]

/-- The neutral top letter of one of two Schur-equal diagrams neutralizes the other. -/
theorem neutral_letter_schur_eq {L' : Type*} [Field L'] [CharZero L'] {m : ℕ}
    (D D' : BetaDiagram (m + 1)) (hD : cohSchur D = cohSchur D') (h : ℕ → L') (k : ℕ) (t : L')
    (ht : (fullMatrixOf (Function.update h k t) D).det = 0) :
    (fullMatrixOf (Function.update h k t) D').det = 0 := by
  rw [← det_full_eq_of_cohSchur_eq D D' hD]; exact ht

end SkewRibbonRecognition
