-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceWeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceWeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceWeight.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.FixedCap.SpliceIdentity
import SkewRibbonRecognition.Endpoints.LambdaBridge
import SkewRibbonRecognition.Endpoints.Weight

/-!
# Weights of a splice and of a proper corner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The weight of the Schur function of a beta diagram in `Λ` is `∑ X - ∑ Y`, additive under the
splice, and the weight of its signed proper corner is that weight minus the top row.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison

/-- The area-weight `∑ X - ∑ Y` of a beta diagram. -/
def betaWeight {n : ℕ} (D : BetaDiagram n) : ℤ := ∑ i, D.row i - ∑ i, D.col i

variable {k b : ℕ}

theorem betaWeight_splice (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
    (hB : IsNorm B) : betaWeight (splice K B hK hB) = betaWeight K + betaWeight B := by
  unfold betaWeight
  have hrow : ∑ i, (splice K B hK hB).row i =
      ∑ i : Fin (k + 1), (B.row 0 + K.row i) + (∑ i, B.row i - B.row 0) := by
    change ∑ i, spliceRow K B i = _
    rw [sum_split]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact spliceRow_top K B _ (by have := i.isLt; simp; omega)
    · rw [Fin.sum_univ_succ (f := B.row)]
      simp only [add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [spliceRow_bot K B _ (by simp; omega)]
      congr 1; ext; simp; omega
  have hcol : ∑ i, (splice K B hK hB).col i = ∑ i : Fin k, (B.row 0 + K.col i.castSucc) +
      ∑ i, B.col i := by
    change ∑ i, spliceCol K B i = _
    rw [sum_split]
    have h1 : ∑ i : Fin (k + 1), spliceCol K B ⟨i.val, by omega⟩ =
        ∑ i : Fin k, (B.row 0 + K.col i.castSucc) + B.col 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [spliceCol_top K B _ (by simp)]
      · rw [spliceCol_bot K B _ (by simp)]
        congr 1; ext; simp
    rw [h1, Fin.sum_univ_succ (f := B.col)]
    have h2 : ∑ i : Fin b, spliceCol K B ⟨k + 1 + i.val, by omega⟩ = ∑ i : Fin b, B.col i.succ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [spliceCol_bot K B _ (by simp; omega)]
      congr 1; ext; simp; omega
    rw [h2]; ring
  rw [hrow, hcol, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hK0 : ∑ i : Fin (k + 1), K.col i = ∑ i : Fin k, K.col i.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have : K.col (Fin.last k) = 0 := hK
    rw [this, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib] at *
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at *
  rw [← hK0]
  push_cast
  ring

theorem betaWeight_nonneg {n : ℕ} (D : BetaDiagram n) : 0 ≤ betaWeight D := by
  unfold betaWeight
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun i _ => by have := D.row_nonempty i; omega

theorem fullMatrix_lambda {n : ℕ} (D : BetaDiagram n) :
    fullMatrixOf lambdaLetters D = Matrix.of fun i j => hh (D.row i - D.col j) := by
  ext i j
  simp [fullMatrixOf, letterOf_lambda, complete_eq_hh]

theorem properMatrix_lambda {n : ℕ} (D : BetaDiagram (n + 1)) :
    properMatrixOf lambdaLetters D =
      Matrix.of fun i j : Fin n => hh (D.row i.succ - D.col j.castSucc) := by
  ext i j
  simp [properMatrixOf, letterOf_lambda, complete_eq_hh]

/-- The Schur function of a beta diagram in the letters of `Λ` is weighted homogeneous. -/
theorem isWeightedHomogeneous_schurOf {n : ℕ} (D : BetaDiagram n) :
    MvPolynomial.IsWeightedHomogeneous degWeight (schurOf lambdaLetters D)
      (betaWeight D).toNat := by
  unfold schurOf
  rw [fullMatrix_lambda]
  exact isWeightedHomogeneous_det_hh D.row D.col _ (by
    have := betaWeight_nonneg D
    unfold betaWeight at *
    omega)

/-- The proper corner of a connected normalized diagram is weighted homogeneous of weight
`∑ X - ∑ Y - X₀`. -/
theorem isWeightedHomogeneous_cornerOf {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hc : D.Connected) :
    MvPolynomial.IsWeightedHomogeneous degWeight (cornerOf lambdaLetters D)
      (betaWeight D - D.row 0).toNat := by
  have hsum : (∑ i : Fin n, D.row i.succ) - ∑ i : Fin n, D.col i.castSucc =
      betaWeight D - D.row 0 := by
    unfold betaWeight
    rw [Fin.sum_univ_succ (f := D.row), Fin.sum_univ_castSucc (f := D.col)]
    have : D.col (Fin.last n) = 0 := hN
    rw [this]; ring
  have hnn : 0 ≤ (∑ i : Fin n, D.row i.succ) - ∑ i : Fin n, D.col i.castSucc := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by
      have := hc.2 i.castSucc (by simp)
      simp only [Fin.val_castSucc] at this
      have e : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
      rw [e] at this
      omega
  unfold cornerOf
  rw [properMatrix_lambda]
  have h1 := isWeightedHomogeneous_det_hh (fun i : Fin n => D.row i.succ)
    (fun j : Fin n => D.col j.castSucc) (betaWeight D - D.row 0).toNat (by omega)
  have h2 : ((-1 : Lambda) ^ n).IsWeightedHomogeneous degWeight 0 := by
    rw [show ((-1 : Lambda) ^ n) = MvPolynomial.C ((-1 : ℚ) ^ n) by simp]
    exact MvPolynomial.isWeightedHomogeneous_C degWeight _
  simpa using h2.mul h1

end SkewRibbonRecognition.Endpoints
