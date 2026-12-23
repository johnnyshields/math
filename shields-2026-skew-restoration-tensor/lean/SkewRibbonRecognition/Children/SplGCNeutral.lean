-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplGCNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplGCNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplGCNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplArrNuGeneral

/-!
# The class product of the coframes at arbitrary neutral letters

For letters `h` in a characteristic-zero field with `H_0 ≠ 0`-free hypotheses only the neutral
determinant conditions: Schur-equal profiles `P`, `P'` of the same top with unit proper blocks and
vanishing full determinants have `[z^t](G C) = [z^t](G' C')` for `t < M`
(`hGC_neutral`), by evaluating the graded coupled product (`coupledEq_of_schur_eq`) at the letters
and reading each boundary entry through `absAdjSpec_eq_coframes`.  The coframes' constant terms
are `1` (`coeff_zero_coframeOf_gen`, `coeff_zero_leftCoframeOf_gen`) and they vanish from `M` on.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Endpoints Matrix Finset Polynomial

variable {E : Type*} [Field E] [CharZero E]

/-- The evaluation of the coordinate ring at a letter sequence. -/
noncomputable def evLetters (hv : ℕ → E) : CoordRing →+* E :=
  MvPolynomial.eval₂Hom (Rat.castHom E) (fun o => Option.elim o (hv 0) (fun ℓ => hv ℓ))

theorem evLetters_none (hv : ℕ → E) : evLetters hv (MvPolynomial.X none) = hv 0 := by
  simp [evLetters]

theorem evLetters_some (hv : ℕ → E) (ℓ : ℕ+) :
    evLetters hv (MvPolynomial.X (some ℓ)) = hv ℓ := by
  simp [evLetters]

theorem coeff_zero_coframeOf_gen {n : ℕ} (P : Profile n) (h : ℕ → E) :
    (coframeOf h (betaDiagramOf P)).coeff 0 = 1 := by
  rw [coeff_coframeOf, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [if_neg (by have := colPos_pos P j; omega)]

theorem coeff_zero_leftCoframeOf_gen {n : ℕ} (P : Profile n) (h : ℕ → E) :
    (leftCoframeOf h (betaDiagramOf P)).coeff 0 = 1 := by
  rw [coeff_leftCoframeOf, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro j _
  rw [if_neg (by have := leftExp_pos P j; omega)]

theorem coupled_eval_gen (h : ℕ → E) {n : ℕ} (P : Profile n)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) {t : ℕ} (ht : (t : ℤ) < P.xi 0) :
    evalOne (evLetters h) (∑ i ∈ range (t + 1), rightBd P i * leftBd P (t - i)) =
      cornerOf h (betaDiagramOf P) ^ 2 *
        (coframeOf h (betaDiagramOf P) * leftCoframeOf h (betaDiagramOf P)).coeff t := by
  have hM0 := xi_nonneg P 0
  rw [map_sum, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [map_mul, rightBd, leftBd, evalOne_absAdj_of (evLetters h) h (evLetters_none h)
    (evLetters_some h), evalOne_absAdj_of (evLetters h) h (evLetters_none h) (evLetters_some h),
    absAdjSpec_eq_coframes P _ hT hdet _ _ (by omega) le_rfl (by omega),
    absAdjSpec_eq_coframes P _ hT hdet _ _ (by push_cast [hit]; omega) (by omega) le_rfl,
    adjugate_last_zero_eq_corner]
  have e1 : (P.xi 0 - P.xi 0).toNat = 0 := by simp
  have e2 : (P.xi 0 - (P.xi 0 - ((t - i : ℕ) : ℤ))).toNat = t - i := by
    push_cast [hit]; simp
  rw [e1, e2, Int.toNat_natCast, Int.toNat_zero, coeff_zero_leftCoframeOf_gen,
    coeff_zero_coframeOf_gen]
  ring

theorem hGC_neutral (h : ℕ → E) {n : ℕ} {P P' : Profile n} (hs : P.schur = P'.schur)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0)
    (hT' : IsUnit (properMatrixOf h (betaDiagramOf P')).det)
    (hdet' : (fullMatrixOf h (betaDiagramOf P')).det = 0) (hM : P.xi 0 = P'.xi 0)
    {t : ℕ} (ht : (t : ℤ) < P.xi 0) :
    (coframeOf h (betaDiagramOf P) * leftCoframeOf h (betaDiagramOf P)).coeff t =
      (coframeOf h (betaDiagramOf P') * leftCoframeOf h (betaDiagramOf P')).coeff t := by
  have hc := coupledEq_of_schur_eq hM hs t ht
  have e1 := coupled_eval_gen h P hT hdet ht
  have e2 := coupled_eval_gen h P' hT' hdet' (by rw [← hM]; exact ht)
  have hκ := corner_eq_of_schur_eq hs h
  have hκ0 : cornerOf h (betaDiagramOf P) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) hT.ne_zero
  have := congrArg (evalOne (evLetters h)) hc
  rw [e1, e2, ← hκ] at this
  exact mul_left_cancel₀ (pow_ne_zero 2 hκ0) this

theorem det_zero_of_schur_eq {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : P.schur = P'.schur)
    (h : ℕ → E) (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) :
    (fullMatrixOf h (betaDiagramOf P')).det = 0 := by
  have hn := rows_eq_of_schur_eq hs
  subst hn
  rw [← det_full_eq_of_cohSchur_eq _ _ (cohSchur_eq_of_profile hs)]
  exact hdet

theorem hGC_neutral' (h : ℕ → E) {n n' : ℕ} {P : Profile n} {P' : Profile n'}
    (hs : P.schur = P'.schur) (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0)
    (hT' : IsUnit (properMatrixOf h (betaDiagramOf P')).det) (hM : P.xi 0 = P'.xi 0)
    (hdet' : (fullMatrixOf h (betaDiagramOf P')).det = 0)
    {t : ℕ} (ht : (t : ℤ) < P.xi 0) :
    (coframeOf h (betaDiagramOf P) * leftCoframeOf h (betaDiagramOf P)).coeff t =
      (coframeOf h (betaDiagramOf P') * leftCoframeOf h (betaDiagramOf P')).coeff t := by
  have hn := rows_eq_of_schur_eq hs
  subst hn
  exact hGC_neutral h hs hT hdet hT' hdet' hM ht

theorem coeff_coframeOf_top_gen {n : ℕ} (P : Profile n) (h : ℕ → E) {k : ℕ}
    (hk : (P.xi 0).toNat ≤ k) : (coframeOf h (betaDiagramOf P)).coeff k = 0 := by
  have hx0 := xi_nonneg P 0
  rw [coeff_coframeOf, if_neg (by
    have hxp : 0 < (P.xi 0) := by
      have := P.xi_sub_zeta 0; have := P.r_pos 0; have := P.zeta_nonneg 0; omega
    omega), zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  have h1 := xi_le_top P j.castSucc
  have h2 := P.xi_sub_zeta j.castSucc
  have h3 := P.r_pos j.castSucc
  have h4 := P.zeta_nonneg j.castSucc
  unfold colPos
  simp only [betaDiagramOf]
  rw [P.zeta_last]
  omega

end SkewRibbonRecognition
