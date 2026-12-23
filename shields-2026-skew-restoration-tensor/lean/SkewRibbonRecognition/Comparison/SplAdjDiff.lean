-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplAdjDiff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplAdjDiff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplAdjDiff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AdjugateProper
import SkewRibbonRecognition.Cofaces.NeutralLetter
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals
import SkewRibbonRecognition.Endpoints.CapLeftCoframe
import SkewRibbonRecognition.Comparison.SplCoeffConv

/-!
# The boundary entries of the neutral adjugate as coframe coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: at letters `h` with a
singular full Jacobi–Trudi matrix and invertible proper block, the adjugate is the outer product of
the extended coframes times the corner (`adjugate_eq_coframes`).  For two Schur-equal profiles the
corners agree (`corner_eq_of_schur_eq`), and the two boundaries of the adjugate difference are
`κ` times the difference of the coefficients of the left and right coframe polynomials:

* `rowEntry_diff`: \(\mathcal A_V(D,0) - \mathcal A_{V'}(D,0) = \kappa\,([C]_{M-D} - [C']_{M-D})\),
* `colEntry_diff`: \(\mathcal A_V(M,E) - \mathcal A_{V'}(M,E) = \kappa\,([G]_E - [G']_E)\),

for \(0<D<M\), \(0<E<M\), with a missing flag read as zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewRibbonRecognition.Comparison Endpoints Matrix Polynomial

section Corner

variable {L : Type*} [Field L] [CharZero L] {n : ℕ}

/-- The adjugate corner is the signed proper corner. -/
theorem adjugate_last_zero_eq_corner (h : ℕ → L) (D : BetaDiagram (n + 1)) :
    (fullMatrixOf h D).adjugate (Fin.last n) 0 = cornerOf h D := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last]
  unfold cornerOf
  simp only [Fin.val_zero, Fin.val_last, zero_add]
  rfl

/-- The coherent corner evaluates to the corner at the letters. -/
theorem eval_cohCorner (h : ℕ → L) (D : BetaDiagram (n + 1)) :
    MvPolynomial.eval₂Hom (Rat.castHom L) h (cohCorner D) = cornerOf h D := by
  unfold cohCorner cornerOf
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, properMatrixOf, Matrix.of_apply, letterOf]
  split_ifs with hneg
  · simp
  · simp

/-- **Schur-equal profiles have the same corner at every letter assignment.** -/
theorem corner_eq_of_schur_eq {V V' : Profile n} (hs : V.schur = V'.schur) (h : ℕ → L) :
    cornerOf h (betaDiagramOf V) = cornerOf h (betaDiagramOf V') := by
  rw [← eval_cohCorner, ← eval_cohCorner, cohCorner_eq_of_profile hs]

end Corner

section Entries

variable {L : Type*} [Field L] [CharZero L] {n : ℕ}

/-- The adjugate entry at the row of beta value `D` and the last column, zero at a missing row. -/
noncomputable def rowEntry (P : Profile n) (h : ℕ → L) (D : ℤ) : L := by
  classical
  exact if hx : ∃ i : Fin n, P.xi i.succ = D then
    (fullMatrixOf h (betaDiagramOf P)).adjugate (Fin.last n) hx.choose.succ else 0

/-- The adjugate entry at the column of beta value `E` and the top row, zero at a missing column. -/
noncomputable def colEntry (P : Profile n) (h : ℕ → L) (E : ℤ) : L := by
  classical
  exact if hy : ∃ j : Fin n, P.zeta j.castSucc = E then
    (fullMatrixOf h (betaDiagramOf P)).adjugate hy.choose.castSucc 0 else 0

theorem coeff_leftCoframeOf_pos (D : BetaDiagram (n + 1)) (h : ℕ → L) {k : ℕ} (hk : 0 < k) :
    (leftCoframeOf h D).coeff k = ∑ i : Fin n, if k = leftExp D i then leftVecOf h D i else 0 := by
  rw [coeff_leftCoframeOf, if_neg (by omega), zero_add]

theorem coeff_coframeOf_pos (D : BetaDiagram (n + 1)) (h : ℕ → L) {k : ℕ} (hk : 0 < k) :
    (coframeOf h D).coeff k = ∑ j : Fin n, if k = colPos D j then coframeVecOf h D j else 0 := by
  unfold coframeOf
  rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega), zero_add,
    Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]

/-- **The top-row boundary of the neutral adjugate is `κ` times the left coframe.** -/
theorem rowEntry_eq (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) {D : ℤ} (hD0 : 0 < D) (hDM : D < P.xi 0) :
    rowEntry P h D = cornerOf h (betaDiagramOf P) *
      (leftCoframeOf h (betaDiagramOf P)).coeff (P.xi 0 - D).toNat := by
  classical
  have hk : 0 < (P.xi 0 - D).toNat := by omega
  rw [coeff_leftCoframeOf_pos _ h hk, rowEntry, ← adjugate_last_zero_eq_corner]
  by_cases hx : ∃ i : Fin n, P.xi i.succ = D
  · rw [dif_pos hx, adjugate_eq_coframes h (betaDiagramOf P) hT hdet]
    rw [Finset.sum_eq_single hx.choose]
    · have hc := hx.choose_spec
      have : (P.xi 0 - D).toNat = leftExp (betaDiagramOf P) hx.choose := by
        unfold leftExp; simp only [betaDiagramOf]; rw [hc]
      rw [if_pos this]
      simp
    · intro i _ hne
      rw [if_neg]
      intro heq
      apply hne
      have hc := hx.choose_spec
      have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
      have : P.xi i.succ = D := by
        unfold leftExp at heq; simp only [betaDiagramOf] at heq; omega
      exact Fin.succ_injective _ (P.xi_strictAnti.injective (this.trans hc.symm))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg hx]
    have hz : (∑ i : Fin n, if (P.xi 0 - D).toNat = leftExp (betaDiagramOf P) i then
        leftVecOf h (betaDiagramOf P) i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro heq
      apply hx
      refine ⟨i, ?_⟩
      have h1 : P.xi i.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos i)
      unfold leftExp at heq; simp only [betaDiagramOf] at heq; omega
    rw [hz, mul_zero]

/-- **The last-column boundary of the neutral adjugate is `κ` times the right coframe.** -/
theorem colEntry_eq (P : Profile n) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) {E : ℤ} (hE0 : 0 < E) :
    colEntry P h E = cornerOf h (betaDiagramOf P) *
      (coframeOf h (betaDiagramOf P)).coeff E.toNat := by
  classical
  have hk : 0 < E.toNat := by omega
  rw [coeff_coframeOf_pos _ h hk, colEntry, ← adjugate_last_zero_eq_corner]
  have hcp : ∀ j : Fin n, colPos (betaDiagramOf P) j = (P.zeta j.castSucc).toNat := fun j => by
    simp only [colPos, betaDiagramOf, Profile.zeta_last, sub_zero]
  by_cases hy : ∃ j : Fin n, P.zeta j.castSucc = E
  · rw [dif_pos hy, adjugate_eq_coframes h (betaDiagramOf P) hT hdet]
    rw [Finset.sum_eq_single hy.choose]
    · have hc := hy.choose_spec
      rw [if_pos (by rw [hcp, hc])]
      simp
    · intro j _ hne
      rw [if_neg]
      intro heq
      apply hne
      have hc := hy.choose_spec
      have h1 : 0 < P.zeta j.castSucc := by
        have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
        rw [Profile.zeta_last] at this; exact this
      rw [hcp] at heq
      have : P.zeta j.castSucc = E := by omega
      exact Fin.castSucc_injective _ (P.zeta_strictAnti.injective (this.trans hc.symm))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg hy]
    have hz : (∑ j : Fin n, if E.toNat = colPos (betaDiagramOf P) j then
        coframeVecOf h (betaDiagramOf P) j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro heq
      apply hy
      refine ⟨j, ?_⟩
      have h1 : 0 < P.zeta j.castSucc := by
        have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
        rw [Profile.zeta_last] at this; exact this
      rw [hcp] at heq
      omega
    rw [hz, mul_zero]

variable {P P' : Profile n}

/-- **The difference of the top-row boundaries is `κ` times the difference of the left coframes.** -/
theorem rowEntry_diff (hs : P.schur = P'.schur) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hT' : IsUnit (properMatrixOf h (betaDiagramOf P')).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) (hM : P.xi 0 = P'.xi 0)
    {D : ℤ} (hD0 : 0 < D) (hDM : D < P.xi 0) :
    rowEntry P h D - rowEntry P' h D = cornerOf h (betaDiagramOf P) *
      ((leftCoframeOf h (betaDiagramOf P)).coeff (P.xi 0 - D).toNat -
        (leftCoframeOf h (betaDiagramOf P')).coeff (P.xi 0 - D).toNat) := by
  have hdet' : (fullMatrixOf h (betaDiagramOf P')).det = 0 := by
    rw [← hdet]
    exact (det_full_eq_of_cohSchur_eq _ _ (cohSchur_eq_of_profile hs) h).symm
  rw [rowEntry_eq P h hT hdet hD0 hDM, rowEntry_eq P' h hT' hdet' hD0 (by omega),
    ← corner_eq_of_schur_eq hs h, ← hM]
  ring

/-- **The difference of the last-column boundaries is `κ` times the difference of the right
coframes.** -/
theorem colEntry_diff (hs : P.schur = P'.schur) (h : ℕ → L)
    (hT : IsUnit (properMatrixOf h (betaDiagramOf P)).det)
    (hT' : IsUnit (properMatrixOf h (betaDiagramOf P')).det)
    (hdet : (fullMatrixOf h (betaDiagramOf P)).det = 0) {E : ℤ} (hE0 : 0 < E) :
    colEntry P h E - colEntry P' h E = cornerOf h (betaDiagramOf P) *
      ((coframeOf h (betaDiagramOf P)).coeff E.toNat -
        (coframeOf h (betaDiagramOf P')).coeff E.toNat) := by
  have hdet' : (fullMatrixOf h (betaDiagramOf P')).det = 0 := by
    rw [← hdet]
    exact (det_full_eq_of_cohSchur_eq _ _ (cohSchur_eq_of_profile hs) h).symm
  rw [colEntry_eq P h hT hdet hE0, colEntry_eq P' h hT' hdet' hE0,
    ← corner_eq_of_schur_eq hs h]
  ring

end Entries

end SkewRibbonRecognition
