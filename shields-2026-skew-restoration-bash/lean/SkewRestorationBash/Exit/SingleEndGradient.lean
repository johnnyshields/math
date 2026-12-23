/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridData
import SkewRestorationBash.Exit.SingleHeadTop
import SkewRestorationBash.Exit.SingleFaithfulBridge
import SkewRestorationBash.Exit.SingleInVarsDeriv

/-!
# The derivative of an end's top coefficient

The top coefficient of an end is the response of its head, and its derivative in the raw at the
head's top is minus the logarithmic derivative of the head's whole.
-/

namespace SkewRestorationBash

namespace Bridge

open Matrix SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Hprod MvPolynomial
  SkewCofactorIndependence SkewCoframeRigidity PeriodBand

/-- A profile and a board with the same labels have the same whole. -/
theorem profile_schur_eq_board {r : ℕ} (P : Profile r) (D : BetaDiagram (r + 1))
    (hx : P.xi = D.row) (hz : P.zeta = D.col) : P.schur = D.schur := by
  rw [schur_eq_det_jtMatrix]
  unfold BetaDiagram.schur BetaDiagram.matrix
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, jtMatrix]
  rw [hx, hz]
  exact (Faithful.complete_eq_hh _).symm

theorem kappa_eq_profile {k : ℕ} (K : BetaDiagram (k + 1)) (PQ : Profile k)
    (hx : PQ.xi = K.row) (hz : PQ.zeta = K.col) :
    (rawMatrix hh (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))).det =
      (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det := by
  have e : rawMatrix hh (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1)) =
      (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).submatrix Fin.rev Fin.rev := by
    refine Matrix.ext fun i j => ?_
    simp only [rawMatrix, jtMatrix, Matrix.of_apply, Matrix.submatrix_apply,
      wholeProperRowFlags, wholeProperColFlags, Function.comp_apply, hx, hz]
    rw [rowSeq_apply K i (by omega), colSeq_apply K (j + 1) (by omega)]
    congr 2
    congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  rw [e]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm _

theorem GridEnd.top_gradient {p k b : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) {I C : Fin (p + (k + (b + 1))) → ℤ}
    (g : HeadCoeff.GridEnd I C (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
      (fun i : Fin (b + 1) => rowSeq B i) (fun j : Fin (b + 1) => colSeq B j) (K.row 0))
    (PQ : Profile k) (PB : Profile b) (P : Profile (b + k))
    (hxQ : PQ.xi = K.row) (hzQ : PQ.zeta = K.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B K hB hK).row) (hzU : P.zeta = (splice B K hB hK).col)
    (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0)
    (hκN : pderiv N (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det = 0)
    (hsN : pderiv N PB.schur = 0)
    (hκ0 : (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det ≠ 0)
    (hs0 : PB.schur ≠ 0) :
    gradK N ((srcR I C).coeff (C (Fin.natAdd p (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))))).toNat) =
      -(iota (pderiv NB PB.schur) / iota PB.schur) := by
  rw [HeadCoeff.GridEnd.top_coeff B K hB hK g, kappa_eq_profile K PQ hxQ hzQ]
  have hP : P.schur = (splice B K hB hK).schur := profile_schur_eq_board P _ hxU hzU
  have hB' : PB.schur = B.schur := profile_schur_eq_board PB B hxB hzB
  have := psi_top_derivative B K hB hK PQ PB P hxQ hzQ hxB hzB hxU hzU N NB hN hNB hκN hsN hκ0 hs0
  rw [← this]
  congr 1
  unfold psiOf
  rw [hP, hB', pow_succ]
  ring

theorem kappa_vars_profile {r : ℕ} (P : Profile r) :
    (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det.vars ⊆
      rawsBelow (P.xi 0).toNat := by
  refine Gamma.vars_det_subset _ _ (fun i j => ?_)
  refine hh_vars_rawsBelow _ _ ?_
  have h1 := P.xi_strictAnti (Fin.succ_pos i)
  have h2 := zeta_nonneg P j.castSucc
  simp only [jtMatrix, Matrix.of_apply, wholeProperRowFlags, wholeProperColFlags,
    Function.comp_apply]
  omega

theorem GridEnd.top_gradient' {p k b : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) {I C : Fin (p + (k + (b + 1))) → ℤ}
    (g : HeadCoeff.GridEnd I C (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
      (fun i : Fin (b + 1) => rowSeq B i) (fun j : Fin (b + 1) => colSeq B j) (K.row 0))
    (PQ : Profile k) (PB : Profile b) (P : Profile (b + k))
    (hxQ : PQ.xi = K.row) (hzQ : PQ.zeta = K.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B K hB hK).row) (hzU : P.zeta = (splice B K hB hK).col)
    (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0) :
    gradK N ((srcR I C).coeff (C (Fin.natAdd p (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))))).toNat) =
      -(iota (pderiv NB PB.schur) / iota PB.schur) := by
  have hsp : P.xi 0 = K.row 0 + B.row 0 := by
    rw [hxU]; exact splice_span B K hB hK
  have hKpos : 0 < K.row 0 := top_pos K hK
  have hBr : PB.xi 0 = B.row 0 := by rw [hxB]
  have hQ0 : PQ.xi 0 = K.row 0 := by rw [hxQ]
  have hNBp : (0 : ℤ) < NB := by exact_mod_cast NB.pos
  have hκ0 := SkewRibbonPeriod.kappa_ne_zero_profile PQ
  refine GridEnd.top_gradient B K hB hK g PQ PB P hxQ hzQ hxB hzB hxU hzU N NB hN hNB ?_ ?_ hκ0 ?_
  · exact pderiv_eq_zero_of_notMem_vars (fun h => notMem_rawsBelow N (PQ.xi 0).toNat
      (by omega) (kappa_vars_profile PQ h))
  · exact pderiv_eq_zero_of_notMem_vars (fun h => notMem_rawsBelow N ((NB : ℕ) + 1)
      (by show (NB : ℕ) + 1 ≤ (N : ℕ); omega) (profile_schur_vars PB NB hNB h))
  · intro h0
    have := profile_top_derivative_ne_zero PB NB hNB
    rw [h0, map_zero] at this
    simp at this

theorem psiOf_inVars {b q : ℕ} (PQ : Profile q) (PB : Profile b) (P : Profile (b + q)) (d : ℕ)
    (hP : (P.xi 0).toNat + 1 ≤ d) (hQ : (PQ.xi 0).toNat ≤ d) (hB : (PB.xi 0).toNat + 1 ≤ d)
    (hκ0 : (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det ≠ 0)
    (hs0 : PB.schur ≠ 0) : InVars (rawsBelow d) (psiOf PQ PB P) := by
  refine ⟨(-1) ^ (q + 1) * P.schur,
    (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det * PB.schur, ?_, ?_,
    mul_ne_zero hκ0 hs0, by simp [psiOf]⟩
  · intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h | h
    · have hsign : ((-1 : Lambda) ^ (q + 1)).vars = ∅ := by
        rcases neg_one_pow_eq_or Lambda (q + 1) with h | h <;> simp [h]
      rw [hsign] at h; simp at h
    · refine rawsBelow_mono hP ?_
      have hr : (P.xi 0).toNat = ((P.xi 0).toNat : ℕ) := rfl
      exact profile_schur_vars P (P.xi 0).toNat (by have := P.xi_pos 0; omega) h
  · intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h | h
    · exact rawsBelow_mono hQ (kappa_vars_profile PQ h)
    · exact rawsBelow_mono hB
        (profile_schur_vars PB (PB.xi 0).toNat (by have := PB.xi_pos 0; omega) h)

/-- An end whose head has smaller span than the raw differentiated has zero derivative. -/
theorem GridEnd.top_gradient_lower {p k b : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) {I C : Fin (p + (k + (b + 1))) → ℤ}
    (g : HeadCoeff.GridEnd I C (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
      (fun i : Fin (b + 1) => rowSeq B i) (fun j : Fin (b + 1) => colSeq B j) (K.row 0))
    (PQ : Profile k) (PB : Profile b) (P : Profile (b + k))
    (hxQ : PQ.xi = K.row) (hzQ : PQ.zeta = K.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B K hB hK).row) (hzU : P.zeta = (splice B K hB hK).col)
    (N NB m : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0)
    (hm : (N : ℕ) < (m : ℕ)) :
    gradK m ((srcR I C).coeff (C (Fin.natAdd p (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))))).toNat) =
      0 := by
  have hsp : P.xi 0 = K.row 0 + B.row 0 := by
    rw [hxU]; exact splice_span B K hB hK
  have hKpos : 0 < K.row 0 := top_pos K hK
  have hBr : PB.xi 0 = B.row 0 := by rw [hxB]
  have hQ0 : PQ.xi 0 = K.row 0 := by rw [hxQ]
  have hNBp : (0 : ℤ) < NB := by exact_mod_cast NB.pos
  have hκ0 := SkewRibbonPeriod.kappa_ne_zero_profile PQ
  have hs0 : PB.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero PB NB hNB
    rw [h0, map_zero] at this
    simp at this
  have hc : (srcR I C).coeff (C (Fin.natAdd p (Fin.rev (Fin.natAdd k (0 : Fin (b + 1)))))).toNat =
      psiOf PQ PB P := by
    rw [HeadCoeff.GridEnd.top_coeff B K hB hK g, kappa_eq_profile K PQ hxQ hzQ]
    have hP : P.schur = (splice B K hB hK).schur := profile_schur_eq_board P _ hxU hzU
    have hB' : PB.schur = B.schur := profile_schur_eq_board PB B hxB hzB
    unfold psiOf
    rw [hP, hB', pow_succ]
    ring
  rw [hc]
  exact Hprod.InVars.gradK_eq_zero_of_le
    (psiOf_inVars PQ PB P m (by omega) (by omega) (by omega) hκ0 hs0) m le_rfl

end Bridge

end SkewRestorationBash
