/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BlockCoeff
import SkewRestorationBash.Exit.SingleFaithfulCtx

/-!
# A positive head is never a genuine unit

For a connected context `K` and a positive connected head `B`, the splice `K ⋆ B` has the top raw
`h_N`, `N = span K + span B`, in which `s_K s_B` is constant while `s_{K⋆B}` has the nonzero
derivative `± κ_K κ_B`.  So `s_K s_B - s_{K⋆B} ≠ 0`: the response of a positive head is not the
response `-χ_K` of a genuine unit.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand
  SkewRibbonPeriod SkewRibbonPeriod.Response Bridge MvPolynomial

theorem splice_ne_mul {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q) (hBc : B.Connected) (hQc : Q.Connected) :
    (splice B Q hB hQ).schur ≠ Q.schur * B.schur := by
  obtain ⟨PQ, hxQ, hzQ⟩ := exists_profile_of_beta Q hQc hQ
  obtain ⟨PB, hxB, hzB⟩ := exists_profile_of_beta B hBc hB
  obtain ⟨P, hxU, hzU⟩ := exists_profile_of_beta _ (splice_connected B Q hB hQ hBc hQc)
    (splice_norm B Q hB hQ)
  obtain ⟨N, hN⟩ := exists_top_index P
  have hP0 : P.xi 0 = Q.row 0 + B.row 0 := by rw [hxU]; exact splice_span B Q hB hQ
  have hQ0 : 0 < Q.row 0 := top_pos Q hQ
  have hB0 : 0 < B.row 0 := top_pos B hB
  have hQ0' : PQ.xi 0 = Q.row 0 := by rw [hxQ]
  have hB0' : PB.xi 0 = B.row 0 := by rw [hxB]
  have hsP : P.schur = (splice B Q hB hQ).schur := profile_schur_eq_board P _ hxU hzU
  have hsQ : PQ.schur = Q.schur := profile_schur_eq_board PQ Q hxQ hzQ
  have hsB : PB.schur = B.schur := profile_schur_eq_board PB B hxB hzB
  have hNQ : (Q.row 0).toNat + 1 ≤ N := by
    have : (Q.row 0) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hP0]; omega
    omega
  have hNB : (B.row 0).toNat + 1 ≤ N := by
    have : (B.row 0) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN, hP0]; omega
    omega
  have hQd : pderiv N PQ.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N ((Q.row 0).toNat + 1) hNQ
      (profile_schur_vars PQ (Q.row 0).toNat (by rw [hQ0']; omega) h)
  have hBd : pderiv N PB.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N ((B.row 0).toNat + 1) hNB
      (profile_schur_vars PB (B.row 0).toNat (by rw [hB0']; omega) h)
  have htop := top_derivative_splice B Q hB hQ PQ PB P hxQ hzQ hxB hzB hxU hzU N hN
  intro heq
  have h1 : pderiv N P.schur = pderiv N (PQ.schur * PB.schur) := by
    rw [hsP, hsQ, hsB, heq]
  rw [Derivation.leibniz, hQd, hBd] at h1
  simp only [smul_zero, add_zero] at h1
  rw [htop] at h1
  have hne : (-1 : Lambda) ^ (b + q) *
      ((jtMatrix (wholeProperRowFlags PB) (wholeProperColFlags PB)).det *
        (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero (kappa_ne_zero_profile PB) (kappa_ne_zero_profile PQ))
  exact hne h1

section Chi

variable {n : ℕ} {I C : Fin n → ℤ}

/-- **The bordered Schur complement of a weak forest is the whole of its connected completion
over the signed determinant.** -/
theorem forestBoard_chi (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {c : ℤ} (hc : ∀ i, I i < c) (hc0 : 0 < c) :
    srcF I C c * iota ((-1) ^ n * (jtMatrix I C).det) =
      iota (forestBoard I C hI hC hle hpos hc hc0).schur := by
  set U := forestBoard I C hI hC hle hpos hc hc0 with hU
  have hconn : U.Connected := forestBoard_connected hI hC hle hpos hc hc0
  have hlast : U.col (Fin.last n) = 0 := forestBoard_col_last hI hC hle hpos hc hc0
  obtain ⟨P, hx, hz⟩ := exists_profile_of_beta U hconn hlast
  obtain ⟨N, hN⟩ : ∃ N : ℕ+, ((N : ℕ) : ℤ) = P.xi 0 := exists_top_index P
  have hU0 : U.row 0 = c := forestBoard_row_zero hI hC hle hpos hc hc0
  have hrows : wholeProperRowFlags P = I := funext fun i => by
    change P.xi i.succ = I i
    rw [hx]; exact forestBoard_row_succ hI hC hle hpos hc hc0 i
  have hcols : wholeProperColFlags P = C := funext fun i => by
    change P.zeta i.castSucc = C i
    rw [hz]; exact forestBoard_col_castSucc hI hC hle hpos hc hc0 i
  have hxc : P.xi 0 = c := by rw [hx]; exact hU0
  have hκ := jt_det_ne_zero hI hC hle
  have htop : pderiv N P.schur = (-1) ^ n * (jtMatrix I C).det := by
    have : pderiv N P.schur = (-1) ^ n *
        (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det :=
      SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hN])
    rw [hrows, hcols] at this
    exact this
  have hne : (-1 : Lambda) ^ n * (jtMatrix I C).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκ
  have hdiv := profile_monic_whole_eq_div P N hN
  have hmw : profileMonicWhole P = srcF I C c := by
    unfold profileMonicWhole
    rw [hrows, hcols, hxc]
  rw [hmw, htop] at hdiv
  have hsch : P.schur = U.schur := profile_schur_eq_board P U hx hz
  rw [hdiv, ← hsch]
  exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hne)

end Chi

end SkewRestorationBash
