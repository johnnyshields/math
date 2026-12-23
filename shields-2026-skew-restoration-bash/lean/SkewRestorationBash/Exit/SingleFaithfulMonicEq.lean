/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulCrossHeads

/-!
# Raws of a profile's whole and the spliced top derivative

The whole of a profile of top label `N` involves only the raws `h_1, …, h_N`, and its top derivative
only the raws below `N`.  The top derivative of a splice with prefix `Q` is `(-1)^q κ_Q` times the
top derivative of the head.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewRibbonPeriod.Response MvPolynomial Hprod SkewCofactorIndependence
  SkewCoframeRigidity

theorem zeta_nonneg {r : ℕ} (P : SkewGluing.Profile r) (j : Fin (r + 1)) : 0 ≤ P.zeta j := by
  have := P.zeta_strictAnti.antitone (Fin.le_last j)
  rw [P.zeta_last] at this
  exact this

theorem profile_schur_vars {r : ℕ} (P : SkewGluing.Profile r) (N : ℕ) (hN : (N : ℤ) = P.xi 0) :
    P.schur.vars ⊆ rawsBelow (N + 1) := by
  rw [schur_eq_det_jtMatrix]
  refine Gamma.vars_det_subset _ _ (fun i j => ?_)
  refine hh_vars_rawsBelow _ _ ?_
  have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 := zeta_nonneg P j
  show P.xi i - P.zeta j < ((N + 1 : ℕ) : ℤ)
  push_cast
  omega

theorem profile_top_deriv_vars {r : ℕ} (P : SkewGluing.Profile r) (N : ℕ+)
    (hN : ((N : ℕ) : ℤ) = P.xi 0) : (pderiv N P.schur).vars ⊆ rawsBelow N := by
  have htop : pderiv N P.schur = (-1 : Lambda) ^ r *
      (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det :=
    SkewRibbonPeriod.pderiv_schur_top P N (by rw [P.zeta_last, sub_zero, hN])
  rw [htop]
  have hsign : ((-1 : Lambda) ^ r).vars = ∅ := by
    rcases neg_one_pow_eq_or Lambda r with h | h <;> simp [h]
  intro x hx
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h | h
  · rw [hsign] at h; simp at h
  · refine Gamma.vars_det_subset _ _ (fun i j => ?_) h
    refine hh_vars_rawsBelow _ _ ?_
    have h1 := P.xi_strictAnti (Fin.succ_pos i)
    have h2 := zeta_nonneg P j.castSucc
    simp only [jtMatrix, Matrix.of_apply, wholeProperRowFlags, wholeProperColFlags,
      Function.comp_apply]
    omega

open SkewCofactorIndependence SkewCoframeRigidity in
/-- The spliced top derivative is `(-1)^q κ_Q` times the head's own top derivative. -/
theorem top_derivative_splice_factor {b q : ℕ} (B : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB : IsNorm B) (hQ : IsNorm Q)
    (PQ : Profile q) (PB : Profile b) (P : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col) (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hxU : P.xi = (splice B Q hB hQ).row) (hzU : P.zeta = (splice B Q hB hQ).col)
    (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = P.xi 0) (hNB : ((NB : ℕ) : ℤ) = PB.xi 0) :
    pderiv N P.schur = ((-1 : Lambda) ^ q *
      (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det) * pderiv NB PB.schur := by
  rw [top_derivative_splice B Q hB hQ PQ PB P hxQ hzQ hxB hzB hxU hzU N hN,
    SkewRibbonPeriod.pderiv_schur_top PB NB (by rw [PB.zeta_last, sub_zero, hNB])]
  rw [pow_add]
  change _ = _ * ((-1 : Lambda) ^ b * (jtMatrix (wholeProperRowFlags PB) (wholeProperColFlags PB)).det)
  ring

open SkewCofactorIndependence SkewCoframeRigidity in
/-- Residue equality of two spliced heads gives equal monic quotients of the heads. -/
theorem monic_eq_of_residue {F : Type*} [Field F] {b₀ b₁ q : ℕ} (B₀ : BetaDiagram (b₀ + 1))
    (B₁ : BetaDiagram (b₁ + 1)) (Q : BetaDiagram (q + 1))
    (hB₀ : IsNorm B₀) (hB₁ : IsNorm B₁) (hQ : IsNorm Q)
    (PQ : Profile q) (PB₀ : Profile b₀) (PB₁ : Profile b₁) (P₀ : Profile (b₀ + q))
    (P₁ : Profile (b₁ + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    (hxB₀ : PB₀.xi = B₀.row) (hzB₀ : PB₀.zeta = B₀.col)
    (hxB₁ : PB₁.xi = B₁.row) (hzB₁ : PB₁.zeta = B₁.col)
    (hxU₀ : P₀.xi = (splice B₀ Q hB₀ hQ).row) (hzU₀ : P₀.zeta = (splice B₀ Q hB₀ hQ).col)
    (hxU₁ : P₁.xi = (splice B₁ Q hB₁ hQ).row) (hzU₁ : P₁.zeta = (splice B₁ Q hB₁ hQ).col)
    (N NB : ℕ+) (hN₀ : ((N : ℕ) : ℤ) = P₀.xi 0) (hN₁ : ((N : ℕ) : ℤ) = P₁.xi 0)
    (hNB₀ : ((NB : ℕ) : ℤ) = PB₀.xi 0) (hNB₁ : ((NB : ℕ) : ℤ) = PB₁.xi 0)
    {g : Lambda} (hg : Prime g) (res : Faithful.Residue (F := F) g)
    (hD₀ : ¬ g ∣ PB₀.schur) (hD₁ : ¬ g ∣ PB₁.schur)
    (hΘ : res.bar P₀.schur / res.bar PB₀.schur = res.bar P₁.schur / res.bar PB₁.schur)
    (hgN : pderiv N g = 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hdv : (NB : ℕ) ≤ d) :
    profileMonicWhole PB₀ = profileMonicWhole PB₁ := by
  have hQ0 : 0 < Q.row 0 := top_pos Q hQ
  have hP₀ : P₀.xi 0 = Q.row 0 + B₀.row 0 := by rw [hxU₀]; exact splice_span B₀ Q hB₀ hQ
  have hP₁ : P₁.xi 0 = Q.row 0 + B₁.row 0 := by rw [hxU₁]; exact splice_span B₁ Q hB₁ hQ
  have hv₀ : PB₀.xi 0 = B₀.row 0 := by rw [hxB₀]
  have hv₁ : PB₁.xi 0 = B₁.row 0 := by rw [hxB₁]
  have hNN : (NB : ℕ) + 1 ≤ N := by
    have : ((NB : ℕ) : ℤ) + 1 ≤ ((N : ℕ) : ℤ) := by rw [hN₀, hP₀, hNB₀, hv₀]; omega
    omega
  have hsgn : ¬ g ∣ (-1 : Lambda) ^ q * (jtMatrix (wholeProperRowFlags PQ)
      (wholeProperColFlags PQ)).det := by
    intro h
    rcases neg_one_pow_eq_or Lambda q with e | e <;> rw [e] at h
    · exact hkQ (by simpa using h)
    · exact hkQ (by simpa using h)
  have hDd₀ : pderiv N PB₀.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N ((NB : ℕ) + 1) hNN
      (profile_schur_vars PB₀ NB hNB₀ h)
  have hDd₁ : pderiv N PB₁.schur = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => notMem_rawsBelow N ((NB : ℕ) + 1) hNN
      (profile_schur_vars PB₁ NB hNB₁ h)
  have hcross := Faithful.cross_of_residue_eq hg res hD₀ hD₁ hΘ N hgN hDd₀ hDd₁
    (top_derivative_splice_factor B₀ Q hB₀ hQ PQ PB₀ P₀ hxQ hzQ hxB₀ hzB₀ hxU₀ hzU₀ N NB hN₀ hNB₀)
    (top_derivative_splice_factor B₁ Q hB₁ hQ PQ PB₁ P₁ hxQ hzQ hxB₁ hzB₁ hxU₁ hzU₁ N NB hN₁ hNB₁)
    hsgn d hgd
    (cross_degreeOf_zero NB d hdv (profile_schur_vars PB₀ NB hNB₀) (profile_schur_vars PB₁ NB hNB₁)
      (profile_top_deriv_vars PB₀ NB hNB₀) (profile_top_deriv_vars PB₁ NB hNB₁) rfl rfl)
  have ha₀ := profile_top_derivative_ne_zero PB₀ NB hNB₀
  have ha₁ := profile_top_derivative_ne_zero PB₁ NB hNB₁
  rw [profile_monic_whole_eq_div PB₀ NB hNB₀, profile_monic_whole_eq_div PB₁ NB hNB₁,
    div_eq_div_iff ha₀ ha₁, ← map_mul, ← map_mul]
  congr 1
  rw [mul_comm _ (pderiv NB PB₁.schur), mul_comm _ (pderiv NB PB₀.schur)]
  exact hcross.symm

end Bridge

end SkewRestorationBash
