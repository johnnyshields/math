/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleHprodTop
import SkewRestorationBash.Exit.SingleHprodLift
import SkewRestorationBash.Exit.SingleFaithfulCross
import SkewRestorationBash.Exit.SingleFaithfulBar

/-!
# The cap-product equality from a residue congruence

Two heads `B₀`, `B₁` of one span whose spliced wholes `s_{Q ⋆ B_i}` agree modulo a prime `g` have
equal cap products `R_Q L_{B_i}` through the degrees below the head span.  The congruence is
differentiated at the raws above the seam, where `g` is constant; each derivative is the common top
derivative times a coefficient of `R_Q L_{B_i}`, and the coefficients involve only raws below the
raw in which `g` is positive.
-/

namespace SkewRestorationBash

namespace Hprod

open SkewGluing SkewRibbonPeriod.Response MvPolynomial SkewCofactorIndependence
  SkewCoframeRigidity

theorem coeff_mul_inVars_le {S : Finset ℕ+} (A C : Polynomial LamK) (t : ℕ)
    (hA : ∀ k ≤ t, InVars S (A.coeff k)) (hC : ∀ k ≤ t, InVars S (C.coeff k)) :
    InVars S ((A * C).coeff t) := by
  rw [Polynomial.coeff_mul]
  exact InVars.sum _ fun p hp => by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact (hA p.1 (by omega)).mul (hC p.2 (by omega))

theorem reflected_coeff_inVars {b : ℕ} (B : BetaDiagram (b + 1)) (hB : IsNorm B) (PB : Profile b)
    (hxB : PB.xi = B.row) (hzB : PB.zeta = B.col)
    (hκ : (jtMatrix (wholeProperRowFlags PB) (wholeProperColFlags PB)).det ≠ 0)
    (d₀ : ℕ) (hv : B.row 0 ≤ d₀) (k : ℕ) :
    InVars (rawsBelow d₀) ((profileReflectedCoframe PB).coeff k) := by
  rw [profile_reflected_coframe_eq PB]
  rw [profile_proper_rows B PB hxB, profile_proper_cols B PB hzB] at hκ ⊢
  have hPB0 : PB.xi 0 = B.row 0 := by rw [hxB]
  rw [hPB0]
  exact srcL_coeff_below _ _ _ d₀ hκ
    (fun i => by have := B.row_strictAnti (Fin.succ_pos i); omega)
    (fun j => col_pos_of_norm B hB j) hv k

/-- The cap-product equality. -/
theorem hprod_core {b q : ℕ} (B₀ B₁ : BetaDiagram (b + 1)) (Q : BetaDiagram (q + 1))
    (hB₀ : IsNorm B₀) (hB₁ : IsNorm B₁) (hQ : IsNorm Q)
    (PQ : Profile q) (PB₀ PB₁ : Profile b) (P₀ P₁ : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    (hxB₀ : PB₀.xi = B₀.row) (hzB₀ : PB₀.zeta = B₀.col)
    (hxB₁ : PB₁.xi = B₁.row) (hzB₁ : PB₁.zeta = B₁.col)
    (hxU₀ : P₀.xi = (splice B₀ Q hB₀ hQ).row) (hzU₀ : P₀.zeta = (splice B₀ Q hB₀ hQ).col)
    (hxU₁ : P₁.xi = (splice B₁ Q hB₁ hQ).row) (hzU₁ : P₁.zeta = (splice B₁ Q hB₁ hQ).col)
    (hspan : B₀.row 0 = B₁.row 0) (N : ℕ+) (hN : ((N : ℕ) : ℤ) = Q.row 0 + B₀.row 0)
    {g : Lambda} (hg : Prime g) (hgdvd : g ∣ P₀.schur - P₁.schur)
    (hT : pderiv N P₀.schur = pderiv N P₁.schur) (hTg : ¬ g ∣ pderiv N P₀.schur)
    (d : ℕ+) (d₀ : ℕ) (hd₀ : d₀ ≤ d) (hgd : 1 ≤ g.degreeOf d)
    (hgm : ∀ m : ℕ+, Q.row 0 ≤ (m : ℕ) → pderiv m g = 0)
    (hRQ : ∀ k : ℕ, (k : ℤ) ≤ B₀.row 0 → InVars (rawsBelow d₀) ((profileForwardCoframe PQ).coeff k))
    (hv : B₀.row 0 ≤ d₀)
    (hκB₀ : (jtMatrix (wholeProperRowFlags PB₀) (wholeProperColFlags PB₀)).det ≠ 0)
    (hκB₁ : (jtMatrix (wholeProperRowFlags PB₁) (wholeProperColFlags PB₁)).det ≠ 0)
    (t : ℕ) (htQ : (t : ℤ) ≤ Q.row 0) (htB : (t : ℤ) ≤ B₀.row 0) (htpos : 0 < B₀.row 0) :
    (profileForwardCoframe PQ * profileReflectedCoframe PB₀).coeff t =
      (profileForwardCoframe PQ * profileReflectedCoframe PB₁).coeff t := by
  have hmpos : 0 < (Q.row 0 + B₀.row 0 - t).toNat := by omega
  set m : ℕ+ := ⟨(Q.row 0 + B₀.row 0 - t).toNat, hmpos⟩ with hm_def
  have hmv : ((m : ℕ) : ℤ) = Q.row 0 + B₀.row 0 - t := by
    simp only [hm_def, PNat.mk_coe]; omega
  have hm_le : ((m : ℕ) : ℤ) ≤ Q.row 0 + B₀.row 0 := by omega
  have ht' : (Q.row 0 + B₀.row 0 - ((m : ℕ) : ℤ)).toNat = t := by rw [hmv]; omega
  have hmQ : Q.row 0 ≤ (m : ℕ) := by omega
  have hmB₀ : B₀.row 0 ≤ (m : ℕ) := by omega
  have hmB₁ : B₁.row 0 ≤ (m : ℕ) := by rw [← hspan]; exact hmB₀
  have hP₀ : P₀.xi 0 = Q.row 0 + B₀.row 0 := by rw [hxU₀]; exact splice_span B₀ Q hB₀ hQ
  have hP₁ : P₁.xi 0 = Q.row 0 + B₀.row 0 := by
    rw [hxU₁, splice_span B₁ Q hB₁ hQ, hspan]
  have hN₀ : ((N : ℕ) : ℤ) = P₀.xi 0 := by rw [hP₀]; exact hN
  have hN₁ : ((N : ℕ) : ℤ) = P₁.xi 0 := by rw [hP₁]; exact hN
  have hz₀ := top_derivative_splice_pderiv_zero B₀ Q hB₀ hQ PQ PB₀ P₀ hxQ hzQ hxB₀ hzB₀ hxU₀
    hzU₀ N hN₀ m hmQ hmB₀
  have hz₁ := top_derivative_splice_pderiv_zero B₁ Q hB₁ hQ PQ PB₁ P₁ hxQ hzQ hxB₁ hzB₁ hxU₁
    hzU₁ N hN₁ m hmQ hmB₁
  have hs₀ := pderiv_schur_eq P₀ N hN₀ m hz₀
  have hs₁ := pderiv_schur_eq P₁ N hN₁ m hz₁
  have hg₀ := splice_gradient B₀ Q hB₀ hQ PQ PB₀ P₀ hxQ hzQ hxB₀ hzB₀ hxU₀ hzU₀ m
    (by rw [← hmv] at *; omega) t ht' htQ htB
  have hg₁ := splice_gradient B₁ Q hB₁ hQ PQ PB₁ P₁ hxQ hzQ hxB₁ hzB₁ hxU₁ hzU₁ m
    (by omega) t (by rw [← hspan]; exact ht') htQ (by rw [← hspan]; exact htB)
  have hΔ : iota (pderiv m (P₀.schur - P₁.schur)) = iota (pderiv N P₀.schur) *
      ((profileForwardCoframe PQ * profileReflectedCoframe PB₀).coeff t -
        (profileForwardCoframe PQ * profileReflectedCoframe PB₁).coeff t) := by
    rw [map_sub, map_sub, hs₀, hs₁, hg₀, hg₁, ← hT]; ring
  have hdvd : g ∣ pderiv m (P₀.schur - P₁.schur) :=
    Faithful.dvd_pderiv_of_dvd m (hgm m hmQ) hgdvd
  have hx : InVars (rawsBelow d₀) ((profileForwardCoframe PQ * profileReflectedCoframe PB₀).coeff t -
      (profileForwardCoframe PQ * profileReflectedCoframe PB₁).coeff t) :=
    InVars.sub
      (coeff_mul_inVars_le _ _ t (fun k hk => hRQ k (by omega))
        (fun k _ => reflected_coeff_inVars B₀ hB₀ PB₀ hxB₀ hzB₀ hκB₀ d₀ hv k))
      (coeff_mul_inVars_le _ _ t (fun k hk => hRQ k (by omega))
        (fun k _ => reflected_coeff_inVars B₁ hB₁ PB₁ hxB₁ hzB₁ hκB₁ d₀ (hspan ▸ hv) k))
  have h0 := lift_zero_prime hg d (notMem_rawsBelow d d₀ hd₀) hgd hdvd hTg hx hΔ
  exact sub_eq_zero.mp h0

/-- The two spliced top derivatives agree when the heads have equal wholes and equal monic
quotients: each is `(-1)^q κ_Q` times the head's own top derivative. -/
theorem top_derivative_eq_of_heads {b q : ℕ} (B₀ B₁ : BetaDiagram (b + 1))
    (Q : BetaDiagram (q + 1)) (hB₀ : IsNorm B₀) (hB₁ : IsNorm B₁) (hQ : IsNorm Q)
    (PQ : Profile q) (PB₀ PB₁ : Profile b) (P₀ P₁ : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    (hxB₀ : PB₀.xi = B₀.row) (hzB₀ : PB₀.zeta = B₀.col)
    (hxB₁ : PB₁.xi = B₁.row) (hzB₁ : PB₁.zeta = B₁.col)
    (hxU₀ : P₀.xi = (splice B₀ Q hB₀ hQ).row) (hzU₀ : P₀.zeta = (splice B₀ Q hB₀ hQ).col)
    (hxU₁ : P₁.xi = (splice B₁ Q hB₁ hQ).row) (hzU₁ : P₁.zeta = (splice B₁ Q hB₁ hQ).col)
    (N NB : ℕ+) (hN₀ : ((N : ℕ) : ℤ) = P₀.xi 0) (hN₁ : ((N : ℕ) : ℤ) = P₁.xi 0)
    (hNB₀ : ((NB : ℕ) : ℤ) = PB₀.xi 0) (hNB₁ : ((NB : ℕ) : ℤ) = PB₁.xi 0)
    (hs : PB₀.schur = PB₁.schur) (hs0 : iota PB₀.schur ≠ 0)
    (hχ : profileMonicWhole PB₀ = profileMonicWhole PB₁) :
    pderiv N P₀.schur = pderiv N P₁.schur := by
  have hd₀ := profile_top_derivative_ne_zero PB₀ NB hNB₀
  have hd₁ := profile_top_derivative_ne_zero PB₁ NB hNB₁
  have hder : pderiv NB PB₀.schur = pderiv NB PB₁.schur := by
    have e₀ := profile_monic_whole_eq_div PB₀ NB hNB₀
    have e₁ := profile_monic_whole_eq_div PB₁ NB hNB₁
    have hχ' : iota PB₀.schur / iota (pderiv NB PB₀.schur) =
        iota PB₁.schur / iota (pderiv NB PB₁.schur) := by rw [← e₀, ← e₁]; exact hχ
    have h1 := (div_eq_div_iff hd₀ hd₁).mp hχ'
    have hs' : iota PB₀.schur = iota PB₁.schur := congrArg iota hs
    rw [hs'] at h1 hs0
    apply IsFractionRing.injective Lambda LamK
    exact (mul_left_cancel₀ hs0 h1).symm
  have t₀ := top_derivative_splice B₀ Q hB₀ hQ PQ PB₀ P₀ hxQ hzQ hxB₀ hzB₀ hxU₀ hzU₀ N hN₀
  have t₁ := top_derivative_splice B₁ Q hB₁ hQ PQ PB₁ P₁ hxQ hzQ hxB₁ hzB₁ hxU₁ hzU₁ N hN₁
  have b₀ : pderiv NB PB₀.schur = (-1 : Lambda) ^ b *
      (jtMatrix (wholeProperRowFlags PB₀) (wholeProperColFlags PB₀)).det :=
    SkewRibbonPeriod.pderiv_schur_top PB₀ NB (by rw [PB₀.zeta_last, sub_zero, hNB₀])
  have b₁ : pderiv NB PB₁.schur = (-1 : Lambda) ^ b *
      (jtMatrix (wholeProperRowFlags PB₁) (wholeProperColFlags PB₁)).det :=
    SkewRibbonPeriod.pderiv_schur_top PB₁ NB (by rw [PB₁.zeta_last, sub_zero, hNB₁])
  have hdet : (jtMatrix (wholeProperRowFlags PB₀) (wholeProperColFlags PB₀)).det =
      (jtMatrix (wholeProperRowFlags PB₁) (wholeProperColFlags PB₁)).det := by
    have hsq : ((-1 : Lambda) ^ b) * ((-1 : Lambda) ^ b) = 1 := by
      rw [← mul_pow]; simp
    have := congrArg (fun x => (-1 : Lambda) ^ b * x) (b₀.symm.trans (hder.trans b₁))
    simp only [← mul_assoc, hsq, one_mul] at this
    exact this
  rw [t₀, t₁, hdet]

/-- The cap-product equality from equality of the cleared residues of two spliced heads. -/
theorem hprod_of_residue {F : Type*} [Field F] {b q : ℕ} (B₀ B₁ : BetaDiagram (b + 1))
    (Q : BetaDiagram (q + 1))
    (hB₀ : IsNorm B₀) (hB₁ : IsNorm B₁) (hQ : IsNorm Q)
    (PQ : Profile q) (PB₀ PB₁ : Profile b) (P₀ P₁ : Profile (b + q))
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    (hxB₀ : PB₀.xi = B₀.row) (hzB₀ : PB₀.zeta = B₀.col)
    (hxB₁ : PB₁.xi = B₁.row) (hzB₁ : PB₁.zeta = B₁.col)
    (hxU₀ : P₀.xi = (splice B₀ Q hB₀ hQ).row) (hzU₀ : P₀.zeta = (splice B₀ Q hB₀ hQ).col)
    (hxU₁ : P₁.xi = (splice B₁ Q hB₁ hQ).row) (hzU₁ : P₁.zeta = (splice B₁ Q hB₁ hQ).col)
    (hspan : B₀.row 0 = B₁.row 0) (N NB : ℕ+) (hN : ((N : ℕ) : ℤ) = Q.row 0 + B₀.row 0)
    (hNB₀ : ((NB : ℕ) : ℤ) = PB₀.xi 0) (hNB₁ : ((NB : ℕ) : ℤ) = PB₁.xi 0)
    {g : Lambda} (hg : Prime g) (res : Faithful.Residue (F := F) g)
    (hs : PB₀.schur = PB₁.schur) (hs0 : iota PB₀.schur ≠ 0)
    (hχ : profileMonicWhole PB₀ = profileMonicWhole PB₁) (hD : ¬ g ∣ PB₀.schur)
    (hΘ : res.bar P₀.schur / res.bar PB₀.schur = res.bar P₁.schur / res.bar PB₁.schur)
    (hTg : ¬ g ∣ pderiv N P₀.schur)
    (d : ℕ+) (d₀ : ℕ) (hd₀ : d₀ ≤ d) (hgd : 1 ≤ g.degreeOf d)
    (hgm : ∀ m : ℕ+, Q.row 0 ≤ (m : ℕ) → pderiv m g = 0)
    (hRQ : ∀ k : ℕ, (k : ℤ) ≤ B₀.row 0 → InVars (rawsBelow d₀) ((profileForwardCoframe PQ).coeff k))
    (hv : B₀.row 0 ≤ d₀)
    (hκB₀ : (jtMatrix (wholeProperRowFlags PB₀) (wholeProperColFlags PB₀)).det ≠ 0)
    (hκB₁ : (jtMatrix (wholeProperRowFlags PB₁) (wholeProperColFlags PB₁)).det ≠ 0)
    (t : ℕ) (htQ : (t : ℤ) ≤ Q.row 0) (htB : (t : ℤ) ≤ B₀.row 0) (htpos : 0 < B₀.row 0) :
    (profileForwardCoframe PQ * profileReflectedCoframe PB₀).coeff t =
      (profileForwardCoframe PQ * profileReflectedCoframe PB₁).coeff t := by
  have hP₀ : P₀.xi 0 = Q.row 0 + B₀.row 0 := by rw [hxU₀]; exact splice_span B₀ Q hB₀ hQ
  have hP₁ : P₁.xi 0 = Q.row 0 + B₀.row 0 := by
    rw [hxU₁, splice_span B₁ Q hB₁ hQ, hspan]
  have hN₀ : ((N : ℕ) : ℤ) = P₀.xi 0 := by rw [hP₀]; exact hN
  have hN₁ : ((N : ℕ) : ℤ) = P₁.xi 0 := by rw [hP₁]; exact hN
  have hT := top_derivative_eq_of_heads B₀ B₁ Q hB₀ hB₁ hQ PQ PB₀ PB₁ P₀ P₁ hxQ hzQ hxB₀ hzB₀
    hxB₁ hzB₁ hxU₀ hzU₀ hxU₁ hzU₁ N NB hN₀ hN₁ hNB₀ hNB₁ hs hs0 hχ
  have hD' : res.bar PB₀.schur ≠ 0 := fun h => hD ((res.ker _).mp h)
  have hD1 : res.bar PB₁.schur = res.bar PB₀.schur := by rw [hs]
  rw [hD1, div_left_inj' hD'] at hΘ
  have hgdvd : g ∣ P₀.schur - P₁.schur := (res.ker _).mp (by rw [map_sub, hΘ, sub_self])
  exact hprod_core B₀ B₁ Q hB₀ hB₁ hQ PQ PB₀ PB₁ P₀ P₁ hxQ hzQ hxB₀ hzB₀ hxB₁ hzB₁ hxU₀ hzU₀
    hxU₁ hzU₁ hspan N hN hg hgdvd hT hTg d d₀ hd₀ hgd hgm hRQ hv hκB₀ hκB₁ t htQ htB htpos

end Hprod

end SkewRestorationBash
