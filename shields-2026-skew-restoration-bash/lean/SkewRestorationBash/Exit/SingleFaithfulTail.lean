/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulMonicEq
import SkewRestorationBash.Exit.SingleFaithfulMonic
import SkewRestorationBash.Exit.HalfSpanRecognition
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Injectivity on positive heads from residue equality

Two connected heads of one span whose spliced responses have equal cleared residues are equal up
to translation: the residue gives equal monic quotients, hence equal wholes and one row count; the
cap-product equality below the span, cancelled against the forward coframe of the context, gives
equal reflected coframes below the span, and half-span recognition applied to the rotated heads
returns the heads.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response MvPolynomial Hprod
  SkewCofactorIndependence SkewCoframeRigidity

theorem forward_coeff_zero {r : ℕ} (P : SkewGluing.Profile r) :
    (profileForwardCoframe P).coeff 0 = 1 := by
  unfold profileForwardCoframe srcR
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one_zero]
  have : ∀ j : Fin r, ((Polynomial.C (srcU (wholeProperRowFlags P) (wholeProperColFlags P) j) *
      Polynomial.X ^ (wholeProperColFlags P j).toNat).coeff 0 = 0) := fun j => by
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have h1 : P.zeta (Fin.last r) < P.zeta j.castSucc :=
      P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at h1
    change ¬ (0 = (P.zeta j.castSucc).toNat)
    omega
  simp [this]

/-- Injectivity on positive heads from equality of the cleared residues of the spliced
responses. -/
theorem theta_injective_of_residue {F : Type*} [Field F] {q r₀ r₁ : ℕ} (B₀ B₁ : Diagram)
    (h₀ : IsConnectedSkew B₀) (h₁ : IsConnectedSkew B₁) (hS : span B₀ = span B₁)
    (PB₀ : Profile r₀) (PB₁ : Profile r₁) (hc₀ : cellProfile B₀ = ⟨r₀, PB₀⟩)
    (hc₁ : cellProfile B₁ = ⟨r₁, PB₁⟩)
    (Q : BetaDiagram (q + 1)) (hQ : IsNorm Q) (PQ : Profile q)
    (hxQ : PQ.xi = Q.row) (hzQ : PQ.zeta = Q.col)
    (P₀ : Profile (r₀ + q)) (P₁ : Profile (r₁ + q))
    (hxU₀ : P₀.xi = (splice (profileBetaDiagram PB₀) Q (profileBetaDiagram_isNorm PB₀) hQ).row)
    (hzU₀ : P₀.zeta = (splice (profileBetaDiagram PB₀) Q (profileBetaDiagram_isNorm PB₀) hQ).col)
    (hxU₁ : P₁.xi = (splice (profileBetaDiagram PB₁) Q (profileBetaDiagram_isNorm PB₁) hQ).row)
    (hzU₁ : P₁.zeta = (splice (profileBetaDiagram PB₁) Q (profileBetaDiagram_isNorm PB₁) hQ).col)
    (N NB : ℕ+) (hN₀ : ((N : ℕ) : ℤ) = P₀.xi 0) (hN₁ : ((N : ℕ) : ℤ) = P₁.xi 0)
    (hNB₀ : ((NB : ℕ) : ℤ) = PB₀.xi 0) (hNB₁ : ((NB : ℕ) : ℤ) = PB₁.xi 0)
    {g : Lambda} (hg : Prime g) (res : Faithful.Residue (F := F) g)
    (hD₀ : ¬ g ∣ PB₀.schur) (hD₁ : ¬ g ∣ PB₁.schur)
    (hΘ : res.bar P₀.schur / res.bar PB₀.schur = res.bar P₁.schur / res.bar PB₁.schur)
    (hgN : pderiv N g = 0)
    (hkQ : ¬ g ∣ (jtMatrix (wholeProperRowFlags PQ) (wholeProperColFlags PQ)).det)
    (hTg : ¬ g ∣ pderiv N P₀.schur)
    (d : ℕ+) (hgd : 1 ≤ g.degreeOf d) (hdv : (NB : ℕ) ≤ d)
    (d₀ : ℕ) (hd₀ : d₀ ≤ d)
    (hgm : ∀ m : ℕ+, Q.row 0 ≤ (m : ℕ) → pderiv m g = 0)
    (hRQ : ∀ k : ℕ, (k : ℤ) ≤ PB₀.xi 0 → InVars (rawsBelow d₀) ((profileForwardCoframe PQ).coeff k))
    (hv : PB₀.xi 0 ≤ d₀) (hvQ : PB₀.xi 0 ≤ Q.row 0) :
    ∃ u, B₀ = translate u B₁ := by
  have hχ := monic_eq_of_residue (profileBetaDiagram PB₀) (profileBetaDiagram PB₁) Q
    (profileBetaDiagram_isNorm PB₀) (profileBetaDiagram_isNorm PB₁) hQ PQ PB₀ PB₁ P₀ P₁ hxQ hzQ
    rfl rfl rfl rfl hxU₀ hzU₀ hxU₁ hzU₁ N NB hN₀ hN₁ hNB₀ hNB₁ hg res hD₀ hD₁ hΘ hgN hkQ d hgd hdv
  have hχ' : profileMonicWhole (cellProfile B₀).2 = profileMonicWhole (cellProfile B₁).2 := by
    rw [hc₀, hc₁]; exact hχ
  have hwhole := (monic_whole_eq_iff_cellSchur_eq h₀ h₁ hS).mp hχ'
  have hschur : PB₀.schur = PB₁.schur := by
    rw [cellSchur_of_isConnectedSkew h₀, cellSchur_of_isConnectedSkew h₁, hc₀, hc₁] at hwhole
    exact hwhole
  have hr : r₀ = r₁ := profile_r_eq_of_schur_eq PB₀ PB₁ hschur
  subst hr
  have hxi₀ : (span B₀ : ℤ) = PB₀.xi 0 := by
    have := SkewRibbonPeriod.span_eq_xi_zero h₀
    rw [hc₀] at this; exact this
  have hxi₁ : (span B₁ : ℤ) = PB₁.xi 0 := by
    have := SkewRibbonPeriod.span_eq_xi_zero h₁
    rw [hc₁] at this; exact this
  have hxx : PB₀.xi 0 = PB₁.xi 0 := by rw [← hxi₀, ← hxi₁, hS]
  have hpos : 0 < span B₀ := by exact_mod_cast SkewGluing.span_pos h₀
  have hP₀ : P₀.xi 0 = Q.row 0 + PB₀.xi 0 := by
    rw [hxU₀]; exact splice_span (profileBetaDiagram PB₀) Q (profileBetaDiagram_isNorm PB₀) hQ
  have hN : ((N : ℕ) : ℤ) = Q.row 0 + (profileBetaDiagram PB₀).row 0 := by rw [hN₀, hP₀]; rfl
  have hs0 : iota PB₀.schur ≠ 0 := by
    apply iota_ne_zero
    rintro h
    exact hD₀ (h ▸ dvd_zero g)
  have hκ₀ : (jtMatrix (wholeProperRowFlags PB₀) (wholeProperColFlags PB₀)).det ≠ 0 :=
    SkewRibbonPeriod.kappa_ne_zero_profile PB₀
  have hκ₁ : (jtMatrix (wholeProperRowFlags PB₁) (wholeProperColFlags PB₁)).det ≠ 0 :=
    SkewRibbonPeriod.kappa_ne_zero_profile PB₁
  have hprod : ∀ k < span B₀, (profileForwardCoframe PQ * profileReflectedCoframe PB₀).coeff k =
      (profileForwardCoframe PQ * profileReflectedCoframe PB₁).coeff k := by
    intro k hk
    refine hprod_of_residue (profileBetaDiagram PB₀) (profileBetaDiagram PB₁) Q
      (profileBetaDiagram_isNorm PB₀) (profileBetaDiagram_isNorm PB₁) hQ PQ PB₀ PB₁ P₀ P₁ hxQ hzQ
      rfl rfl rfl rfl hxU₀ hzU₀ hxU₁ hzU₁ hxx N NB hN hNB₀ hNB₁ hg res hschur hs0 hχ hD₀ hΘ hTg
      d d₀ hd₀ hgd hgm hRQ hv hκ₀ hκ₁ k (by omega) (by omega) (by omega)
  have hc := Faithful.cancel_coframe (forward_coeff_zero PQ) (span B₀) hprod
  have trunc : SkewRibbonPeriod.TruncEq (span B₀) (cellPhysicalCoframe (rotate B₀)) (cellPhysicalCoframe (rotate B₁)) := by
    intro k hk
    have e₀ := (no_tail_intrinsic_coframe_pair B₀ h₀).2
    have e₁ := (no_tail_intrinsic_coframe_pair B₁ h₁).2
    rw [hc₀] at e₀
    rw [hc₁] at e₁
    rw [← e₀, ← e₁]
    exact hc k hk
  exact half_span_recognition_upper h₀ h₁ hwhole (m := span B₀) (by omega) trunc

end Bridge

end SkewRestorationBash
