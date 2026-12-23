-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/OrdinaryPSideProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/OrdinaryPSideProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/OrdinaryPSideProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.EmptyPSideProof
import SkewRibbonRecognition.Comparison.OrdinaryGIntercept
import SkewRibbonRecognition.Cofaces.OrdinaryGRelation

/-!
# The `P`-side of an active ordinary entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: at an active ordinary
entry `A_{pg} = q` with `s + t = v`, `Ψ`, and a clock-free `F_0` at `g`, the first response at the
denominator input `g` is `-q x_p`; evaluated at the fine point it reads `P*_p = -q P_p` for the
half-turn, and `p` is not a row of `J*`.

* `ordinary_active_P_relation`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod Matrix

theorem ordinary_active_P_relation {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hW : L.μ.W.Nonempty)
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hΨ : OrdinaryMarkCofactorEq)
    (σ : Fin (landingRows L).card) (hsh : OrdinaryShape L s t σ)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hg1 : (L.μ.width : ℤ) < g.val - L.δ)
    (hsum : (s : ℤ) + t = L.μ.width)
    (hclock : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0 →
      partialField (clockCoord L s) (fineF L t L.μ.period.toNat s L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) 0 (.inr g)) = 0)
    (q : ℚ) (hq : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g)
      = (q : CoordField (LandingCoords L))) (hq0 : q ≠ 0) :
    (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ p.val) ∧
      cofaceP (cellProfile L.μ.rotate.E).2 p.val =
        -(q : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 p.val := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hph' : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph⟩
  set P := (cellProfile L.μ.E).2 with hP
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  have hN : P.xi 0 = L.μ.period + L.μ.width := by
    rw [← Comparison.span_eq_xi_zero hJ]; exact hsp
  obtain ⟨hp0, hpX, hpN, hvp, jk, hjk, hvg⟩ := ordinary_active_index L hW p g
  have hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 := by
    rw [hq]; exact_mod_cast hq0
  have hline := active_line_branchH hb hcur hca hph' σ p g hne
  obtain ⟨hr1, -⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  have hline' : p.val + g.val = s + L.μ.period + L.δ + t := by
    rw [hrz, hpz, hgz] at hline; omega
  -- whole data and intercept
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcurW := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hca hph' μ hμ hfirst hcurW
  obtain ⟨hA1, -⟩ := ordinary_landing_facts Hb.o hca hph' μ hμ hfirst hcurW
  have hm := fineMates_of_hasPhases hca hph'
  have hM : 2 ≤ L.M := by have := L.span_ge; exact le_trans (by norm_num) this
  have hp' : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + L.δ ≠ 0 := by
    rw [hrz, hgz]; omega
  have hint := ordinaryGInterceptZero (L := L) (s := s) (t := t) σ d hm hM hA1 g hp'
    (hclock hp')
  have hFg : landingF₁ L s t σ (.inr g) = ((-q : ℚ) : CoordField (LandingCoords L)) *
      coordElt (landingPC L p) := by
    rw [sub_eq_zero] at hint
    rw [hint, Fintype.sum_sum_type]
    have hGG : ∀ g' : OutsideG L.μ.E L.μ.width,
        firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0 :=
      fun g' => hsh.2.1 g g'
    simp only [hGG, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single p]
    · have := hsh.2.2.1 (.inr g) (.inl p)
      simp only [outsideCoord, Sum.elim_inl]
      rw [this, hq]
      push_cast; ring
    · intro p' _ hp'ne
      have h0 : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p') (.inr g)
          = 0 := by
        by_contra hne'
        have hl' := active_line_branchH hb hcur hca hph' σ p' g hne'
        apply hp'ne
        apply Subtype.ext
        have hp'z : ((p'.val.toNat : ℕ) : ℤ) = p'.val :=
          Int.toNat_of_nonneg (by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p'.2).1).1; omega)
        omega
      rw [hsh.2.2.1 (.inr g) (.inl p'), h0]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the fine point
  obtain ⟨c, hcdef, hcG, hgt, hcR, hc0, hal⟩ := fine_point_ordinaryH' (L := L) hca hph'
  set ev : CoordPoly L →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  have hagree : ∀ m < P.xi 0, pointAlphabet c s t m = hΛ m := by
    intro m hm'
    by_cases hm0 : 0 ≤ m
    · have := hal m hm0 (by rw [Comparison.span_eq_xi_zero hJ]; omega)
      simpa using this
    · unfold pointAlphabet hΛ
      rw [if_pos (by omega)]; simp [hh_of_neg (not_le.mp hm0)]
  have hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 := by
    rw [hevX]; simpa using hc0
  have hD : (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s t)
      (properRows P.rotate) (properCols P.rotate)).det ≠ 0 := by
    rw [hevX]
    have : jtK (pointAlphabet c s t) (properRows P.rotate) (properCols P.rotate) =
        jtK hΛ (properRows P.rotate) (properCols P.rotate) := by
      ext i j
      simp only [jtK, Matrix.of_apply]
      refine hagree _ ?_
      have h1 : properRows P.rotate i < P.rotate.xi 0 := P.rotate.xi_strictAnti (Fin.succ_pos i)
      have h2 : 0 ≤ properCols P.rotate j := by
        simp only [properCols]
        have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
        rw [Profile.zeta_last] at this; exact this
      have hr0 : P.rotate.xi 0 = P.xi 0 := by
        rw [Profile.xi_rotate]; simp [Profile.zeta_last]
      omega
    rw [this, jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.rotate.zeta_le_xi_succ i)
  have hc' : ∀ x : ℚ, algebraMap (CoordPoly L) (CoordField (LandingCoords L))
      (algebraMap ℚ (CoordPoly L) x) = (x : CoordField (LandingCoords L)) := fun x =>
    congrArg (fun f => f x) <| RingHom.ext_rat
      ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
        (algebraMap ℚ (CoordPoly L))) (Rat.castHom _)
  have hpq : landingF₁ L ((s : ℤ)).toNat ((t : ℤ)).toNat σ (.inr g) =
      algebraMap _ (CoordField (LandingCoords L))
        (algebraMap ℚ (CoordPoly L) (-q) * MvPolynomial.X (landingPC L p)) /
      algebraMap _ (CoordField (LandingCoords L)) (1 : CoordPoly L) := by
    simp only [Int.toNat_natCast]
    rw [map_one, div_one, map_mul, hc', hFg]; rfl
  have hval := landingF₁_inr_ordinary_evalH (L := L) hca hph' σ g hg1 ev hG hD _ 1 hpq one_ne_zero
  rw [hevX, map_one, mul_one] at hval
  simp only [Int.toNat_natCast] at hval
  have hd : 0 < g.val - L.δ := by omega
  have hθ : ordThetaPoint (pointAlphabet c s t) P (g.val - L.δ) =
      cofaceP P.rotate p.val := by
    rw [ordThetaPoint_congr _ hΛ P _ hd hagree, ordThetaPoint_hΛ_eq_cofaceP_rotate]
    congr 1; omega
  have hnorm := hnorm_of_cofactorEq (L := L) hca hW hph (hΨ L.μ s t hl hca hph hW hsum)
  have hcf : cfK (pointAlphabet c s t) P (L.μ.period + s) = gfullK hΛ P t := by
    rw [cfK_congr_lt _ hΛ P hagree, hnorm]
  have hgt0 : gfullK hΛ P t ≠ 0 := by simpa using hgt
  have hcp : c (landingPC L p) = cofaceP P p.val / gfullK hΛ P t := by
    rw [hcdef, cofaceP_eq_gfull_sum]
    show finePco L hΛ _ p.val = _
    unfold finePco
    rw [Finset.sum_div]
    refine Finset.sum_congr (by ext y; simp [Comparison.betaY, hP]) fun y _ => ?_
    simp only [hP]
    ring
  have hevp : ev (algebraMap ℚ (CoordPoly L) (-q) * MvPolynomial.X (landingPC L p)) =
      ((-q : ℚ) : FractionRing Lambda) * (cofaceP P p.val / gfullK hΛ P t) := by
    have h1 : ev (algebraMap ℚ (CoordPoly L) (-q)) = ((-q : ℚ) : FractionRing Lambda) :=
      eq_ratCast (ev.comp (algebraMap ℚ (CoordPoly L))) (-q)
    have h2 : ev (MvPolynomial.X (landingPC L p)) = c (landingPC L p) := by simp [hev]
    rw [map_mul, h1, h2, hcp]
  rw [hθ, hcf, hevp] at hval
  have hval' : cofaceP P.rotate p.val = ((-q : ℚ) : FractionRing Lambda) * cofaceP P p.val := by
    rw [hval]; field_simp
  have hPne : cofaceP P p.val ≠ 0 := cofaceP_ne_zero P p.val hp0 hpX hpN
  have hrot := rotate_profile_facts hJ p.val
  rw [MarkedInner.rotate_E]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨x', hx'⟩ := hrot.1.mp ⟨x, hx⟩
    by_cases h0 : x' = 0
    · subst h0
      have : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate]; simp [Profile.zeta_last]
      have hx0 : p.val = P.rotate.xi 0 := hx'.symm
      omega
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h0
      have hz := cofaceP_row_zero P.rotate k
      rw [hx', hval'] at hz
      exact mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr (by exact_mod_cast hq0)) hPne hz
  · rw [hrot.2, hval']; push_cast; ring

end SkewRibbonRecognition
