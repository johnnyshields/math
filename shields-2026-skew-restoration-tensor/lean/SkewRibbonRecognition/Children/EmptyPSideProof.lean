-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/EmptyPSideProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/EmptyPSideProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/EmptyPSideProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.EmptyFirstResponseCur
import SkewRibbonRecognition.Comparison.EmptyGIntercept
import SkewRibbonRecognition.Cofaces.FinePointExistsHPt
import SkewRibbonRecognition.Cofaces.ThetaPointCofaceP
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueGH
import SkewRibbonRecognition.Boundary.TerminalCore

/-!
# The `P`-side of an active empty entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`, empty finer:
`EmptyPSide`.  At an active entry `A_{pg} = q` the first response at the denominator input `g` is
`-q x_p` (its intercept vanishes, the matrix is skew, and the weight line leaves `p` as the only
active partner of `g`); evaluated at the fine point it reads `P*_p = -q P_p`, and since `P_p ≠ 0`
at a missing row, `p` is not a row of `J*`.

* `emptyPSide_proved`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod Matrix

theorem rotate_profile_facts {D : Diagram} (hD : IsConnectedSkew D) (a : ℤ) :
    ((∃ x, (cellProfile (SkewGluing.rotate D)).2.xi x = a) ↔
      (∃ x, (cellProfile D).2.rotate.xi x = a)) ∧
    cofaceP (cellProfile (SkewGluing.rotate D)).2 a = cofaceP (cellProfile D).2.rotate a := by
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile D).1, (cellProfile D).2.rotate⟩ →
      ((∃ x, Q.2.xi x = a) ↔ (∃ x, (cellProfile D).2.rotate.xi x = a)) ∧
        cofaceP Q.2 a = cofaceP (cellProfile D).2.rotate a := by
    rintro _ rfl; exact ⟨Iff.rfl, rfl⟩
  exact key _ (cellProfile_rotate hD)

theorem ordThetaPoint_congr {n : ℕ} (hk hk' : ℤ → FractionRing Lambda) (P : Profile n) (d : ℤ)
    (hd : 0 < d) (h : ∀ m < P.xi 0, hk m = hk' m) :
    ordThetaPoint hk P d = ordThetaPoint hk' P d := by
  unfold ordThetaPoint
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  have hle : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  rw [cfK_congr_lt hk hk' P h, h _ (by omega)]

theorem emptyPSide_proved : EmptyPSide := by
  classical
  intro n F H χ ψ L hb hcur hW σ hsh p g q hq hq0
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hca := (show L.μ.IsLegalEmpty from ⟨hl, hW⟩).case_a
  have hmix : ¬ L.μ.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
  have hph' : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := emptyPhases (L := L) hW
  have hw0 := emptyWidth (L := L) hW
  have hwz : (L.μ.width : ℤ) = 0 := by rw [hw0]; rfl
  have hsp := emptySpan (L := L) hca hW
  set P := (cellProfile L.μ.E).2 with hP
  have hN : P.xi 0 = L.μ.period := by
    rw [← Comparison.span_eq_xi_zero hJ]; exact hsp
  obtain ⟨hp0, hpX, hpN, -⟩ := empty_active_index hW p g
  obtain ⟨-, -, -, jk, -, hg0⟩ := empty_active_index hW p g
  have hgr := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).2
  have hpr := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).2
  have hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L 0 0 σ) (.inl p) (.inr g) ≠ 0 := by
    rw [hq]; exact_mod_cast hq0
  have hline := active_line_branchH hb hcur hca hph' σ p g hne
  obtain ⟨hr1, -⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = -(L.w : ℤ) := by unfold LandingData.δ; rw [hwz]; ring
  have hwn : (0 : ℤ) ≤ L.w := by positivity
  have hpz : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hgz : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg (by omega)
  simp only [Nat.cast_zero, zero_add] at hline
  have hline' : p.val + g.val = L.μ.period + L.δ := by rw [← hpz, ← hgz, ← hrz]; omega
  -- the whole data
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcur hca hph'
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcurW := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hca hph' μ hμ hfirst hcurW
  obtain ⟨hA1, -⟩ := ordinary_landing_facts Hb.o hca hph' μ hμ hfirst hcurW
  have hm := fineMates_of_hasPhases hca hph'
  have hM : 2 ≤ L.M := by have := L.span_ge; exact le_trans (by norm_num) this
  -- the intercept
  have hint := emptyGInterceptZero (L := L) (s := 0) (t := 0) hw0 rfl rfl σ d hm hM hA1 g
    (by rw [hgz]; omega) (by rw [hgz, hrz]; simp only [Nat.cast_zero]; omega)
  -- the sum
  have hFg : landingF₁ L 0 0 σ (.inr g) = ((-q : ℚ) : CoordField (LandingCoords L)) *
      coordElt (landingPC L p) := by
    rw [sub_eq_zero] at hint
    rw [hint, Fintype.sum_sum_type]
    have hGG : ∀ g' : OutsideG L.μ.E L.μ.width,
        firstMatrix (landingPC L) (landingGC L) (landingF₁ L 0 0 σ) (.inr g) (.inr g') = 0 :=
      fun g' => hsh.2.1 g g'
    simp only [hGG, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single p]
    · have := hsh.2.2.1 (.inr g) (.inl p)
      simp only [outsideCoord, Sum.elim_inl]
      rw [this, hq]
      push_cast; ring
    · intro p' _ hp'
      have h0 : firstMatrix (landingPC L) (landingGC L) (landingF₁ L 0 0 σ) (.inl p') (.inr g)
          = 0 := by
        by_contra hne'
        have hl' := active_line_branchH hb hcur hca hph' σ p' g hne'
        simp only [Nat.cast_zero, zero_add] at hl'
        apply hp'
        apply Subtype.ext
        have hp'z : ((p'.val.toNat : ℕ) : ℤ) = p'.val :=
          Int.toNat_of_nonneg (by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp p'.2).1).1; omega)
        omega
      rw [hsh.2.2.1 (.inr g) (.inl p'), h0]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the fine point
  obtain ⟨c, hcdef, hcG, hgt, hcR, hc0, hal⟩ := fine_point_ordinaryH' (L := L) hca hph'
  simp only [Int.toNat_natCast] at hcdef hal hc0 hcG
  set Gp : ℤ → FractionRing Lambda := fun y => gfullK hΛ P y / gfullK hΛ P ((0 : ℕ) : ℤ) with hGp
  have hGp1 : ∀ y, Gp y = gfullK hΛ P y := fun y => by
    simp [hGp, gfullK_zero]
  have hdetP : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  set ev : CoordPoly L →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  have hagree : ∀ m < P.xi 0, pointAlphabet c 0 0 m = hΛ m := by
    intro m hm
    by_cases hm0 : 0 ≤ m
    · exact hal m hm0 (by rw [Comparison.span_eq_xi_zero hJ |>.symm.symm] at *; omega)
    · unfold pointAlphabet hΛ
      rw [if_pos (by omega)]; simp [hh_of_neg (not_le.mp hm0)]
  have hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) 0 0).coeff 0 ≠ 0 := by
    rw [hevX]; exact hc0
  have hD : (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) 0 0)
      (properRows P.rotate) (properCols P.rotate)).det ≠ 0 := by
    rw [hevX]
    have : jtK (pointAlphabet c 0 0) (properRows P.rotate) (properCols P.rotate) =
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
  have hg1 : (L.μ.width : ℤ) < g.val - L.δ := by omega
  have hpq : landingF₁ L ((0 : ℕ) : ℤ).toNat ((0 : ℕ) : ℤ).toNat σ (.inr g) =
      algebraMap _ (CoordField (LandingCoords L))
        (algebraMap ℚ (CoordPoly L) (-q) * MvPolynomial.X (landingPC L p)) /
      algebraMap _ (CoordField (LandingCoords L)) (1 : CoordPoly L) := by
    simp only [Int.toNat_natCast]
    rw [map_one, div_one, map_mul, hc', hFg]; rfl
  have hval := landingF₁_inr_ordinary_evalH (L := L) hca hph' σ g hg1 ev hG hD _ 1 hpq one_ne_zero
  rw [hevX, map_one, mul_one] at hval
  simp only [Int.toNat_natCast] at hval
  have hd : 0 < g.val - L.δ := by omega
  have hθ : ordThetaPoint (pointAlphabet c 0 0) P (g.val - L.δ) =
      cofaceP (cellProfile L.μ.E).2.rotate p.val := by
    rw [ordThetaPoint_congr _ hΛ P _ hd hagree, ordThetaPoint_hΛ_eq_cofaceP_rotate]
    congr 1; omega
  have hcf : cfK (pointAlphabet c 0 0) P (L.μ.period + ((0 : ℕ) : ℤ)) = 1 := by
    rw [show L.μ.period + ((0 : ℕ) : ℤ) = P.xi 0 by rw [hN]; simp, cfK_xi_zero]
  have hcp : c (landingPC L p) = cofaceP P p.val := by
    rw [hcdef, cofaceP_eq_gfull_sum]
    show finePco L hΛ _ p.val = _
    unfold finePco
    refine Finset.sum_congr (by ext y; simp [Comparison.betaY, hP]) fun y _ => ?_
    rw [hGp1]
  have hevp : ev (algebraMap ℚ (CoordPoly L) (-q) * MvPolynomial.X (landingPC L p)) =
      ((-q : ℚ) : FractionRing Lambda) * cofaceP P p.val := by
    have h1 : ev (algebraMap ℚ (CoordPoly L) (-q)) = ((-q : ℚ) : FractionRing Lambda) :=
      eq_ratCast (ev.comp (algebraMap ℚ (CoordPoly L))) (-q)
    have h2 : ev (MvPolynomial.X (landingPC L p)) = c (landingPC L p) := by simp [hev]
    rw [map_mul, h1, h2, hcp]
  rw [hθ, hcf, hevp, mul_one] at hval
  have hPne : cofaceP P p.val ≠ 0 :=
    cofaceP_ne_zero P p.val hp0 hpX (by omega)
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
      rw [hx', hval] at hz
      exact mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr (by exact_mod_cast hq0)) hPne hz
  · rw [hrot.2, hval]; push_cast; ring

/-- **`thm:recognition`** with the empty first response proved: the empty side takes no hypothesis
beyond the shared landing inputs. -/
theorem recognition_combined_curI (hΨ : OrdinaryMarkCofactorEq)
    (hH : LandingHNonzeroInputK) (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curH hΨ emptyPSide_proved hH hOF hS hM hPS hMFA hMCA

end SkewRibbonRecognition
