-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSignMulH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairSignMul
import SkewRibbonRecognition.Cofaces.OrdinaryPairLinearPt
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueH
import SkewRibbonRecognition.Cofaces.FinePointExistsH

/-!
# The active entry of the first matrix against the left coframe, at phases of either kind

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: `ordinary_PG_linear_point`
and `firstMatrix_active_mul_cf` for phases of either kind (`HasPhases`), the empty finer included.

* `ordinary_PG_linear_point_anyPhase`, `firstMatrix_active_mul_cfH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Lin

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

theorem ordinary_PG_linear_point_anyPhase (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s.toNat t.toNat σ)
    (hrat : ∀ g : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L)))
    (hZ : OrdinaryInterceptZero L s.toNat t.toNat σ p) :
    ∃ q : OutsideG L.μ.E L.μ.width → ℚ,
      (∀ g, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p)
        (.inr g) = (q g : CoordField (LandingCoords L))) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) =
          (∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) * ev (MvPolynomial.X (landingGC L g))) *
            cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
              (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  obtain ⟨hPP, -, -, hrem⟩ := hsh
  choose q hq using hrat
  refine ⟨q, hq, fun {K} _ ev hG hD => ?_⟩
  have hsum : ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ)
        (.inl p) j * outsideCoord (landingPC L) (landingGC L) j =
      ∑ g, (q g : CoordField (LandingCoords L)) *
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (MvPolynomial.X (landingGC L g)) := by
    rw [Fintype.sum_sum_type]
    simp only [hPP, zero_mul, Finset.sum_const_zero, zero_add, hq, outsideCoord, Sum.elim_inr]
    rfl
  have hR := hZ
  unfold OrdinaryInterceptZero at hR
  have hF : landingF₁ L s.toNat t.toNat σ (.inl p) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (∑ g, algebraMap ℚ (CoordPoly L) (q g) * MvPolynomial.X (landingGC L g)) /
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) 1 := by
    have hc' : ∀ x : ℚ, algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (algebraMap ℚ (CoordPoly L) x) = (x : CoordField (LandingCoords L)) := fun x =>
      congrArg (fun f => f x) <| RingHom.ext_rat
        ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
          (algebraMap ℚ (CoordPoly L))) (Rat.castHom _)
    rw [map_one, div_one, map_sum]
    simp only [map_mul, hc']
    have := sub_eq_zero.mp hR
    rw [this, hsum]
  have h := landingF₁_inl_ordinary_evalH hc hph σ p hb1 hb2 hxX ev hG hD
    (∑ g, algebraMap ℚ (CoordPoly L) (q g) * MvPolynomial.X (landingGC L g)) 1 hF one_ne_zero
  rw [map_one, mul_one, map_sum] at h
  simp only [map_mul] at h
  exact h

end Lin

section Mul

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

theorem firstMatrix_active_mul_cfH (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s.toNat t.toNat σ)
    (hrat : ∀ g : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L)))
    (hZ : OrdinaryInterceptZero L s.toNat t.toNat σ p)
    (hunique : ∀ g' : OutsideG L.μ.E L.μ.width, g' ≠ g →
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g')
        = 0)
    (jk jk' : Fin (cellProfile L.μ.E).1) (σ' : ℚ)
    (hjk : properCols (cellProfile L.μ.E).2 jk = g.val)
    (hjk' : properCols (cellProfile L.μ.E).2.rotate jk' =
      (cellProfile L.μ.E).2.xi 0 - (p.val - L.δ))
    (hpair : cofaceG (cellProfile L.μ.E).2.rotate jk' = (σ' : FractionRing Lambda) *
      cofaceG (cellProfile L.μ.E).2 jk)
    :
    ∃ q : ℚ, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p)
      (.inr g) = (q : CoordField (LandingCoords L)) ∧
      (q : FractionRing Lambda) * cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) =
        -(σ' : FractionRing Lambda) * gfullK hΛ (cellProfile L.μ.E).2 t := by
  classical
  obtain ⟨q, hq, hpt⟩ := ordinary_PG_linear_point_anyPhase hc hph σ p hb1 hb2 hxX hsh hrat hZ
  obtain ⟨c, hcG, hgt, hcR, hc0, hal⟩ := fine_point_ordinaryH hc hph
  set P := (cellProfile L.μ.E).2 with hP
  set ev : CoordPoly L →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hN : (span L.μ.E : ℤ) = P.xi 0 := span_eq_xi_zero hJ
  have hagree : ∀ m < P.xi 0, pointAlphabet c s.toNat t.toNat m = hΛ m := by
    intro m hm
    by_cases hm0 : 0 ≤ m
    · exact hal m hm0 (by rw [hN]; exact hm)
    · unfold pointAlphabet hΛ
      rw [if_pos (by omega)]; simp [hh_of_neg (not_le.mp hm0)]
  have hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 := by
    rw [hevX]; exact hc0
  have hD : (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
      (properRows P.rotate) (properCols P.rotate)).det ≠ 0 := by
    rw [hevX]
    have : jtK (pointAlphabet c s.toNat t.toNat) (properRows P.rotate) (properCols P.rotate) =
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
  have h := hpt ev hG hD
  rw [hevX] at h
  have hcf : ∀ x, cfK (pointAlphabet c s.toNat t.toNat) P x = cfK hΛ P x := fun x =>
    cfK_congr_lt _ _ P hagree x
  rw [hcf, hcf] at h
  -- the left side
  obtain ⟨m, hm⟩ := Endpoints.mem_betaX_iff.mp hxX
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : P.xi 0 = p.val - L.δ := hm
    obtain ⟨hr1, hspan⟩ := period_span hl
    have : (0 : ℤ) ≤ L.μ.width := by positivity
    omega
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hm0
  have hrev : k.rev = jk' := by
    apply (properCols_strictAnti P.rotate).injective
    rw [hjk', ← hm]
    simp only [properCols]
    rw [Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
  have hL : cfK hΛ P (p.val - L.δ) = cofaceG P.rotate jk' := by
    rw [← hm, cfK_xi_succ, hrev, cofaceGK_hΛ_eq]
  rw [hL, hpair] at h
  -- the right side
  have hGg : cofaceG P jk = gfullK hΛ P g.val := by
    rw [← hjk]
    simp only [properCols]
    rw [gfullK_castSucc, cofaceGK_hΛ_eq]
  have hsum : ∑ g', ev (algebraMap ℚ (CoordPoly L) (q g')) * c (landingGC L g') =
      (q g : FractionRing Lambda) * (gfullK hΛ P g.val / gfullK hΛ P t) := by
    rw [Finset.sum_eq_single g]
    · have hq' : ev (algebraMap ℚ (CoordPoly L) (q g)) = (q g : FractionRing Lambda) :=
        eq_ratCast (ev.comp (algebraMap ℚ (CoordPoly L))) (q g)
      rw [hq', hcG]
    · intro g' _ hg'
      have : q g' = 0 := by
        have := hq g'
        rw [hunique g' hg'] at this
        exact_mod_cast this.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq' : ∀ g', ev (MvPolynomial.X (landingGC L g')) = c (landingGC L g') := fun g' => by
    simp [hev]
  simp only [hq'] at h
  rw [hsum, hGg] at h
  -- conclude
  have hgg : gfullK hΛ P g.val ≠ 0 := by
    rw [← hGg]; exact cofaceG_ne_zero P jk
  have hgt' : gfullK hΛ P t ≠ 0 := hgt
  refine ⟨q g, hq g, ?_⟩
  field_simp at h
  linear_combination -h
end Mul

end SkewRibbonRecognition
