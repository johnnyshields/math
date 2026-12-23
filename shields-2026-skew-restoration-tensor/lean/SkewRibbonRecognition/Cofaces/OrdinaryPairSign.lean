-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairSign.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairLinearPt
import SkewRibbonRecognition.Cofaces.FinePointExists
import SkewRibbonRecognition.Cofaces.ChartBaseOrdLt
import SkewRibbonRecognition.Cofaces.OrdinaryPairTarget

/-!
# The active entry of the first matrix is minus the pair constant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`, `ph:ordinary-two-copy`:
at an active ordinary pair `(p, g)` with `cofaceG J* jk' = σ cofaceG J jk`, the entry of the
first matrix is `A_{pg} = -σ`, given that the left coframe at the row `r + s` equals the right
coframe at the column `t` (the normalizer identity `g_t* = g_t`).

* `firstMatrix_active_eq_neg_sigma`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

theorem firstMatrix_active_eq_neg_sigma (σ : Fin (landingRows L).card)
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
    (hnorm : cfK hΛ (cellProfile L.μ.E).2 (L.μ.period + s) =
      gfullK hΛ (cellProfile L.μ.E).2 t) :
    firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
      = ((-σ' : ℚ) : CoordField (LandingCoords L)) := by
  classical
  obtain ⟨q, hq, hpt⟩ := ordinary_PG_linear_point hc hW hph σ p hb1 hb2 hxX hsh hrat hZ
  obtain ⟨c, hcG, hgt, hcR, hc0, hal⟩ := fine_point_ordinary hc hW hph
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
  rw [hL, hpair, hnorm] at h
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
  have hq0 : (q g : FractionRing Lambda) = ((-σ' : ℚ) : FractionRing Lambda) := by
    push_cast
    field_simp at h
    exact h.symm
  rw [hq g]
  congr 1
  exact_mod_cast hq0

end SkewRibbonRecognition
