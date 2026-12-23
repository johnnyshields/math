-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1RationalGH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1RationalGH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1RationalGH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueGH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.MixedValueRational

/-!
# The ordinary value at a denominator input is a quotient of non-outside polynomials

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-zero`): for an outside-constant ordinary
response at a denominator input, the reduced numerator and denominator `pp`, `qq` involve no outside
coordinate, `qq` does not vanish at a good point `c` (where `G'(0)`, the rotated proper matrix and
`cf_{r+s}` do not vanish), and
`θ(c) · qq(c) = pp(c) · cf_{r+s}(c)`, `θ = ∑_x cf_x h_{x-(g-δ)}`.

* `ordinaryValueG_rationalH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

/-- **The ordinary value at a good point.** -/
theorem ordinaryValueG_rationalH (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) (hg : (L.μ.width : ℤ) < g.val - L.δ)
    (h : OutsideConstant L s.toNat t.toNat σ (.inr g))
    {K : Type*} [Field K] [Algebra ℚ K] (c : LandingCoords L → K)
    (hG : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
    (hdetK : (jtK (pointAlphabet c s.toNat t.toNat)
      (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0)
    (hB : cfK (pointAlphabet c s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) ≠ 0) :
    ∃ pp qq : CoordPoly L, (∀ j ∈ outsideCoordSet L, j ∉ pp.vars ∧ j ∉ qq.vars) ∧
      MvPolynomial.aeval c qq ≠ 0 ∧
      ordThetaPoint (pointAlphabet c s.toNat t.toNat) (cellProfile L.μ.E).2 (g.val - L.δ) *
          MvPolynomial.aeval c qq =
        MvPolynomial.aeval c pp *
          cfK (pointAlphabet c s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  set ev : CoordPoly L →+* K := (MvPolynomial.aeval c : CoordPoly L →ₐ[ℚ] K).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  have hevp : ∀ p : CoordPoly L, ev p = MvPolynomial.aeval c p := fun p => rfl
  rw [← hevX] at hG hdetK hB
  set a := landingF₁ L s.toNat t.toNat σ (.inr g) with ha
  have hpd : ∀ k ∈ outsideCoordSet L, partialField k a = 0 := by
    rintro k ⟨j, rfl⟩
    have := h j
    rcases j with p | g' <;> simpa [outsideDer] using this
  set pp := IsFractionRing.num (MvPolynomial (LandingCoords L) ℚ) a with hp
  set qq : CoordPoly L :=
    (IsFractionRing.den (MvPolynomial (LandingCoords L) ℚ) a : CoordPoly L) with hq
  have hq0 : qq ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den _ a).2
  have hrel : IsRelPrime pp qq := IsFractionRing.num_den_reduced _ a
  have hrep : a = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) pp /
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq :=
    (IsFractionRing.mk'_num_den' (MvPolynomial (LandingCoords L) ℚ) a).symm
  have hv : ∀ j ∈ outsideCoordSet L, j ∉ pp.vars ∧ j ∉ qq.vars := fun j hj =>
    notMem_vars_num_den (hpd j hj)
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq ≠ 0 :=
    (map_ne_zero_iff _ hiP).mpr hq0
  -- the denominator does not vanish at the point
  have hqev : ev qq ≠ 0 := by
    obtain ⟨R, _, f, φ, ι, hR, hf, e1, e2, hfR, hφR, hunit, hsurj⟩ :=
      letter_localization s.toNat t.toNat ev hG
    set P := (cellProfile L.μ.E).2 with hP
    have hφ' : (fun m => φ (hR m)) =
        pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat := funext hφR
    have hf' : (fun m => f (hR m)) = landingBaseAlphabet L s.toNat t.toNat := funext hfR
    have hdetR : IsUnit (jtK hR (properRows P.rotate) (properCols P.rotate)).det := by
      refine hunit _ ?_
      rw [RingHom.map_det]
      have : φ.mapMatrix (jtK hR (properRows P.rotate) (properCols P.rotate)) =
          jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (properRows P.rotate) (properCols P.rotate) := by
        ext i j; simp [jtK, ← hφR]
      rw [this]; exact hdetK
    set d := g.val - L.δ with hd
    set SR : R := ∑ x ∈ Finset.univ.image P.xi, cfR hR P x * hR (x - d) with hSR
    have hS1 : f SR = ordThetaPoint (landingBaseAlphabet L s.toNat t.toNat) P d := by
      rw [hSR, map_sum]
      unfold ordThetaPoint
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, cfR_mapH f hR P hdetR x, hfR, hf']
    have hB1 := cfR_mapH f hR P hdetR (L.μ.period + s)
    have hB' := cfR_mapH φ hR P hdetR (L.μ.period + s)
    rw [hf'] at hB1
    rw [hφ'] at hB'
    have hBu : IsUnit (cfR hR P (L.μ.period + s)) := hunit _ (by rw [hB']; exact hB)
    have hF := landingF₁_inr_closedH hc hph σ g hg
    have hBne := base_cfK_ne_zeroH hc hph (rowSucc_mem_betaXH L.legal hc hph)
    set w : R := SR * ↑hBu.unit⁻¹ with hw
    have hfw : f w = a := by
      rw [ha, hF, hw, map_mul, hS1]
      have hθ : ordThetaPoint (landingBaseAlphabet L s.toNat t.toNat) P d =
          ∑ x ∈ betaX L.μ.E, cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x *
            landingBaseAlphabet L s.toNat t.toNat (x - (g.val - L.δ)) := rfl
      rw [hθ]
      have : f (↑hBu.unit⁻¹ : R) = (f (cfR hR P (L.μ.period + s)))⁻¹ := by
        have h1 : f (cfR hR P (L.μ.period + s)) * f ↑hBu.unit⁻¹ = 1 := by
          rw [← map_mul]
          have : cfR hR P (L.μ.period + s) * ↑hBu.unit⁻¹ = 1 := by
            have := hBu.unit.mul_inv; simpa using this
          rw [this, map_one]
        exact eq_inv_of_mul_eq_one_right h1
      rw [this, hB1, div_eq_mul_inv]
    obtain ⟨a', s', hs'ev, has⟩ := hsurj w
    have hcross : pp * s' = a' * qq := by
      apply hiP
      have h2 := congrArg f has
      simp only [map_mul, hfw] at h2
      have e3 : f (ι s') = algebraMap _ _ s' := by rw [← e1]; rfl
      have e4 : f (ι a') = algebraMap _ _ a' := by rw [← e1]; rfl
      rw [e3, e4] at h2
      rw [map_mul, map_mul]
      rw [hrep] at h2
      field_simp at h2
      linear_combination h2
    have hqs : qq ∣ s' := by
      have : qq ∣ pp * s' := ⟨a', by rw [hcross, mul_comm]⟩
      exact hrel.symm.dvd_of_dvd_mul_left this
    obtain ⟨d, hd⟩ := hqs
    intro h0
    apply hs'ev
    rw [hd, map_mul, h0, zero_mul]
  have hrelEv := landingF₁_inr_ordinary_evalH hc hph σ g hg ev hG hdetK pp qq hrep hq0
  rw [hevX] at hrelEv
  exact ⟨pp, qq, hv, hqev, hrelEv⟩

end SkewRibbonRecognition
