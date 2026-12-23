-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryLowEval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryLeftRing
import SkewRibbonRecognition.Cofaces.OrdinaryF1RationalG

/-!
# The ordinary response at a denominator input below `v`, at a point of a field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:first-response`: for
every available denominator input `g` the first response is `-∑_{x ∈ X_J} λ_x h_{x-(g-δ)}` for the
extended left row `λ` of the left record (`ordinary_lam_sum`).  For an outside-constant entry it is
a quotient `pp / qq` of non-outside polynomials with `qq(c) ≠ 0` at every good point `c`, and
`(-∑_x λ_x(c) h_{x-d}(c)) · qq(c) = pp(c)`.

* `ordinaryValueLowG_rational`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

set_option maxHeartbeats 1600000 in
/-- **The ordinary value at a denominator input, through the extended left row.** -/
theorem ordinaryValueLowG_rational (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width)
    (h : OutsideConstant L s.toNat t.toNat σ (.inr g))
    {K : Type*} [Field K] [Algebra ℚ K] (c : LandingCoords L → K)
    (hG : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
    (h0pt : (blockZero (pointAlphabet c s.toNat t.toNat)
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t.toNat) (landingRows L).card)).det ≠ 0)
    (hdetK : (jtK (pointAlphabet c s.toNat t.toNat)
      (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0) :
    ∃ pp qq : CoordPoly L, (∀ j ∈ outsideCoordSet L, j ∉ pp.vars ∧ j ∉ qq.vars) ∧
      MvPolynomial.aeval c qq ≠ 0 ∧
      (-∑ x ∈ betaX L.μ.E, lamE (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat s
          (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsOrd L t.toNat) (landingRows L).card) x *
        pointAlphabet c s.toNat t.toNat (x - (g.val - L.δ))) * MvPolynomial.aeval c qq =
        MvPolynomial.aeval c pp := by
  classical
  set ev : CoordPoly L →+* K := (MvPolynomial.aeval c : CoordPoly L →ₐ[ℚ] K).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  rw [← hevX] at hG h0pt hdetK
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
  obtain ⟨R, _, f, φ, ι, hR, hf, e1, e2, hfR, hφR, hunit, hsurj⟩ :=
    letter_localization s.toNat t.toNat ev hG
  have hφ' : (fun m => φ (hR m)) =
      pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat := funext hφR
  have hf' : (fun m => f (hR m)) = landingBaseAlphabet L s.toNat t.toNat := funext hfR
  set B := listOf (landingRows L) (landingRows L).card with hB
  set C := listOf (landingColsOrd L t.toNat) (landingRows L).card with hC
  have hu : IsUnit (blockZero hR B C).det := by
    refine hunit _ ?_
    rw [RingHom.map_det]
    have : φ.mapMatrix (blockZero hR B C) =
        blockZero (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat) B C := by
      ext i j; simp [blockZero, ← hφR]
    rw [this]; exact h0pt
  set d := g.val - L.δ with hd
  set VR : R := -∑ x ∈ betaX L.μ.E, lamR hR L.μ.period.toNat s B C x * hR (x - d) with hVR
  -- the base side
  have hl := L.legal
  obtain ⟨hBi, hCi, hBB, hCC⟩ := landing_listings hc hW hph
  have hdetB := base_blockZero_det_ne_zero hc hW hph B C hBi hCi hBB hCC
  have hdetTB := base_rotate_det_ne_zero hc hW hph
  have hcfB := base_cfK_ne_zero hc hW hph (rowSucc_mem_betaX hc hph hW)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by
    have := (ordWords hl hW hc hph); omega)
  have hF : a = PowerSeries.coeff 1 (thetaSeries (landingBaseAlphabet L s.toNat t.toNat)
      L.μ.period.toNat s B C d) := by
    rw [ha, landingF₁_inr_eq hc, hsz]
  have hsumB := ordinary_lam_sum hc hW hph (landingBaseAlphabet L s.toNat t.toNat)
    (fun m hm => landingBaseAlphabet_neg _ _ hm) hdetB hdetTB hcfB d
  have hlamf : ∀ x, f (lamR hR L.μ.period.toNat s B C x) =
      lamE (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s B C x := fun x => by
    rw [lamR_map f hR _ s B C hu, hf']
  have hlamφ : ∀ x, φ (lamR hR L.μ.period.toNat s B C x) =
      lamE (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat) L.μ.period.toNat s B C x :=
    fun x => by rw [lamR_map φ hR _ s B C hu, hφ']
  have hf1 : f VR = a := by
    rw [hVR, map_neg, map_sum, hF]
    have : ∑ x ∈ betaX L.μ.E, f (lamR hR L.μ.period.toNat s B C x * hR (x - d)) =
        ∑ x ∈ betaX L.μ.E, lamE (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s B C x *
          landingBaseAlphabet L s.toNat t.toNat (x - d) :=
      Finset.sum_congr rfl fun x _ => by rw [map_mul, hlamf, hfR]
    rw [this, hsumB]; ring
  have hφ1 : φ VR = -∑ x ∈ betaX L.μ.E, lamE (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat
      t.toNat) L.μ.period.toNat s B C x *
        pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat (x - d) := by
    rw [hVR, map_neg, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, hlamφ, hφR]
  -- the denominator does not vanish at the point
  obtain ⟨a', s', hs'ev, has⟩ := hsurj VR
  have hcross : pp * s' = a' * qq := by
    apply hiP
    have h2 := congrArg f has
    simp only [map_mul, hf1] at h2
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
  have hqev : ev qq ≠ 0 := by
    obtain ⟨d', hd'⟩ := hqs
    intro h0
    apply hs'ev
    rw [hd', map_mul, h0, zero_mul]
  -- the relation
  have keyR : VR * ι qq = ι pp := by
    apply hf
    rw [map_mul, hf1]
    have h1 : f (ι qq) = algebraMap _ _ qq := by rw [← e1]; rfl
    have h2 : f (ι pp) = algebraMap _ _ pp := by rw [← e1]; rfl
    rw [h1, h2, hrep]
    field_simp
  have := congrArg φ keyR
  rw [map_mul, hφ1] at this
  have h3 : φ (ι qq) = ev qq := by rw [← e2]; rfl
  have h4 : φ (ι pp) = ev pp := by rw [← e2]; rfl
  rw [h3, h4, hevX] at this
  exact ⟨pp, qq, hv, hqev, this⟩

end SkewRibbonRecognition
