-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1ValueG.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1ValueG.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1ValueG.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1Rational
import SkewRibbonRecognition.Cofaces.LandingThetaOrd

/-!
# The ordinary first response at a denominator input, evaluated at a point of a field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:ordinary-zero`): at an available
denominator input `g` with `v < g - δ`, the first response of an ordinary landing is
`(∑_{x ∈ X_J} cf_x h_{x-(g-δ)}) / cf_{r+s}` (`landingF₁_inr_closed`).  Written as `pp / qq`, it
satisfies at every good point `c` of a field
`(∑_x cf_x(c) h_{x-d}(c)) · qq(c) = pp(c) · cf_{r+s}(c)`, `d = g - δ`.

* `landingF₁_inr_ordinary_eval`.
* `ordinaryValueG_rational`: for an outside-constant entry, reduced `pp`, `qq` without outside
  coordinates, `qq(c) ≠ 0`, and the relation above.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- The value of the numerator `∑_x cf_x h_{x-d}` at a point. -/
noncomputable def ordThetaPoint {K : Type*} [Field K] {n : ℕ} (hk : ℤ → K) (J : Profile n) (d : ℤ) : K :=
  ∑ x ∈ Finset.univ.image J.xi, cfK hk J x * hk (x - d)

/-- **The ordinary response at a denominator input commutes with evaluation.** -/
theorem landingF₁_inr_ordinary_eval (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) (hg : (L.μ.width : ℤ) < g.val - L.δ)
    {K : Type*} [Field K] (ev : MvPolynomial (LandingCoords L) ℚ →+* K)
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0)
    (hdetK : (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
      (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0)
    (pp qq : MvPolynomial (LandingCoords L) ℚ)
    (hpq : landingF₁ L s.toNat t.toNat σ (.inr g) =
      algebraMap _ (CoordField (LandingCoords L)) pp /
        algebraMap _ (CoordField (LandingCoords L)) qq) (hq : qq ≠ 0) :
    ordThetaPoint (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
        (cellProfile L.μ.E).2 (g.val - L.δ) * ev qq =
      ev pp * cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
        (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  obtain ⟨R, _, f, φ, ι, hR, hf, e1, e2, hfR, hφR, hunit, -⟩ :=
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
    rw [map_mul, cfR_map f hR P hdetR x, hfR, hf']
  have hS2 : φ SR = ordThetaPoint (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat) P d := by
    rw [hSR, map_sum]
    unfold ordThetaPoint
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, cfR_map φ hR P hdetR x, hφR, hφ']
  have hB1 := cfR_map f hR P hdetR (L.μ.period + s)
  have hB' := cfR_map φ hR P hdetR (L.μ.period + s)
  rw [hf'] at hB1
  rw [hφ'] at hB'
  have hF := landingF₁_inr_closed hc hW hph σ g hg
  have hBne := base_cfK_ne_zero hc hW hph (rowSucc_mem_betaX hc hph hW)
  have hqne : algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) qq ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (LandingCoords L) ℚ) _)).mpr hq
  rw [hF] at hpq
  have key : f SR * algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) qq =
      algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) pp *
        f (cfR hR P (L.μ.period + s)) := by
    have hθ : ordThetaPoint (landingBaseAlphabet L s.toNat t.toNat) P d =
        ∑ x ∈ betaX L.μ.E, cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 x *
          landingBaseAlphabet L s.toNat t.toNat (x - (g.val - L.δ)) := rfl
    rw [hS1, hθ, hB1]
    rw [div_eq_div_iff hBne hqne] at hpq
    linear_combination hpq
  have keyR : SR * ι qq = ι pp * cfR hR P (L.μ.period + s) := by
    apply hf
    simp only [map_mul]
    have h1 : f (ι qq) = algebraMap _ _ qq := by rw [← e1]; rfl
    have h2 : f (ι pp) = algebraMap _ _ pp := by rw [← e1]; rfl
    rw [h1, h2]
    exact key
  have := congrArg φ keyR
  simp only [map_mul] at this
  have h3 : φ (ι qq) = ev qq := by rw [← e2]; rfl
  have h4 : φ (ι pp) = ev pp := by rw [← e2]; rfl
  rw [h3, h4, hS2, hB'] at this
  exact this

end SkewRibbonRecognition
