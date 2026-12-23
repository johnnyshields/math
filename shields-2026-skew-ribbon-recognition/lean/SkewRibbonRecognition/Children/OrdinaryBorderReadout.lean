/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryTerminalPositive
import SkewRibbonRecognition.Comparison.SplCoeffConv

/-!
# Read the ordinary returned column in its opposite coframe

Formalizes `ph:P-borders` in `shields-2026-skew-ribbon-recognition.tex`.
Transfers orders zero and one to physical numerator coefficients with the two separately rebuilt normalizers.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints Matrix Polynomial

variable {L : LandingData} {s t : ℕ}

/-- Integer-indexed coefficient of the source numerator, zero at negative indices. -/
noncomputable def ordinaryBorderP (L : LandingData) (z : ℤ) : CoordField (LandingCoords L) :=
  alphabet (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) z

/-- Transfer the two neutral coefficient equalities to the physical coframes. The original
normalizer is the contact coefficient of `J`; the opposite one is the contact coefficient
of `J*`, not a reused original denominator. -/
theorem ordinary_physical_borders_of_theta (hW : L.μ.W.Nonempty) (hc : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (d a₀ a₁ : ℤ) (hd : 0 < d)
    (ha₀ : a₀ < span L.μ.E) (ha₁ : a₁ < span L.μ.E)
    (hθ : let B := listOf (landingRows L) (landingRows L).card
          let C := listOf (landingColsOrd L t) (landingRows L).card
          let Θ := thetaSeries (neutralAlphabet L s t) L.μ.period.toNat s B C d
          PowerSeries.coeff 0 Θ = ordinaryBorderP L a₀ ∧
            PowerSeries.coeff 1 Θ = ordinaryBorderP L a₁) :
    let P := (cellProfile L.μ.E).2
    let g := gfullK hΛ P t
    let gStar := gfullK hΛ P.rotate (L.μ.width - (s : ℤ))
    cofaceP P.rotate (P.xi 0 - (L.μ.period + d)) / gStar = cofaceP P a₀ / g ∧
      cofaceP P.rotate (P.xi 0 - d) / gStar = cofaceP P a₁ / g := by
  classical
  intro P g gStar
  have hN : P.xi 0 = (span L.μ.E : ℤ) := (span_eq_xi_zero L.legal.1.1).symm
  have hspan : P.xi 0 = L.μ.period + L.μ.width := hN.trans (period_span L.legal).2
  let h := neutralAlphabet L s t
  let rs : ℤ := L.μ.period + s
  obtain ⟨e₀, e₁⟩ := ordinary_neutral_theta_borders hW hc hph d hd
  rw [hθ.1] at e₀
  rw [hθ.2] at e₁
  obtain ⟨R, _, f, φ, ι, hR, c, hf, hfι, hφι, hunit, hcp, hgt, hfR, hφR⟩ :=
    ordinary_neutral_point_ring (L := L) hc (Or.inr ⟨hW, hph⟩)
  have eF : (fun k => f (hR k)) = h := funext hfR
  have eφ (k : ℤ) (hk : k < P.xi 0) := hφR k (hN ▸ hk)
  let T := jtK hR (properRows P.rotate) (properCols P.rotate)
  have hTφ : φ.mapMatrix T = jtK hΛ (properRows P.rotate) (properCols P.rotate) := by
    ext i j
    change φ (hR (properRows P.rotate i - properCols P.rotate j)) = _
    apply eφ
    have := P.rotate.xi_strictAnti (Fin.succ_pos i)
    have := P.rotate.zeta_nonneg j.castSucc
    have htop : P.rotate.xi 0 = P.xi 0 := by rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last, sub_zero]
    change P.rotate.xi i.succ - P.rotate.zeta j.castSucc < _
    omega
  have huT : IsUnit T.det := hunit _ (by
    rw [RingHom.map_det, hTφ, jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _) (properCols_le_rows _))
  have cf (x : ℤ) : f (cfR hR P x) = cfK h P x := by rw [cfR_map f hR P huT, eF]
  have cφ (x : ℤ) : φ (cfR hR P x) = cfK hΛ P x := by
    rw [cfR_map φ hR P huT]
    exact cfK_congr_lt _ _ P eφ x
  let Q := neutralPoly L (fun i => ι (MvPolynomial.X i))
  have Qf : Q.map f = landingNeutralP L := by
    rw [map_neutralPoly, landingNeutralP_eq]
    congr 1
    funext i
    exact RingHom.congr_fun hfι (MvPolynomial.X i)
  have Qφ : Q.map φ = chartBaseP L c s := by
    have hc' : (fun i => φ (ι (MvPolynomial.X i))) = c := by
      funext i
      rw [← RingHom.comp_apply, hφι]
      exact MvPolynomial.aeval_X c i
    have hret : returnedShift L.M L.μ.period.toNat s (fun m => c (.inr (.inr (.inr m)))) = 0 := by
      rw [hcp]
      unfold returnedShift
      exact Finset.sum_eq_zero fun j _ => by simp [finePoint]
    rw [map_neutralPoly]
    change neutralPoly L (fun i => φ (ι (MvPolynomial.X i))) = _
    rw [hc', chartBaseP, ite_eq_right (not_isMixed_of_a hc), hret, add_zero]
    rfl
  let q (a : ℤ) := if a < 0 then (0 : R) else Q.coeff a.toNat
  have qf (a : ℤ) : f (q a) = ordinaryBorderP L a := by
    unfold q ordinaryBorderP alphabet
    by_cases ha : a < 0
    · rw [ite_eq_left ha, ite_eq_right (by omega : ¬ 0 ≤ a), map_zero]
    · rw [ite_eq_right ha, ite_eq_left (by omega : 0 ≤ a), ← Polynomial.coeff_map, Qf, Polynomial.coeff_coe]
  have qφ (a : ℤ) (ha : a < (span L.μ.E : ℤ)) : φ (q a) = cofaceP P a / g := by
    unfold q
    split_ifs with hn
    · rw [map_zero, cofaceP_eq_gfull_sum, Finset.sum_eq_zero, zero_div]
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      rw [hΛ_of_neg (by have := P.zeta_nonneg i; omega), mul_zero]
    · rw [← Polynomial.coeff_map, Qφ, hcp]
      have haz : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have he := coeff_chartBaseP_finePoint (s := (s : ℤ)) (t := (t : ℤ)) hc hW hph
        hΛ (fun y => gfullK hΛ P y / g) a.toNat
      simp only [Int.toNat_natCast, haz] at he
      rw [he]
      by_cases hy : a ∈ betaX L.μ.E
      · rw [ite_eq_right (fun h => h.2 hy)]
        obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hy
        have hi0 : i ≠ 0 := by rintro rfl; change P.xi 0 = a at hi; omega
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
        rw [← hi, cofaceP_row_zero, zero_div]
      · rw [ite_eq_left ⟨ha, hy⟩, cofaceP_eq_gfull_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by ring
  have hStar : cfK hΛ P rs = gStar := by
    rw [cfK_eq_gfullK_rotate, hspan]
    congr 1
    dsimp [rs]
    ring
  have hStar' : gStar ≠ 0 := by
    rw [← hStar, cfK_rs_eq_mixedGt_rotate hc hW hph,
      (ordinary_mark_solve_star L.legal hc hph hW).2]
    obtain ⟨_, hm, -, _⟩ := markCofactor_data L.legal hc hph hW
    have hgt' := hgt
    rw [gfullK_eq_mixedGt hc hW hph, (ordinary_mark_solve L.legal hc hph hW).2.1] at hgt'
    unfold lowerNormalizer at hgt'
    unfold upperNormalizer
    apply div_ne_zero
    · intro hz
      rw [hz, zero_div] at hgt'
      exact hgt' rfl
    · exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hm
  have transfer (b a : ℤ) (hb : 0 < b) (ha : a < (span L.μ.E : ℤ))
      (eq : cfK h P rs * ordinaryBorderP L a = ordThetaPoint h P b) :
      cofaceP P.rotate (P.xi 0 - b) / gStar = cofaceP P a / g := by
    let S : R := ∑ x ∈ Finset.univ.image P.xi, cfR hR P x * hR (x - b)
    have he : cfR hR P rs * q a = S := by
      apply hf
      simpa only [S, map_mul, cf, qf, map_sum, hfR, ordThetaPoint] using eq
    have heφ := congrArg φ he
    have hS : φ S = ordThetaPoint hΛ P b := by
      rw [show φ S = ordThetaPoint (fun z => φ (hR z)) P b by
        simp only [S, ordThetaPoint, map_sum, map_mul, cfR_map φ hR P huT]]
      exact ordThetaPoint_congr _ _ P _ hb eφ
    rw [map_mul, cφ, hStar, qφ a ha, hS, ordThetaPoint_hΛ_eq_cofaceP_rotate] at heφ
    exact (div_eq_iff hStar').mpr (by rw [mul_comm]; exact heφ.symm)
  exact ⟨transfer _ _ (by have := L.legal.period_pos; omega) ha₀ e₀, transfer _ _ hd ha₁ e₁⟩

end SkewRibbonRecognition
