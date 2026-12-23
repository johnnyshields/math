-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAtlasImages.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAtlasImages.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAtlasImages.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedAtlasMap
import SkewRibbonRecognition.Cofaces.MixedAtlasSeries
import SkewRibbonRecognition.Cofaces.MixedFlagsFromCoframes
import SkewRibbonRecognition.Children.SplGCEval
import SkewRibbonRecognition.Children.DefectNeutral

/-!
# The images of the atlas series at the landing letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: under the injective atlas
map composed with the evaluation at the landing letters, the series `C = 1 + ∑ c_m z^m` goes to
the coframe polynomial and `Q = 1 + ∑ q_m z^m` goes to the numerator divided by `H₀`.

* `map_atlasC_eq`, `map_atlasQ_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCofactorIndependence
  SkewRibbonRecognition PowerSeries

variable {L : LandingData} {n : ℕ}

theorem map_atlasC_eq (s : ℕ) (Pr : Profile n)
    (φ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CohField)
    (hφ : ∀ m ∈ colSet (betaDiagramOf Pr), φ (MvPolynomial.X (Sum.inr m)) =
      (coframe (betaDiagramOf Pr)).coeff m) :
    PowerSeries.map ((cohEvField L s).comp φ) (atlasC (colSet (betaDiagramOf Pr)))
      = ((coframeOf (hMix L s) (betaDiagramOf Pr) : Polynomial _) :
          PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected Pr
  ext m
  rw [Polynomial.coeff_coe]
  by_cases hm0 : m = 0
  · subst hm0
    rw [coeff_zero_coframeOf]
    have hpos : ∀ m' ∈ colSet (betaDiagramOf Pr), m' ≠ 0 := by
      intro m' hm' h0
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm'
      have := SkewCoframeRigidity.Coframe.colPos_pos (betaDiagramOf Pr) j
      omega
    unfold atlasC
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_add, map_one, map_sum, PowerSeries.constantCoeff_C, map_mul, PowerSeries.map_C,
      map_pow, PowerSeries.map_X, PowerSeries.constantCoeff_X]
    rw [Finset.sum_eq_zero fun m' hm' => by rw [zero_pow (hpos m' hm'), mul_zero], add_zero]
  · rw [coframeOf_hMix_eq_map, Polynomial.coeff_map]
    change _ = (cohEvField L s) ((coframe (betaDiagramOf Pr)).coeff m)
    unfold atlasC
    simp only [map_add, map_sum, PowerSeries.coeff_map, PowerSeries.coeff_one, hm0, if_false,
      zero_add, PowerSeries.coeff_C_mul_X_pow]
    by_cases hm : m ∈ colSet (betaDiagramOf Pr)
    · rw [Finset.sum_eq_single m]
      · simp [hm, hφ m hm]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd hm h
    · have h0 : (coframe (betaDiagramOf Pr)).coeff m = 0 := by
        by_contra hne
        exact hm ((coframe_coeff_ne_zero_iff hD (by omega)).mp hne)
      rw [h0, map_zero]
      simp only [RingHom.comp_apply, map_zero, zero_add]
      refine Finset.sum_eq_zero fun b hb => ?_
      have : m ≠ b := fun h => hm (h ▸ hb)
      simp [this]

theorem hMix_zero_ne (s : ℕ) : hMix L s 0 ≠ 0 := by
  unfold hMix
  simp only [ite_true]
  exact neg_ne_zero.mpr (landingX_ne_zero _)

theorem map_atlasQ_eq (s : ℕ) (Pr : Profile n)
    (φ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CohField)
    (hφ : ∀ m ∈ (Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
        (fun m => m ∉ rowSet (betaDiagramOf Pr)),
      φ (MvPolynomial.X (Sum.inl m)) = (numerator (betaDiagramOf Pr)).coeff m / cohLetters 0) :
    PowerSeries.map ((cohEvField L s).comp φ) (atlasQ ((Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
        (fun m => m ∉ rowSet (betaDiagramOf Pr))))
      = PowerSeries.C (hMix L s 0)⁻¹ * ((numeratorOf (hMix L s) (betaDiagramOf Pr) :
          Polynomial _) : PowerSeries (CoordField (LandingCoords L))) := by
  classical
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected Pr
  have hR0 := hMix_zero_ne (L := L) s
  ext m
  rw [PowerSeries.coeff_C_mul, Polynomial.coeff_coe]
  by_cases hm0 : m = 0
  · subst hm0
    rw [numeratorOf_coeff_zero, inv_mul_cancel₀ hR0]
    unfold atlasQ
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_add, map_one, map_sum, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]
    rw [Finset.sum_eq_zero fun m' hm' => by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm').1).1
      rw [zero_pow (by omega), mul_zero], add_zero]
  · unfold atlasQ
    simp only [map_add, map_sum, PowerSeries.coeff_map, PowerSeries.coeff_one, hm0, if_false,
      zero_add, PowerSeries.coeff_C_mul_X_pow]
    rw [numeratorOf_hMix_coeff]
    by_cases hm : m ∈ (Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
        (fun m => m ∉ rowSet (betaDiagramOf Pr))
    · rw [Finset.sum_eq_single m]
      · simp only [if_true, RingHom.comp_apply, hφ m hm, map_div₀, cohEvField_letters, map_zero,
          zero_add]
        rw [div_eq_inv_mul]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd hm h
    · have h0 : (numerator (betaDiagramOf Pr)).coeff m = 0 := by
        by_cases hlt : m < span (betaDiagramOf Pr)
        · have hnr : m ∈ rowSet (betaDiagramOf Pr) := by
            by_contra hn
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hn⟩)
          exact (numerator_coeff_eq_zero_iff hD (by omega) hlt).mpr hnr
        · unfold numerator
          rw [numeratorOf_coeff, if_neg hlt]
      rw [h0]
      simp only [RingHom.comp_apply, map_zero, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun b hb => ?_
      have : m ≠ b := fun h => hm (h ▸ hb)
      simp [this]

/-- **The row transport at the landing.** -/
theorem atlas_row_landing (s : ℕ) {m : ℕ} (Pr : Profile n) (P' : Profile m)
    (hMr : (Pr.xi 0).toNat = L.M) (hMp : (P'.xi 0).toNat = L.M) (hM0 : 0 < L.M)
    (p : ℕ) (Sx : PowerSeries (CoordField (LandingCoords L)))
    (hSx : Cong L.M Sx ((-PowerSeries.mk (hMix L s)) ^ p))
    (hdich : coframeOf (hMix L s) (betaDiagramOf P') =
      tprod L.M (fun k => PowerSeries.coeff k Sx / PowerSeries.coeff 0 Sx)
        (coframeOf (hMix L s) (betaDiagramOf Pr)))
    (T : PowerSeries (MvPolynomial (ℕ ⊕ ℕ) ℚ))
    (hT : atlasC (colSet (betaDiagramOf Pr)) ^ p * T =
      atlasQ ((Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
        (fun m => m ∉ rowSet (betaDiagramOf Pr))) ^ (p + 1)) :
    ∃ Ψ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CoordField (LandingCoords L), Function.Injective Ψ ∧
      ∀ k < L.M, (numeratorOf (hMix L s) (betaDiagramOf P')).coeff k =
        hMix L s 0 * Ψ (PowerSeries.coeff k T) := by
  classical
  set D := betaDiagramOf Pr with hDdef
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected Pr
  obtain ⟨φ, hφinj, hφq, hφc⟩ := exists_atlas_map D hD
    ((Finset.Ioo 0 (span D)).filter (fun m => m ∉ rowSet D)) (colSet D)
    (fun m hm => by
      have := Finset.mem_filter.mp hm
      have h2 := Finset.mem_Ioo.mp this.1
      exact ⟨h2.1, h2.2, this.2⟩) (fun m hm => hm)
  refine ⟨(cohEvField L s).comp φ, (cohEvField L s).injective.comp hφinj, ?_⟩
  set Ψ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CoordField (LandingCoords L) := (cohEvField L s).comp φ
  have hC := map_atlasC_eq (L := L) s Pr φ hφc
  have hQ := map_atlasQ_eq (L := L) s Pr φ hφq
  set R : PowerSeries (CoordField (LandingCoords L)) := PowerSeries.mk (hMix L s) with hR
  set Cv : PowerSeries (CoordField (LandingCoords L)) :=
    ((coframeOf (hMix L s) D : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) with hCvdef
  set N : PowerSeries (CoordField (LandingCoords L)) :=
    ((numeratorOf (hMix L s) D : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) with hNdef
  have hR0 : PowerSeries.constantCoeff R ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [hR] using hMix_zero_ne (L := L) s
  have hr0 : PowerSeries.constantCoeff R = hMix L s 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [hR]
  have hCv0 : PowerSeries.constantCoeff Cv = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCvdef, Polynomial.coeff_coe]
    exact coeff_zero_coframeOf Pr _
  have hspanD : span D = L.M := by
    rw [SkewRibbonRecognition.span_betaDiagramOf Pr, hMr]
  -- `N = [R Cv]_{<M}`
  have hNcoef : ∀ j < L.M, PowerSeries.coeff j N = PowerSeries.coeff j (R * Cv) := by
    intro j hj
    rw [hNdef, Polynomial.coeff_coe, numeratorOf_coeff, if_pos (by rw [hspanD]; exact hj)]
    rfl
  have hRN : Cong L.M R (N * Cv⁻¹) := by
    have h1 : Cong L.M N (R * Cv) := cong_iff.mpr hNcoef
    have h2 := cong_mul h1 (Cong.refl' Cv⁻¹)
    have h3 : R * Cv * Cv⁻¹ = R := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hCv0]; exact one_ne_zero), mul_one]
    rw [h3] at h2
    exact h2.symm'
  set G' : PowerSeries (CoordField (LandingCoords L)) :=
    ((coframeOf (hMix L s) (betaDiagramOf P') : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) with hG'def
  set r0 := hMix L s 0 with hr0def
  have hr0ne : r0 ≠ 0 := hMix_zero_ne (L := L) s
  have hc : PowerSeries.coeff 0 Sx = (-r0) ^ p := by
    have := cong_iff.mp hSx 0 hM0
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_neg]
    simp [hR, r0]
  have hcne : PowerSeries.coeff 0 Sx ≠ 0 := by
    rw [hc]; exact pow_ne_zero _ (neg_ne_zero.mpr hr0ne)
  have hGcoef : ∀ j < L.M, PowerSeries.coeff j G' =
      PowerSeries.coeff j ((PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹ * Sx) * Cv) := by
    intro j hj
    have h1 := congrArg (fun q => Polynomial.coeff q j) hdich
    simp only [coeff_tprod, if_pos hj] at h1
    rw [hG'def, Polynomial.coeff_coe, h1, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PowerSeries.coeff_C_mul, hCvdef, Polynomial.coeff_coe, div_eq_inv_mul]
  have hSS : Cong L.M (PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹ * Sx)
      ((PowerSeries.C r0⁻¹ * R) ^ p) := by
    have h1 := cong_mul (Cong.refl' (PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹)) hSx
    have h2 : PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹ * (-R) ^ p =
        (PowerSeries.C r0⁻¹ * R) ^ p := by
      rw [hc]
      have e : ((-r0) ^ p)⁻¹ = (-r0⁻¹) ^ p := by rw [← inv_pow, inv_neg]
      rw [e, map_pow, ← mul_pow, map_neg]
      congr 1
      ring
    rw [h2] at h1
    exact h1
  have hG : Cong L.M G' ((PowerSeries.C r0⁻¹ * R) ^ p * Cv) :=
    cong_iff.mpr fun j hj => by
      rw [hGcoef j hj]
      exact cong_iff.mp (cong_mul hSS (Cong.refl' Cv)) j hj
  have hT' : Cv ^ p * PowerSeries.map Ψ T = (PowerSeries.C r0⁻¹ * N) ^ (p + 1) := by
    have := congrArg (PowerSeries.map Ψ) hT
    rw [map_mul, map_pow, hC, map_pow, hQ] at this
    exact this
  have key := row_series L.M p R N Cv G' (PowerSeries.map Ψ T) hR0 hCv0 hRN
    (by rw [hr0]; exact hG) (by rw [hr0]; exact hT')
  intro k hk
  have hspanP : span (betaDiagramOf P') = L.M := by
    rw [SkewRibbonRecognition.span_betaDiagramOf P', hMp]
  have := key k hk
  rw [hr0, PowerSeries.coeff_map] at this
  rw [numeratorOf_coeff, if_pos (by rw [hspanP]; exact hk)]
  exact this

/-- **The column transport at the landing** (`p = -m ≤ -1`). -/
theorem atlas_col_landing (s : ℕ) {m' : ℕ} (Pr : Profile n) (P' : Profile m')
    (hMr : (Pr.xi 0).toNat = L.M) (hMp : (P'.xi 0).toNat = L.M) (hM0 : 0 < L.M)
    (m : ℕ) (Sx : PowerSeries (CoordField (LandingCoords L)))
    (hSx : Cong L.M Sx (((-PowerSeries.mk (hMix L s)) ^ m)⁻¹))
    (hdich : coframeOf (hMix L s) (betaDiagramOf P') =
      tprod L.M (fun k => PowerSeries.coeff k Sx / PowerSeries.coeff 0 Sx)
        (coframeOf (hMix L s) (betaDiagramOf Pr)))
    (T : PowerSeries (MvPolynomial (ℕ ⊕ ℕ) ℚ))
    (hT : atlasQ ((Finset.Ioo 0 (span (betaDiagramOf Pr))).filter
        (fun m => m ∉ rowSet (betaDiagramOf Pr))) ^ m * T =
      atlasC (colSet (betaDiagramOf Pr)) ^ (m + 1)) :
    ∃ Ψ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CoordField (LandingCoords L), Function.Injective Ψ ∧
      ∀ k < L.M, (coframeOf (hMix L s) (betaDiagramOf P')).coeff k =
        Ψ (PowerSeries.coeff k T) := by
  classical
  set D := betaDiagramOf Pr with hDdef
  have hD := SkewRibbonRecognition.Endpoints.betaDiagramOf_connected Pr
  obtain ⟨φ, hφinj, hφq, hφc⟩ := exists_atlas_map D hD
    ((Finset.Ioo 0 (span D)).filter (fun m => m ∉ rowSet D)) (colSet D)
    (fun m hm => by
      have := Finset.mem_filter.mp hm
      have h2 := Finset.mem_Ioo.mp this.1
      exact ⟨h2.1, h2.2, this.2⟩) (fun m hm => hm)
  refine ⟨(cohEvField L s).comp φ, (cohEvField L s).injective.comp hφinj, ?_⟩
  set Ψ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CoordField (LandingCoords L) := (cohEvField L s).comp φ
  have hC := map_atlasC_eq (L := L) s Pr φ hφc
  have hQ := map_atlasQ_eq (L := L) s Pr φ hφq
  set R : PowerSeries (CoordField (LandingCoords L)) := PowerSeries.mk (hMix L s) with hR
  set Cv : PowerSeries (CoordField (LandingCoords L)) :=
    ((coframeOf (hMix L s) D : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) with hCvdef
  set N : PowerSeries (CoordField (LandingCoords L)) :=
    ((numeratorOf (hMix L s) D : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) with hNdef
  have hr0 : PowerSeries.constantCoeff R = hMix L s 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [hR]
  have hR0 : PowerSeries.constantCoeff R ≠ 0 := by
    rw [hr0]; exact hMix_zero_ne (L := L) s
  have hCv0 : PowerSeries.constantCoeff Cv = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCvdef, Polynomial.coeff_coe]
    exact coeff_zero_coframeOf Pr _
  have hN0 : PowerSeries.constantCoeff N = PowerSeries.constantCoeff R := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hNdef, Polynomial.coeff_coe,
      numeratorOf_coeff_zero, hr0]
  have hspanD : span D = L.M := by
    rw [SkewRibbonRecognition.span_betaDiagramOf Pr, hMr]
  have hNcoef : ∀ j < L.M, PowerSeries.coeff j N = PowerSeries.coeff j (R * Cv) := by
    intro j hj
    rw [hNdef, Polynomial.coeff_coe, numeratorOf_coeff, if_pos (by rw [hspanD]; exact hj)]
    rfl
  have hRN : Cong L.M R (N * Cv⁻¹) := by
    have h1 : Cong L.M N (R * Cv) := cong_iff.mpr hNcoef
    have h2 := cong_mul h1 (Cong.refl' Cv⁻¹)
    have h3 : R * Cv * Cv⁻¹ = R := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [hCv0]; exact one_ne_zero), mul_one]
    rw [h3] at h2
    exact h2.symm'
  set G' : PowerSeries (CoordField (LandingCoords L)) :=
    ((coframeOf (hMix L s) (betaDiagramOf P') : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) with hG'def
  set r0 := hMix L s 0 with hr0def
  have hr0ne : r0 ≠ 0 := hMix_zero_ne (L := L) s
  have hUne : PowerSeries.constantCoeff ((PowerSeries.C r0⁻¹ * R) ^ m) ≠ 0 := by
    rw [map_pow, map_mul, PowerSeries.constantCoeff_C, hr0]
    exact pow_ne_zero _ (by simp [hr0ne])
  have hc : PowerSeries.coeff 0 Sx = ((-r0) ^ m)⁻¹ := by
    have := cong_iff.mp hSx 0 hM0
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      map_pow, map_neg]
    simp [hR, r0]
  have hGcoef : ∀ j < L.M, PowerSeries.coeff j G' =
      PowerSeries.coeff j ((PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹ * Sx) * Cv) := by
    intro j hj
    have h1 := congrArg (fun q => Polynomial.coeff q j) hdich
    simp only [coeff_tprod, if_pos hj] at h1
    rw [hG'def, Polynomial.coeff_coe, h1, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PowerSeries.coeff_C_mul, hCvdef, Polynomial.coeff_coe, div_eq_inv_mul]
  have hSS : Cong L.M (PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹ * Sx)
      (((PowerSeries.C r0⁻¹ * R) ^ m)⁻¹) := by
    have h1 := cong_mul (Cong.refl' (PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹)) hSx
    have h2 : PowerSeries.C (PowerSeries.coeff 0 Sx)⁻¹ * (((-R) ^ m)⁻¹) =
        ((PowerSeries.C r0⁻¹ * R) ^ m)⁻¹ := by
      symm
      rw [PowerSeries.inv_eq_iff_mul_eq_one hUne]
      have hVne : PowerSeries.constantCoeff ((-R) ^ m) ≠ 0 := by
        rw [map_pow, map_neg, hr0]
        exact pow_ne_zero _ (neg_ne_zero.mpr hr0ne)
      have hinv : ((-R) ^ m)⁻¹ * (-R) ^ m = 1 := PowerSeries.inv_mul_cancel _ hVne
      have hCC : PowerSeries.C ((-r0) ^ m) * (PowerSeries.C (-r0)⁻¹) ^ m = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ (neg_ne_zero.mpr hr0ne), one_pow,
          map_one]
      have hU : (PowerSeries.C r0⁻¹ * R) ^ m = (PowerSeries.C (-r0)⁻¹) ^ m * (-R) ^ m := by
        rw [← mul_pow]
        congr 1
        rw [inv_neg, map_neg]
        ring
      rw [hc, inv_inv, hU]
      calc PowerSeries.C ((-r0) ^ m) * ((-R) ^ m)⁻¹ * ((PowerSeries.C (-r0)⁻¹) ^ m * (-R) ^ m)
          = (PowerSeries.C ((-r0) ^ m) * (PowerSeries.C (-r0)⁻¹) ^ m) *
            (((-R) ^ m)⁻¹ * (-R) ^ m) := by ring
        _ = 1 := by rw [hCC, hinv, one_mul]
    rw [h2] at h1
    exact h1
  have hG : Cong L.M G' (((PowerSeries.C r0⁻¹ * R) ^ m)⁻¹ * Cv) :=
    cong_iff.mpr fun j hj => by
      rw [hGcoef j hj]
      exact cong_iff.mp (cong_mul hSS (Cong.refl' Cv)) j hj
  have hT' : (PowerSeries.C r0⁻¹ * N) ^ m * PowerSeries.map Ψ T = Cv ^ (m + 1) := by
    have := congrArg (PowerSeries.map Ψ) hT
    rw [map_mul, map_pow, hQ, map_pow, hC] at this
    exact this
  have key := col_series L.M m R N Cv G' (PowerSeries.map Ψ T) hR0 hCv0 hN0 hRN
    (by rw [hr0]; exact hG) (by rw [hr0]; exact hT')
  intro k hk
  have := key k hk
  rw [PowerSeries.coeff_map] at this
  rw [hG'def] at this
  rw [Polynomial.coeff_coe] at this
  exact this

end SkewRibbonRecognition.Comparison
