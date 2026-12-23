-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed2Euler.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed2Euler.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed2Euler.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixedLink
import SkewRibbonRecognition.Comparison.LandingStageC2Kind
import SkewRibbonRecognition.Comparison.LandingPulses
import SkewRibbonRecognition.Comparison.LandingWaves

/-!
# The coherent degree of the mixed responses

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`), the
last paragraph of its proof: "The mixed clock has coherent degree zero, while a numerator response
has degree `-1`; therefore every positive-order numerator response vanishes."

On the wave-free chart of a mixed landing the numerator is `landingNeutralP` (it carries no
returned shift) and the denominator `landingBaseG` has no numerator coordinate.  The derivation
`mixedEuler = ∑ x_c ∂_c` over the numerator coordinates (low and outside) therefore sends every
letter of the alphabet to itself, and:

* `mixedEuler_mixedFP`, `mixedEuler_mixedFG`: the numerator response has coherent degree `-1`, the
  denominator response degree `0`.
* `mixedEuler_landingF₁`: the same for the entries of the first response `landingF₁`.
* `landingF₁_inl_eq_zero_of_stationary`: a numerator entry of `landingF₁` whose derivatives along
  the numerator coordinates all vanish is zero.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

/-- The algebra structure the partial derivations of the coordinate field are written against. -/
noncomputable local instance (priority := 2000) oreAlgM2 {ι : Type*} :
    Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable (L : LandingData)

/-- The numerator coordinates of the landing chart: low and outside. -/
noncomputable def mixedEulerSet : Finset (LandingCoords L) :=
  (lowPPositions L).image (fun k => (.inr (.inr (.inl (.inl k))) : LandingCoords L)) ∪
    (Finset.univ : Finset (OutsideP L.μ.E L.μ.width)).image (landingPC L)

/-- The infinitesimal coherent scaling `∑ x_c ∂_c` of the numerator coordinates. -/
noncomputable def mixedEuler :
    Derivation ℚ (CoordField (LandingCoords L)) (CoordField (LandingCoords L)) :=
  ∑ c ∈ mixedEulerSet L, coordElt c • partialField c

variable {L}

theorem mixedEuler_apply (f : CoordField (LandingCoords L)) :
    mixedEuler L f = ∑ c ∈ mixedEulerSet L, coordElt c * partialField c f := by
  simp [mixedEuler]

theorem mixedEuler_landingX (c : LandingCoords L) :
    mixedEuler L (landingX L c) = if c ∈ mixedEulerSet L then landingX L c else 0 := by
  unfold landingX
  rw [mixedEuler_apply]
  simp only [partialField_coordElt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (mixedEulerSet L) c (fun c' => coordElt c')]

theorem lowP_mem_mixedEulerSet {k : ℕ} (hk : k ∈ lowPPositions L) :
    (.inr (.inr (.inl (.inl k))) : LandingCoords L) ∈ mixedEulerSet L := by
  unfold mixedEulerSet
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)

theorem outP_mem_mixedEulerSet (p : OutsideP L.μ.E L.μ.width) :
    landingPC L p ∈ mixedEulerSet L := by
  unfold mixedEulerSet
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)

theorem lowG_not_mem_mixedEulerSet (k : ℕ) :
    (.inr (.inr (.inl (.inr k))) : LandingCoords L) ∉ mixedEulerSet L := by
  unfold mixedEulerSet
  simp [landingPC]

theorem outG_not_mem_mixedEulerSet (g : OutsideG L.μ.E L.μ.width) :
    landingGC L g ∉ mixedEulerSet L := by
  unfold mixedEulerSet
  simp [landingPC, landingGC]

theorem returned_not_mem_mixedEulerSet (m : ℕ) :
    (.inr (.inr (.inr m)) : LandingCoords L) ∉ mixedEulerSet L := by
  unfold mixedEulerSet
  simp [landingPC]

/-- The wave-free numerator of a mixed landing is the grade-zero numerator. -/
theorem landingBaseP_mixed (s : ℕ) (hmix : L.μ.case.IsMixed) :
    landingBaseP L s = landingNeutralP L := by
  unfold landingBaseP landingNeutralP
  rw [ite_eq_left hmix, add_zero]

/-- The numerator coefficients have coherent degree `1`. -/
theorem mixedEuler_neutralP (n : ℕ) :
    mixedEuler L ((landingNeutralP L).coeff n) = (landingNeutralP L).coeff n := by
  unfold landingNeutralP
  rw [coeff_add, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs
    · rw [mixedEuler_landingX, ite_eq_left (lowP_mem_mixedEulerSet hk)]
    · exact map_zero _
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [mixedEuler_landingX, ite_eq_left (outP_mem_mixedEulerSet p)]
    · exact map_zero _

/-- The denominator coefficients of a mixed landing have coherent degree `0`. -/
theorem mixedEuler_baseG (s t n : ℕ) :
    mixedEuler L ((landingBaseG L s t).coeff n) = 0 := by
  unfold landingBaseG
  rw [coeff_sub, coeff_add, coeff_add, Polynomial.coeff_X_pow, coeff_sum_C_mul_X_pow,
    coeff_sum_C_mul_X_pow, map_sub, map_add, map_add, map_sum, map_sum]
  have hz : ∀ x : CoordField (LandingCoords L), x ∈ ({0, 1} : Set _) → mixedEuler L x = 0 := by
    rintro x (rfl | rfl)
    · exact map_zero _
    · exact Derivation.map_one_eq_zero _
  have h1 : mixedEuler L (if n = t then (1 : CoordField (LandingCoords L)) else 0) = 0 := by
    split_ifs
    · exact Derivation.map_one_eq_zero _
    · exact map_zero _
  have h2 : ∑ k ∈ lowGPositions L t, mixedEuler L
      (if n = k then landingX L (.inr (.inr (.inl (.inr k)))) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      split_ifs
      · rw [mixedEuler_landingX, ite_eq_right (lowG_not_mem_mixedEulerSet k)]
      · exact map_zero _
  have h3 : ∑ g : OutsideG L.μ.E L.μ.width, mixedEuler L
      (if n = g.val.toNat then landingX L (landingGC L g) else 0) = 0 :=
    Finset.sum_eq_zero fun g _ => by
      split_ifs
      · rw [mixedEuler_landingX, ite_eq_right (outG_not_mem_mixedEulerSet g)]
      · exact map_zero _
  have h4 : mixedEuler L ((if L.μ.case.IsMixed then
      returnedShift L.M L.μ.period.toNat s (landingR L) else 0).coeff n) = 0 := by
    split_ifs
    · unfold returnedShift landingR
      rw [coeff_sum_C_mul_X_pow, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs
      · rw [mixedEuler_landingX, ite_eq_right (returned_not_mem_mixedEulerSet _)]
      · exact map_zero _
    · simp
  rw [h1, h2, h3, h4]; simp

variable (L)

/-- The inverse denominator power series of the wave-free chart is annihilated. -/
theorem serDer_mixedEuler_baseGinv (s t : ℕ) :
    serDer (mixedEuler L) (landingBaseGinv (L := L) s t) = 0 := by
  refine serDer_inv_of_serDer_eq_zero _ _ _ (landingBaseGinv_mul s t) ?_
  ext n
  rw [coeff_serDer, Polynomial.coeff_coe, mixedEuler_baseG, map_zero]

/-- **The coherent scaling fixes every letter of the wave-free mixed alphabet.** -/
theorem mixedEuler_alphabet (s t : ℕ) (hmix : L.μ.case.IsMixed) (m : ℤ) :
    mixedEuler L (landingBaseAlphabet L s t m) = landingBaseAlphabet L s t m := by
  unfold landingBaseAlphabet
  rw [chartAlphabet_eq_alphabet, landingBaseP_mixed s hmix]
  have hP : serDer (mixedEuler L) (landingNeutralP L : PowerSeries (CoordField (LandingCoords L)))
      = (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) := by
    ext n; rw [coeff_serDer, Polynomial.coeff_coe, mixedEuler_neutralP]
  have hG : serDer (mixedEuler L) (landingBaseGinv (L := L) s t) = 0 :=
    serDer_mixedEuler_baseGinv L s t
  have hGi : (((landingBaseG L s t : (CoordField (LandingCoords L))[X]) :
      PowerSeries (CoordField (LandingCoords L)))⁻¹) = landingBaseGinv (L := L) s t := rfl
  have hH : serDer (mixedEuler L) ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L)))
      * (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))⁻¹)
      = (landingNeutralP L : PowerSeries (CoordField (LandingCoords L)))
        * (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))⁻¹ := by
    rw [Derivation.leibniz, hP, hGi, hG]
    simp only [smul_eq_mul]
    ring
  unfold alphabet
  split_ifs
  · rw [← coeff_serDer, hH]
  · exact map_zero _

variable {L}

section Degrees

variable {k : ℕ}

theorem serDer_mixedEll_euler (d : Derivation ℚ (CoordField (LandingCoords L))
      (CoordField (LandingCoords L)))
    (h : ℤ → CoordField (LandingCoords L)) (hE : ∀ m, d (h m) = h m) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) :
    serDer d (mixedEll h r B₀ C₀ σ b) = - mixedEll h r B₀ C₀ σ b := by
  set D := fixedBlock h r B₀ C₀
  have hDv : D.map (serDer d) = D := by
    refine Matrix.ext fun b c' => ?_
    have := serDer_respSeries_euler d h hE r (B₀ b - C₀ c')
    simpa [D, fixedBlock] using this
  have hinv : D⁻¹.map (serDer d) = -D⁻¹ := by
    have := derivation_inv (serDer d) D hD
    simp only [derMatrix, hDv] at this
    have h2 : D⁻¹ * D * D⁻¹ = D⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]
    rw [this, h2]
  have := congrFun (congrFun hinv σ) b
  simpa [mixedEll, D] using this

theorem serDer_mixedTheta_euler (d : Derivation ℚ (CoordField (LandingCoords L))
      (CoordField (LandingCoords L)))
    (h : ℤ → CoordField (LandingCoords L)) (hE : ∀ m, d (h m) = h m) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (x : ℤ) :
    serDer d (mixedTheta h r B₀ C₀ σ x) = 0 := by
  unfold mixedTheta
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, serDer_mixedEll_euler d h hE r B₀ C₀ hD σ,
    serDer_respSeries_euler d h hE]
  refine Finset.sum_eq_zero fun b _ => ?_
  ring

/-- **Coherent degree `-1` of the mixed numerator response.** -/
theorem serDer_mixedFP_euler (d : Derivation ℚ (CoordField (LandingCoords L))
      (CoordField (LandingCoords L)))
    (h : ℤ → CoordField (LandingCoords L)) (hE : ∀ m, d (h m) = h m) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (δ i : ℤ) :
    serDer d (mixedFP h r B₀ C₀ σ δ i) = - mixedFP h r B₀ C₀ σ δ i := by
  classical
  unfold mixedFP
  by_cases hb : ∃ b, B₀ b = i - δ
  · rw [dite_eq_left hb]
    exact serDer_mixedEll_euler d h hE r B₀ C₀ hD σ _
  · rw [dite_eq_right hb]; simp

/-- **Coherent degree `0` of the mixed denominator response.** -/
theorem serDer_mixedFG_euler (d : Derivation ℚ (CoordField (LandingCoords L))
      (CoordField (LandingCoords L)))
    (h : ℤ → CoordField (LandingCoords L)) (hE : ∀ m, d (h m) = h m) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (δ j : ℤ) :
    serDer d (mixedFG h r B₀ C₀ σ δ j) = 0 := by
  unfold mixedFG
  rw [map_neg, serDer_mixedTheta_euler d h hE r B₀ C₀ hD σ, neg_zero]

end Degrees

/-- **The first response of a mixed landing has coherent degree `-1` on the numerator entries and
`0` on the denominator entries**, whenever the fixed block of the wave-free alphabet at the native
lists is invertible. -/
theorem mixedEuler_landingF₁ (hmix : L.μ.case.IsMixed) (s t : ℕ)
    (σ : Fin (landingRows L).card)
    (hD : IsUnit (fixedBlock (landingBaseAlphabet L s t) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card)).det)
    (i : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) :
    mixedEuler L (landingF₁ L s t σ i)
      = Sum.elim (fun _ => -landingF₁ L s t σ i) (fun _ => 0) i := by
  have hE := mixedEuler_alphabet L s t hmix
  unfold landingF₁
  rw [ite_eq_left hmix]
  rcases i with p | g
  · simp only [firstResponse, Sum.elim_inl]
    rw [← coeff_serDer, serDer_mixedFP_euler _ _ hE _ _ _ hD, map_neg]
  · simp only [firstResponse, Sum.elim_inr]
    rw [← coeff_serDer, serDer_mixedFG_euler _ _ hE _ _ _ hD, map_zero]

/-- **`F_{1,P} = 0` from coherent degree `-1`.**  A numerator entry of the first response of a
mixed landing that is stationary along every numerator coordinate (low and outside) is zero. -/
theorem landingF₁_inl_eq_zero_of_stationary (hmix : L.μ.case.IsMixed) (s t : ℕ)
    (σ : Fin (landingRows L).card)
    (hD : IsUnit (fixedBlock (landingBaseAlphabet L s t) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card)).det)
    (p : OutsideP L.μ.E L.μ.width)
    (hst : ∀ c ∈ mixedEulerSet L, partialField c (landingF₁ L s t σ (.inl p)) = 0) :
    landingF₁ L s t σ (.inl p) = 0 := by
  have h1 := mixedEuler_landingF₁ hmix s t σ hD (.inl p)
  rw [mixedEuler_apply, Finset.sum_eq_zero fun c hc => by rw [hst c hc, mul_zero]] at h1
  simpa using h1.symm

end SkewRibbonRecognition.Comparison
