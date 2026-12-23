-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/FineChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/FineChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/FineChart.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.NeutralChartSupport
import SkewRibbonRecognition.Comparison.CoarseIndependence
import SkewRibbonRecognition.Comparison.BaseWaves

/-!
# The fine field of the landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:finite-block`): the responses are read
in the fine field, the coordinate field of every chart coordinate other than the positive returns,
and the positive coarse letters are independent over it.

The fine coordinates `FineCoords L` are the landing coordinates without the returned ones, embedded
by `fineEmb`; its rational field maps into the chart field by `fineMap = coordMap fineEmb`, which
makes the chart field an algebra over the fine field (`fineAlgebra`).  The grade-zero ordinary
chart has a fine model `(fineNeutralP, fineBaseG)` whose image is `(landingNeutralP, landingBaseG)`,
so every response of the grade-zero chart, and every variation of one along a fine coordinate, is the
image of the corresponding fine response.

* `fineMap_neutralP`, `fineMap_baseG`: the fine model maps to the grade-zero chart.
* `fine_coeffZ_ordinaryFP`, `fine_der_coeffZ_ordinaryFP`: the responses and their variations
  are images of fine ones.
* `returned_independent`: the returned coordinates are algebraically independent over the fine
  field.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable (L : LandingData)

/-- The fine coordinates: outside, waves, low numerator and low denominator. -/
abbrev FineCoords : Type :=
  (OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width) ⊕
    (Fin L.M × (OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width)) ⊕ (ℕ ⊕ ℕ)

/-- The embedding of the fine coordinates into the landing coordinates. -/
def fineEmb : FineCoords L → LandingCoords L :=
  Sum.elim Sum.inl (Sum.elim (fun w => .inr (.inl w)) fun q => .inr (.inr (.inl q)))

theorem fineEmb_injective : Function.Injective (fineEmb L) := by
  rintro (a | a | a) (b | b | b) h <;> simp_all [fineEmb]

/-- The range of the fine embedding misses exactly the returned coordinates. -/
theorem mem_range_fineEmb (c : LandingCoords L) :
    c ∈ Set.range (fineEmb L) ↔ ∀ m, c ≠ .inr (.inr (.inr m)) := by
  constructor
  · rintro ⟨a, rfl⟩ m h
    rcases a with a | a | a <;> simp [fineEmb] at h
  · intro h
    rcases c with c | c | c | m
    · exact ⟨.inl c, rfl⟩
    · exact ⟨.inr (.inl c), rfl⟩
    · exact ⟨.inr (.inr c), rfl⟩
    · exact absurd rfl (h m)

/-- The map of the fine field into the chart field. -/
noncomputable def fineMap : CoordField (FineCoords L) →+* CoordField (LandingCoords L) :=
  (coordMap (fineEmb L) (fineEmb_injective L)).toRingHom

theorem fineMap_coordElt (c : FineCoords L) : fineMap L (coordElt c) = coordElt (fineEmb L c) :=
  coordMap_coordElt _ _ c

theorem fineMap_injective : Function.Injective (fineMap L) := (fineMap L).injective

/-- The chart field as an algebra over the fine field. -/
noncomputable def fineAlgebra : Algebra (CoordField (FineCoords L)) (CoordField (LandingCoords L)) :=
  (fineMap L).toAlgebra

/-- **The positive coarse letters are independent over the fine field.** -/
theorem returned_independent :
    @AlgebraicIndependent _ (CoordField (FineCoords L)) _
      (fun j : ↥(Set.range (fineEmb L))ᶜ => (coordElt (j : LandingCoords L) :
        CoordField (LandingCoords L))) _ _ (fineAlgebra L) :=
  letI := fineAlgebra L
  algebraicIndependent_coordElt_compl (fineEmb L) (fun i => fineMap_coordElt L i)

/-- The fine model of the grade-zero numerator. -/
noncomputable def fineNeutralP : (CoordField (FineCoords L))[X] :=
  ∑ k ∈ lowPPositions L, C (coordElt (.inr (.inr (.inl k)))) * X ^ k +
    ∑ p : OutsideP L.μ.E L.μ.width, C (coordElt (.inl (.inl p))) * X ^ p.val.toNat

/-- The fine model of the wave-free ordinary denominator. -/
noncomputable def fineBaseG (t : ℕ) : (CoordField (FineCoords L))[X] :=
  X ^ t + ∑ k ∈ lowGPositions L t, C (coordElt (.inr (.inr (.inr k)))) * X ^ k +
    ∑ g : OutsideG L.μ.E L.μ.width, C (coordElt (.inl (.inr g))) * X ^ g.val.toNat

theorem fineMap_neutralP : (fineNeutralP L).map (fineMap L) = landingNeutralP L := by
  simp [fineNeutralP, landingNeutralP, Polynomial.map_sum, fineMap_coordElt, fineEmb, landingX,
    landingPC]

theorem fineMap_baseG (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) :
    (fineBaseG L t).map (fineMap L) = landingBaseG L s t := by
  rw [landingBaseG, ite_eq_right_iff.mpr (fun h => absurd h hmix), sub_zero]
  simp [fineBaseG, Polynomial.map_sum, fineMap_coordElt, fineEmb, landingX, landingGC]

theorem coeff_zero_fineBaseG_ne_zero (t : ℕ) : (fineBaseG L t).coeff 0 ≠ 0 := by
  classical
  have hr := period_pos (L := L)
  have h2 : (∑ g : OutsideG L.μ.E L.μ.width,
      C (coordElt (.inl (.inr g)) : CoordField (FineCoords L)) * X ^ g.val.toNat).coeff 0 = 0 := by
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [coeff_C_mul_X_pow]
    refine ite_eq_right fun he => ?_
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    omega
  unfold fineBaseG
  rw [coeff_add, coeff_add, coeff_X_pow, h2, add_zero, finset_sum_coeff]
  by_cases ht : t = 0
  · subst ht
    rw [Finset.sum_eq_zero fun k hk => by
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm
        (Finset.mem_filter.mp hk).2.1]]
    simp
  · have h0 : (0 : ℕ) ∈ lowGPositions L t :=
      Finset.mem_filter.mpr ⟨by simp, Ne.symm ht, by
        exact_mod_cast Endpoints.mem_betaY_iff.mpr ⟨Fin.last _, SkewGluing.Profile.zeta_last _⟩⟩
    rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)])
      (fun h => absurd h0 h), coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right (Ne.symm ht),
      zero_add]
    intro h
    have := partialField_coordElt (ι := FineCoords L) (.inr (.inr (.inr 0)))
      (.inr (.inr (.inr 0)))
    rw [h, map_zero, ite_eq_left rfl] at this
    exact zero_ne_one this

/-- The fine response series `P'/G'`. -/
noncomputable def fineH (t : ℕ) : PowerSeries (CoordField (FineCoords L)) :=
  (fineNeutralP L : PowerSeries (CoordField (FineCoords L))) *
    (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))⁻¹

theorem map_inv_of_constantCoeff_ne_zero {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (f : PowerSeries K) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.map φ f⁻¹ = (PowerSeries.map φ f)⁻¹ := by
  have h1 : PowerSeries.map φ f * PowerSeries.map φ f⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hf, map_one]
  have h2 : PowerSeries.constantCoeff (PowerSeries.map φ f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero φ).mpr hf
  rw [PowerSeries.eq_inv_iff_mul_eq_one h2, mul_comm, h1]

/-- **The grade-zero series is the image of the fine series.** -/
theorem map_fineH (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed) :
    PowerSeries.map (fineMap L) (fineH L t)
      = (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
          landingBaseGinv (L := L) s t := by
  unfold fineH landingBaseGinv
  rw [map_mul, map_inv_of_constantCoeff_ne_zero, ← Polynomial.polynomial_map_coe,
    ← Polynomial.polynomial_map_coe, fineMap_neutralP, fineMap_baseG L s t hmix]
  rw [Polynomial.constantCoeff_coe]
  exact coeff_zero_fineBaseG_ne_zero L t

/-- The fine fixed block is invertible when the grade-zero one is. -/
theorem isUnit_fine_fixedBlock (s t r : ℕ) (hmix : ¬ L.μ.case.IsMixed) {k : ℕ}
    (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet ((landingNeutralP L : PowerSeries
      (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s t)) r B₀ C₀).det) :
    IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det := by
  rw [← map_fineH L s t hmix] at hD
  have e : alphabet (PowerSeries.map (fineMap L) (fineH L t))
      = fun m => fineMap L (alphabet (fineH L t) m) := funext (alphabet_map _ _)
  rw [e, fixedBlock_map, show ((fixedBlock (alphabet (fineH L t)) r B₀ C₀).map
      (PowerSeries.map (fineMap L))).det = PowerSeries.map (fineMap L)
        (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det from
      (RingHom.map_det (PowerSeries.map (fineMap L)) _).symm] at hD
  rw [PowerSeries.isUnit_iff_constantCoeff] at hD ⊢
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hD
  exact (isUnit_iff_ne_zero.mpr (fun h => by
    rw [h, map_zero] at hD; exact not_isUnit_zero hD))

/-- **The grade-zero responses are images of fine responses.** -/
theorem fine_coeffZ_ordinaryFP (s₀ t r : ℕ) (hmix : ¬ L.μ.case.IsMixed) {k : ℕ}
    (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (i n : ℤ) :
    coeffZ n (ordinaryFP (chartAlphabet (landingNeutralP L) (landingBaseG L s₀ t)) r s δ B₀ C₀ i)
      = fineMap L (coeffZ n (ordinaryFP (alphabet (fineH L t)) r s δ B₀ C₀ i)) := by
  rw [map_coeffZ_ordinaryFP _ _ r s δ B₀ C₀ hD, map_fineH L s₀ t hmix, landingNeutral_alphabet_eq]

/-- **A fine derivation of a grade-zero response is the image of the fine derivation.** -/
theorem fine_der_coeffZ_ordinaryFP (s₀ t r : ℕ) (hmix : ¬ L.μ.case.IsMixed) {k : ℕ}
    (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (c : FineCoords L) (i n : ℤ) :
    partialField (fineEmb L c) (coeffZ n (ordinaryFP
      (chartAlphabet (landingNeutralP L) (landingBaseG L s₀ t)) r s δ B₀ C₀ i))
      = fineMap L (partialField c (coeffZ n (ordinaryFP (alphabet (fineH L t)) r s δ B₀ C₀ i))) := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  have hφ : ∀ x, fineMap L (partialField c x) = partialField (fineEmb L c) (fineMap L x) :=
    fun x => (partialField_coordMap _ _ c x).symm
  have h := map_coeffZ_serDer_ordinaryFP (fineMap L) (partialField c) (partialField (fineEmb L c))
    hφ (fineH L t) r s δ B₀ C₀ hD i n
  rw [map_fineH L s₀ t hmix, ← landingNeutral_alphabet_eq] at h
  rw [← h]
  congr 1
  unfold coeffZ
  split_ifs
  · exact (map_zero _).symm
  · rw [coeff_serDer]

/-- **A returned derivation kills every fine response.** -/
theorem returned_der_fine (m : ℕ) (x : CoordField (FineCoords L)) :
    partialField (.inr (.inr (.inr m)) : LandingCoords L) (fineMap L x) = 0 :=
  partialField_coordMap_compl _ _ _ (fun h => ((mem_range_fineEmb L _).mp h m) rfl) x

end SkewRibbonRecognition.Comparison
