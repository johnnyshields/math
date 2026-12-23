-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/FineWeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/FineWeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/FineWeight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Fine
import SkewRibbonRecognition.Comparison.WeightSeries

/-!
# The weight grading of the fine response and of the first matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` ("Its actual weight
`nr + s + δ - i`"), on the fine series `H = P'/G'` of an ordinary landing.

The fine coordinates `P'_i`, `G'_j` have weight `i - t`, `j - t` (the denominator being normalized
at `G'_t = 1`), the waves have weight `0`.

* `fineWeight`: the derivation `∑ w(c) x_c ∂_c`; `fineWeight_alphabet_fineH`: it sends the letter
  `h_m` of the fine alphabet to `m h_m`.
* `fineWeight_fineF`: the fine response `F_{n, o}` has weight `s - (i_o - δ) + n r`.
* `fineWeight_fineA`: the first matrix entry `A_{o j}` has weight
  `s + r + δ - i_o - i_j + t`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgW {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- The weight of a fine coordinate: `i - t` at a numerator or denominator coefficient of position
`i`, and `0` on the waves. -/
def fineCoordWeight (L : LandingData) (t : ℕ) : FineCoords L → ℤ
  | .inl (.inl p) => (p.val.toNat : ℤ) - t
  | .inl (.inr g) => (g.val.toNat : ℤ) - t
  | .inr (.inl _) => 0
  | .inr (.inr (.inl k)) => (k : ℤ) - t
  | .inr (.inr (.inr k)) => (k : ℤ) - t

/-- The coordinates carried by the fine series. -/
noncomputable def weightSet (L : LandingData) (t : ℕ) : Finset (FineCoords L) :=
  eulerSet L ∪ (lowGPositions L t).image (fun k => (.inr (.inr (.inr k)) : FineCoords L)) ∪
    (Finset.univ : Finset (OutsideG L.μ.E L.μ.width)).image (fun g => (.inl (.inr g) : FineCoords L))

/-- The infinitesimal weight scaling `∑ w(c) x_c ∂_c`. -/
noncomputable def fineWeight (L : LandingData) (t : ℕ) :
    Derivation ℚ (CoordField (FineCoords L)) (CoordField (FineCoords L)) :=
  ∑ c ∈ weightSet L t, ((fineCoordWeight L t c : ℤ) : CoordField (FineCoords L)) •
    (coordElt c • partialField c)

theorem fineWeight_apply (t : ℕ) (f : CoordField (FineCoords L)) :
    fineWeight L t f = ∑ c ∈ weightSet L t,
      ((fineCoordWeight L t c : ℤ) : CoordField (FineCoords L)) * (coordElt c * partialField c f) := by
  simp [fineWeight]

theorem fineWeight_coordElt (t : ℕ) (c : FineCoords L) :
    fineWeight L t (coordElt c)
      = if c ∈ weightSet L t then ((fineCoordWeight L t c : ℤ) : CoordField (FineCoords L)) * coordElt c
        else 0 := by
  rw [fineWeight_apply]
  simp only [partialField_coordElt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (weightSet L t) c
    (fun c' => ((fineCoordWeight L t c' : ℤ) : CoordField (FineCoords L)) * coordElt c')]

theorem lowPC_mem_weightSet {t k : ℕ} (hk : k ∈ lowPPositions L) :
    (lowPC k : FineCoords L) ∈ weightSet L t :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (lowPC_mem_eulerSet hk))

theorem outPC_mem_weightSet {t : ℕ} (p : OutsideP L.μ.E L.μ.width) :
    (outPC p : FineCoords L) ∈ weightSet L t :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (outPC_mem_eulerSet p))

theorem lowGC_mem_weightSet {t k : ℕ} (hk : k ∈ lowGPositions L t) :
    (lowGC k : FineCoords L) ∈ weightSet L t :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))

theorem outGC_mem_weightSet {t : ℕ} (g : OutsideG L.μ.E L.μ.width) :
    (outGC g : FineCoords L) ∈ weightSet L t :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)

/-- **The numerator coefficient `P'_n` has weight `n - t`.** -/
theorem fineWeight_neutralP (t n : ℕ) :
    fineWeight L t ((fineNeutralP L).coeff n)
      = (((n : ℤ) - t : ℤ) : CoordField (FineCoords L)) * (fineNeutralP L).coeff n := by
  rw [der_coeff_fineNeutralP, coeff_fineNeutralP, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · subst h
      rw [fineWeight_coordElt, if_pos (lowPC_mem_weightSet hk)]
      simp [fineCoordWeight, lowPC]
    · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [fineWeight_coordElt, if_pos (outPC_mem_weightSet p)]
      simp [fineCoordWeight, outPC, h]
    · simp

/-- **The denominator coefficient `G'_n` has weight `n - t`.** -/
theorem fineWeight_baseG (t n : ℕ) :
    fineWeight L t ((fineBaseG L t).coeff n)
      = (((n : ℤ) - t : ℤ) : CoordField (FineCoords L)) * (fineBaseG L t).coeff n := by
  rw [der_coeff_fineBaseG, coeff_fineBaseG]
  have h1 : (((n : ℤ) - t : ℤ) : CoordField (FineCoords L)) * (if n = t then 1 else 0) = 0 := by
    split_ifs with h
    · subst h; simp
    · simp
  rw [mul_add, mul_add, h1, zero_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · subst h
      rw [fineWeight_coordElt, if_pos (lowGC_mem_weightSet hk)]
      simp [fineCoordWeight, lowGC]
    · simp
  · refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · rw [fineWeight_coordElt, if_pos (outGC_mem_weightSet g)]
      simp [fineCoordWeight, outGC, h]
    · simp

/-- **The weight scaling gives the letter `h_m` of the fine alphabet the weight `m`.** -/
theorem fineWeight_alphabet_fineH (t : ℕ) (m : ℤ) :
    fineWeight L t (alphabet (fineH L t) m) = (m : CoordField (FineCoords L)) * alphabet (fineH L t) m := by
  set d := fineWeight L t
  have hP : serDerW d 1 (fineNeutralP L : PowerSeries (CoordField (FineCoords L)))
      = PowerSeries.C (-(t : CoordField (FineCoords L))) * (fineNeutralP L : PowerSeries _) := by
    ext n
    rw [coeff_serDerW, coeff_C_mul, Polynomial.coeff_coe, fineWeight_neutralP]
    push_cast; ring
  have hG : serDerW d 1 (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))
      = PowerSeries.C (-(t : CoordField (FineCoords L))) * (fineBaseG L t : PowerSeries _) := by
    ext n
    rw [coeff_serDerW, coeff_C_mul, Polynomial.coeff_coe, fineWeight_baseG]
    push_cast; ring
  set G : PowerSeries (CoordField (FineCoords L)) := (fineBaseG L t : PowerSeries (CoordField (FineCoords L)))
  have hGi : serDerW d 1 G⁻¹ = PowerSeries.C (t : CoordField (FineCoords L)) * G⁻¹ := by
    have h0 := fineBaseGinv_mul (L := L) t
    have h1 : serDerW d 1 (G⁻¹ * G) = 0 := by
      rw [h0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hG] at h1
    simp only [smul_eq_mul] at h1
    have h2 : G⁻¹ * G = 1 := h0
    calc serDerW d 1 G⁻¹ = (G⁻¹ * G) * serDerW d 1 G⁻¹ := by rw [h2, one_mul]
      _ = G⁻¹ * (G * serDerW d 1 G⁻¹ + G⁻¹ * (PowerSeries.C (-(t : CoordField (FineCoords L))) * G)
            ) - G⁻¹ * G⁻¹ * (PowerSeries.C (-(t : CoordField (FineCoords L))) * G) := by ring
      _ = _ := by
        have : G * serDerW d 1 G⁻¹ + G⁻¹ * (PowerSeries.C (-(t : CoordField (FineCoords L))) * G) = 0 := by
          rw [← h1]; ring
        rw [this]
        have hC : PowerSeries.C (-(t : CoordField (FineCoords L))) = -PowerSeries.C (t : CoordField (FineCoords L)) := map_neg _ _
        rw [hC]
        calc _ = -(G⁻¹ * G⁻¹ * (-PowerSeries.C (t : CoordField (FineCoords L)) * G)) := by ring
          _ = PowerSeries.C (t : CoordField (FineCoords L)) * (G⁻¹ * G) * G⁻¹ := by ring
          _ = _ := by rw [h2]; ring
  have hH : serDerW d 1 (fineH L t) = 0 := by
    unfold fineH
    rw [Derivation.leibniz, hP, hGi]
    simp only [smul_eq_mul, map_neg]
    ring
  unfold alphabet
  split_ifs with hm
  · have := congrArg (coeff m.toNat) hH
    rw [coeff_serDerW] at this
    have h2 : ((m.toNat : ℤ)) = m := Int.toNat_of_nonneg hm
    simp only [map_zero] at this
    have h3 : (m : CoordField (FineCoords L)) = (m.toNat : CoordField (FineCoords L)) := by
      rw [← Int.cast_natCast (R := CoordField (FineCoords L)) m.toNat, h2]
    rw [h3]
    simpa [sub_eq_zero] using this
  · simp

theorem der_coeffZ_of_weight {K : Type*} [CommRing K] [Algebra ℚ K] (d : Derivation ℚ K K) (r : ℕ)
    (f : K⟦X⟧) (w : ℤ) (hf : serDerW d r f = PowerSeries.C (w : K) * f) (n : ℤ) :
    d (coeffZ n f) = ((w + r * n : ℤ) : K) * coeffZ n f := by
  unfold coeffZ
  split_ifs with hn
  · simp
  · have := congrArg (coeff n.toNat) hf
    rw [coeff_serDerW, coeff_C_mul] at this
    have h2 : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
    have h3 : (((r * n.toNat : ℕ) : K)) = ((r * n : ℤ) : K) := by
      have e : (r * n : ℤ) = ((r * n.toNat : ℕ) : ℤ) := by push_cast; rw [h2]
      rw [e, Int.cast_natCast]
    rw [h3] at this
    push_cast at this ⊢
    linear_combination this

variable {k : ℕ}

/-- **The fine response `F_{n, o}` has weight `s - (i_o - δ) + n r`.** -/
theorem fineWeight_fineF (t r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (n : ℤ) (o : OutIn L) :
    fineWeight L t (fineF L t r s δ B₀ C₀ n o)
      = ((s - ((inPos L o : ℤ) - δ) + r * n : ℤ) : CoordField (FineCoords L)) *
          fineF L t r s δ B₀ C₀ n o := by
  unfold fineF
  exact der_coeffZ_of_weight _ r _ _
    (serDerW_kindF _ _ (fineWeight_alphabet_fineH t) _ r s δ B₀ C₀ hD _) n

/-- A coordinate derivative shifts the weight by minus the weight of the coordinate:
`[W, ∂_c] = -w(c) ∂_c`. -/
theorem partialField_fineWeight (t : ℕ) (c : FineCoords L) (f : CoordField (FineCoords L)) :
    partialField c (fineWeight L t f)
      = fineWeight L t (partialField c f)
        + (if c ∈ weightSet L t then ((fineCoordWeight L t c : ℤ) : CoordField (FineCoords L)) *
            partialField c f else 0) := by
  have key : ∀ c' ∈ weightSet L t,
      partialField c (((fineCoordWeight L t c' : ℤ) : CoordField (FineCoords L)) *
          (coordElt c' * partialField c' f))
        = ((fineCoordWeight L t c' : ℤ) : CoordField (FineCoords L)) *
            (coordElt c' * partialField c' (partialField c f))
          + (if c = c' then ((fineCoordWeight L t c' : ℤ) : CoordField (FineCoords L)) *
              partialField c' f else 0) := by
    intro c' _
    have hint : partialField c (((fineCoordWeight L t c' : ℤ) : CoordField (FineCoords L))) = 0 := by
      have : ((fineCoordWeight L t c' : ℤ) : CoordField (FineCoords L))
          = algebraMap ℚ _ ((fineCoordWeight L t c' : ℤ) : ℚ) := by simp
      rw [this]; exact (partialField c).map_algebraMap _
    rw [Derivation.leibniz, Derivation.leibniz, hint, partialField_coordElt,
      partialField_comm c c' f]
    by_cases hcc : c = c'
    · subst hcc; simp only [if_true, smul_eq_mul]; ring
    · simp only [hcc, if_false, smul_eq_mul]; ring
  rw [fineWeight_apply, fineWeight_apply, map_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq]

/-- **The first matrix entry `A_{o j}` has weight `s + r + δ - i_o - i_j + t`.** -/
theorem fineWeight_fineA (t r : ℕ) (s δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (o j : OutIn L) :
    fineWeight L t (fineA t r s δ B₀ C₀ o j)
      = ((s + r + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ) : ℤ) : CoordField (FineCoords L)) *
          fineA t r s δ B₀ C₀ o j := by
  have h := partialField_fineWeight t (inFine L j) (fineF L t r s δ B₀ C₀ 1 o)
  rw [fineWeight_fineF t r s δ B₀ C₀ hD] at h
  have hm : inFine L j ∈ weightSet L t := by
    cases j
    · exact outPC_mem_weightSet _
    · exact outGC_mem_weightSet _
  have hw : fineCoordWeight L t (inFine L j) = (inPos L j : ℤ) - t := by
    cases j <;> simp [fineCoordWeight, inFine, inPos]
  rw [if_pos hm, hw] at h
  have hc : partialField (inFine L j) (((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) :
      CoordField (FineCoords L)) * fineF L t r s δ B₀ C₀ 1 o)
      = ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : CoordField (FineCoords L)) *
        partialField (inFine L j) (fineF L t r s δ B₀ C₀ 1 o) := by
    have : ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : CoordField (FineCoords L))
        = algebraMap ℚ _ ((s - ((inPos L o : ℤ) - δ) + r * 1 : ℤ) : ℚ) := by simp
    rw [Derivation.leibniz, this, (partialField (inFine L j)).map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
  rw [hc] at h
  unfold fineA
  push_cast at h ⊢
  linear_combination (-1 : CoordField (FineCoords L)) * h

end SkewRibbonRecognition.Comparison
