/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCoefficientBirth
import SkewRestorationBash.MixedProductBirthRecurrence
import SkewCornerDescent.Matrix.PrimeOrder

/-!
# Actual prime orders in the first coframe product

A cleared polynomial coefficient is interpreted in the original selected local ring.
The conversion to the clipped pole order preserves the genuine signed cofactor in the
monic coordinate and uses no specialization of a singular inverse.
-/

open scoped BigOperators Matrix MonomialOrder WithZero

namespace SkewRestorationBash

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open IsDedekindDomain.HeightOneSpectrum WithZero

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)

private theorem selected_original_value_of_not_dvd (f : Lambda)
    (hf : ¬ cellSchur D hD.1 ∣ f) : selectedCoframeValuation c (originalMap f) = 1 := by
  change (Polynomial.idealX (OtherField c.top)).valuation
    (FractionRing (Polynomial (OtherField c.top))) (c.normalFieldMap (originalMap f)) = _
  rw [c.normalFieldMap_originalMap]
  change (Polynomial.idealX (OtherField c.top)).valuation
    (FractionRing (Polynomial (OtherField c.top)))
    (algebraMap _ _ (c.normalChart f)) = _
  rw [valuation_of_algebraMap, intValuation_eq_one_iff, Polynomial.idealX_span,
    Ideal.mem_span_singleton]
  have hnd : ¬cellSchur D hD.1 ^ 1 ∣ f := by simpa only [pow_one] using hf
  simpa only [pow_one] using (c.normalChart_prime_pow_dvd_iff f 1).not.mpr hnd

private theorem selected_regular_value (a : c.RegularRing) :
    selectedCoframeValuation c (c.regularEmbedding a) ≤ 1 := by
  obtain ⟨⟨f, y⟩, h⟩ := IsLocalization.mk'_surjective c.selectedIdeal.primeCompl a
  change IsLocalization.mk' c.RegularRing f y = a at h
  have hy : ¬cellSchur D hD.1 ∣ (y : Lambda) :=
    fun hd => y.property ((c.mem_selectedIdeal _).mpr hd)
  rw [← h, c.regularEmbedding_fraction, map_div₀, selected_original_value_of_not_dvd c _ hy,
    div_one]
  exact selected_coframe_valuation_polynomial c f

private theorem selected_monic_value :
    selectedCoframeValuation c (c.regularEmbedding (selectedBirthMonic c)) = exp (-1 : ℤ) := by
  rw [selected_birth_monic_embedding, map_div₀, selected_coframe_valuation_prime,
    selected_original_value_of_not_dvd c _ c.not_dvd_coefficient, div_one]

/-- A genuinely regular local clearing bounds the actual physical pole order. -/
theorem selected_pole_order_le_of_monic_clear (x : actualField) (k : ℕ) (a : c.RegularRing)
    (ha : c.regularEmbedding a = c.regularEmbedding (selectedBirthMonic c) ^ k * x) :
    coframePoleOrder (selectedCoframeValuation c) x ≤ k := by
  have hv := selected_regular_value c a
  rw [ha, map_mul, map_pow, selected_monic_value c, ← WithZero.exp_nsmul] at hv
  apply (coframe_pole_order_le_iff _ _ _).mpr
  have he : exp (k • (-1 : ℤ)) = (exp (k : ℤ))⁻¹ := by
    rw [← WithZero.exp_neg]
    congr 1
    simp
  rw [he, inv_mul_le_iff₀ WithZero.exp_pos, mul_one] at hv
  exact hv

/-- A nonzero residue of the monic clearing gives exactly the actual physical
order. Replacing the monic factor by the selected whole rescales the numerator
by a power of its regular nonzero signed top cofactor. -/
theorem selected_pole_order_eq_of_monic_clear (x : actualField) (k : ℕ) (a : c.RegularRing)
    (ha : c.regularEmbedding a = c.regularEmbedding (selectedBirthMonic c) ^ k * x)
    (hr : c.regularResidue a ≠ 0) : coframePoleOrder (selectedCoframeValuation c) x = k := by
  obtain ⟨⟨f, y⟩, h⟩ := IsLocalization.mk'_surjective c.selectedIdeal.primeCompl a
  change IsLocalization.mk' c.RegularRing f y = a at h
  have hy := c.regularDenominator_residue_ne_zero y
  have hf : c.residueMap f ≠ 0 := by
    intro hz
    apply hr
    rw [← h, c.regularResidue_fraction, hz, zero_div]
  have hcoef : originalMap c.coefficient ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).mpr c.coefficient_ne_zero
  rw [← h, c.regularEmbedding_fraction, selected_birth_monic_embedding, div_pow] at ha
  have hf' : c.residueMap (f * c.coefficient ^ k) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hf
      (pow_ne_zero _ ((c.residueMap_ne_zero_iff _).mpr c.not_dvd_coefficient))
  apply selected_coframe_pole_order_of_cleared_fraction c x k (f * c.coefficient ^ k) y hf' hy
  rw [map_mul, map_pow]
  calc
    _ = originalMap c.coefficient ^ k *
        ((originalMap (cellSchur D hD.1) ^ k / originalMap c.coefficient ^ k) * x) := by
      field_simp [hcoef]
    _ = originalMap c.coefficient ^ k * (originalMap f / originalMap y) :=
      congrArg (fun z => originalMap c.coefficient ^ k * z) ha.symm
    _ = _ := by simp only [div_eq_mul_inv]; ring

private theorem selected_polynomial_factor_value (f : Lambda) (hf : f ≠ 0) :
    ∃ a : ℕ, ∃ v : Lambda, f = cellSchur D hD.1 ^ a * v ∧
      ¬cellSchur D hD.1 ∣ v ∧ selectedCoframeValuation c (originalMap f) = exp (-(a : ℤ)) := by
  let π := cellSchur D hD.1
  have hp : Prime π := (irreducible_cellSchur hD).prime
  let a := multiplicity π f
  have hmult : emultiplicity π f = (a : ℕ∞) :=
    (FiniteMultiplicity.of_prime_left hp hf).emultiplicity_eq_multiplicity
  have hdiv : π ^ a ∣ f := pow_dvd_of_le_emultiplicity (by rw [hmult])
  obtain ⟨v, hv⟩ := hdiv
  have hn : ¬π ∣ v := by
    intro h
    have hstep : π ^ (a + 1) ∣ f := by
      rw [hv, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
      exact h
    have hle := pow_dvd_iff_le_emultiplicity.mp hstep
    rw [hmult] at hle
    exact (Nat.not_succ_le_self _) (by exact_mod_cast hle)
  refine ⟨a, v, hv, hn, ?_⟩
  rw [hv, map_mul, map_pow, map_mul, map_pow, selected_original_value_of_not_dvd c _ hn,
    mul_one]
  change selectedCoframeValuation c (originalMap (cellSchur D hD.1)) ^ a = _
  rw [selected_coframe_valuation_prime c, ← WithZero.exp_nsmul]
  congr 1
  simp

/-- The original valuation and the original selected localization agree on
regularity. The construction cancels the actual connected prime in both
polynomials without changing any other tied raw. -/
theorem selected_exists_regular_of_value_le (x : actualField)
    (hx : selectedCoframeValuation c x ≤ 1) :
    ∃ a : c.RegularRing, c.regularEmbedding a = x := by
  obtain ⟨f, y, hy, he⟩ := IsFractionRing.div_surjective Lambda x
  change originalMap f / originalMap y = x at he
  have hy' : y ≠ 0 := nonZeroDivisors.ne_zero hy
  by_cases hf : f = 0
  · refine ⟨0, ?_⟩
    rw [← he, hf, map_zero, map_zero, zero_div]
  obtain ⟨a, u, hfu, hu, hfv⟩ := selected_polynomial_factor_value c f hf
  obtain ⟨b, v, hyv, hv, hyv'⟩ := selected_polynomial_factor_value c y hy'
  have hab : b ≤ a := by
    rw [← he, map_div₀, hfv, hyv', div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
    omega
  let y₀ : c.selectedIdeal.primeCompl := ⟨v, by
    change v ∉ c.selectedIdeal
    exact fun hd => hv ((c.mem_selectedIdeal v).mp hd)⟩
  refine ⟨IsLocalization.mk' c.RegularRing (cellSchur D hD.1 ^ (a - b) * u) y₀, ?_⟩
  rw [c.regularEmbedding_fraction, ← he, hfu, hyv, map_mul, map_pow, map_mul, map_mul, map_pow]
  have hp : originalMap (cellSchur D hD.1) ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).mpr (irreducible_cellSchur hD).ne_zero
  have hve : originalMap v ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).mpr (c.regularDenominator_ne_zero y₀)
  have hexp : originalMap (cellSchur D hD.1) ^ a =
      originalMap (cellSchur D hD.1) ^ (a - b) * originalMap (cellSchur D hD.1) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [hexp]
  change _ / originalMap v = _
  field_simp [hp, hve]
  exact congrArg (originalMap u * ·) (map_pow originalMap (cellSchur D hD.1) b)

/-- An actual clipped coefficient has an honest clearing by its own exact order. -/
theorem selected_exists_monic_clear (x : actualField) :
    ∃ a : c.RegularRing, c.regularEmbedding a =
      c.regularEmbedding (selectedBirthMonic c) ^ coframePoleOrder (selectedCoframeValuation c) x *
        x := by
  let n := coframePoleOrder (selectedCoframeValuation c) x
  apply selected_exists_regular_of_value_le c
  have hx : selectedCoframeValuation c x ≤ exp (n : ℤ) :=
    (coframe_pole_order_le_iff _ _ _).mp le_rfl
  rw [map_mul, map_pow, selected_monic_value c, ← WithZero.exp_nsmul]
  calc
    _ ≤ exp (n • (-1 : ℤ)) * exp (n : ℤ) := mul_le_mul' le_rfl hx
    _ = 1 := by
      rw [← WithZero.exp_add, ← WithZero.exp_zero]
      congr 1
      simp

private theorem birth_product_range_as_list {K : Type*} [CommMonoid K] (f : ℕ → K) (n : ℕ) :
    (∏ i ∈ Finset.range n, f i) = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append, ih]
    simp

section

attribute [local instance] Classical.propDecidable

/-- A true complete directed solve yields the chosen polynomial's coframe receipt
once its coefficients are identified at the literal placed least columns. The
supplied length and positions describe the same actual ordered selected set as
the component bound; neither its pole orders nor its gain signs are additional data. -/
noncomputable def selected_birth_coframe_receipt {n : ℕ} (P : Profile n)
    (g : Fin (n + 1) → actualField)
    (hsolve : ∀ i : Fin n, (((jtMatrix P.xi P.zeta).map originalMap) *ᵥ g) i.succ = 0)
    (h0 : selectedBirthOutputs (hD := hD) P g 0 = 1)
    (C : Polynomial actualField) (xs : List ℤ)
    (hsize : xs.length = originalSelectedCount (hD := hD) P)
    (hposition : ∀ j ≤ xs.length, ∀ d : ℕ, mixedBirthAt xs j = (d : ℤ) →
      C.coeff d = selectedBirthOutputs (hD := hD) P g j)
    (hupper : MixedCoefficientOccurrenceCut (coframePoleOrder (selectedCoframeValuation c)) C xs) :
    MixedBirthCoframe c.regularResidue c.regularEmbedding (selectedBirthMonic c)
      MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (coframePoleOrder (selectedCoframeValuation c)) C xs where
  clear d := Classical.choose (selected_exists_monic_clear c (C.coeff d))
  clear_value d := Classical.choose_spec (selected_exists_monic_clear c (C.coeff d))
  bounded := hupper
  at_birth := by
    intro j hj d hd
    let M := selectedBirthLinks c P
    let x := selectedBirthOutputs (hD := hD) P g
    have hjm : j ≤ originalSelectedCount (hD := hD) P := hsize ▸ hj
    have he := hposition j hj d hd
    obtain ⟨w, hw, hr⟩ := mixed_birth_cleared_recurrence c.regularResidue c.regularEmbedding
      (selectedBirthMonic c) (selected_birth_monic_residue c) M x
      (originalSelectedCount (hD := hD) P) h0 (selected_birth_original_forward c P g hsolve) j hjm
    have hw' : c.regularEmbedding w =
        c.regularEmbedding (selectedBirthMonic c) ^ j * C.coeff d := by
      rw [he]
      exact hw
    have hs (i : ℕ) (hi : i ∈ Finset.range j) :
        c.regularResidue (M (i + 1) i) ≠ 0 :=
      (selected_birth_original_link_sign c P ((Finset.mem_range.mp hi).trans_le hjm)).ne_zero
        (birth_physical_alphabet_injective c.top)
    have hn : c.regularResidue w ≠ 0 := by
      rw [hr]
      exact Finset.prod_ne_zero_iff.mpr (fun i hi => neg_ne_zero.mpr (hs i hi))
    have horder := selected_pole_order_eq_of_monic_clear c (C.coeff d) j w hw' hn
    let gain (i : ℕ) := -c.regularResidue (M (i + 1) i)
    refine ⟨horder, (List.range j).map gain, by simp, ?_, ?_⟩
    · have hwc : Classical.choose (selected_exists_monic_clear c (C.coeff d)) = w := by
        apply c.regularEmbedding_injective
        rw [Classical.choose_spec (selected_exists_monic_clear c (C.coeff d)), horder, hw']
      rw [hwc, hr]
      exact birth_product_range_as_list gain j
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      change BirthLeadingPositive _ _ (- -c.regularResidue (M (i + 1) i))
      rw [neg_neg]
      exact selected_birth_original_link_sign c P ((List.mem_range.mp hi).trans_le hjm)

end

/-- First exact positive-prime birth of the genuine intrinsic product after the
two actual directed inventories are placed. The coefficient rings, prime and
tied physical alphabet are identical across both readers. -/
theorem selected_first_intrinsic_product_order (L R : Polynomial actualField)
    {xs ys : List ℤ} (hx : MixedBirthStartsStrict xs) (hy : MixedBirthStartsStrict ys)
    (UL : MixedBirthCoframe c.regularResidue c.regularEmbedding (selectedBirthMonic c)
      MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (coframePoleOrder (selectedCoframeValuation c)) L xs)
    (UR : MixedBirthCoframe c.regularResidue c.regularEmbedding (selectedBirthMonic c)
      MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (coframePoleOrder (selectedCoframeValuation c)) R ys)
    {k T : ℕ} (hm : MixedBirthMinimum xs ys k T) :
    (∀ d < T, coframePoleOrder (selectedCoframeValuation c) ((L * R).coeff d) ≤ k - 1) ∧
      coframePoleOrder (selectedCoframeValuation c) ((L * R).coeff T) = k := by
  obtain ⟨hbefore, a, ha, hres⟩ := mixed_first_product_birth c.regularResidue c.regularEmbedding
    (selected_birth_monic_residue c) (birth_physical_alphabet_injective c.top)
    (coframePoleOrder (selectedCoframeValuation c)) L R hx hy UL UR hm
  refine ⟨fun d hd => ?_, selected_pole_order_eq_of_monic_clear c ((L * R).coeff T) k a ha hres⟩
  obtain ⟨b, hb⟩ := hbefore d hd
  exact selected_pole_order_le_of_monic_clear c ((L * R).coeff d) (k - 1) b hb

end SkewRestorationBash
