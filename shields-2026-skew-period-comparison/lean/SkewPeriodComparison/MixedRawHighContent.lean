/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.MixedHighQuotients

/-!
# Content of the raw mixed high identity

The signed normalizers and fresh pivot coefficients are primitive. Applying Gauss's
lemma to the cleared identity and to its coefficient at the shared pivot proves both
content equalities of `lem:mixed-raw-high`. The candidate coefficient is a polynomial.
-/

noncomputable section

namespace SkewPeriodComparison.MixedRawHighContent

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private theorem gcd_eq_one_of_primitive {F : Lambda} (hF : IsPrimitiveIntegral F) :
    coefficientGcd F = 1 := by
  have hpos := coefficient_gcd_ne_zero hF.2.1
  by_contra hn
  apply hF.2.2 (coefficientGcd F) (by omega)
  intro d
  have hd := coefficient_gcd_dvd F d
  rw [clear_denominators_of_integral hF.1] at hd
  obtain ⟨z, hz⟩ := Int.natCast_dvd.mpr hd
  refine ⟨z, ?_⟩
  rw [← integral_coefficient_num hF.1 d]
  exact_mod_cast hz

private theorem gcd_smul_int (z : ℤ) (hz : z ≠ 0) {F : Lambda} (hF : IntegralPolynomial F) :
    coefficientGcd ((z : ℚ) • F) = z.natAbs * coefficientGcd F := by
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have hZ : IntegralPolynomial ((z : ℚ) • F) := ((isInt_of_integral hF).smul_int z).coeff
  have hnum (d : MonomialIndex) : (((z : ℚ) • F).coeff d).num = z * (F.coeff d).num := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, integral_coefficient_num hZ, integral_coefficient_num hF,
      coeff_smul, smul_eq_mul]
  unfold coefficientGcd
  rw [clear_denominators_of_integral hZ, clear_denominators_of_integral hF, support_smul_eq hzq]
  simp_rw [hnum, Int.natAbs_mul]
  simpa using (Finset.gcd_mul_left (s := F.support) (a := z.natAbs)
    (f := fun d => (F.coeff d).num.natAbs))

/-- A primitive multiplier and a fine row map do not change the integer content. -/
private theorem gcd_mul_image {η : MarkedInner} (hη : η.IsLegal) {A F : Lambda}
    (hA : IsPrimitiveIntegral A) (hF : IntegralPolynomial F) :
    coefficientGcd (A * compositionMap η F) = coefficientGcd F := by
  by_cases hF₀ : F = 0
  · simp [hF₀]
  obtain ⟨μ, hμ, hP⟩ := exists_primitive_smul hF₀
  have hscale : μ⁻¹ • (μ • F) = F := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hZ : IntegralPolynomial (C (μ⁻¹) : Lambda) := by
    apply integral_of_mul_primitive hP
    rw [mul_comm, ← smul_eq_C_mul, hscale]
    exact hF
  obtain ⟨z, hz⟩ := hZ 0
  have hzq : μ⁻¹ = (z : ℚ) := by simpa using hz
  have hzne : z ≠ 0 := by
    intro h
    exact inv_ne_zero hμ (by simp [hzq, h])
  have he : F = (z : ℚ) • (μ • F) := by rw [← hzq, hscale]
  calc
    coefficientGcd (A * compositionMap η F) =
        coefficientGcd ((z : ℚ) • (A * compositionMap η (μ • F))) := by
      rw [← mul_smul_comm, ← map_smul, ← he]
    _ = z.natAbs := by
      have hQ := hA.mul (compositionMap_isPrimitiveIntegral hη hP)
      rw [gcd_smul_int z hzne hQ.1, gcd_eq_one_of_primitive hQ, mul_one]
    _ = coefficientGcd ((z : ℚ) • (μ • F)) := by
      rw [gcd_smul_int z hzne hP.1, gcd_eq_one_of_primitive hP, mul_one]
    _ = coefficientGcd F := congrArg coefficientGcd he.symm

private theorem gcd_eq_of_cleared_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {A B R T : Lambda} (hA : IsPrimitiveIntegral A) (hB : IsPrimitiveIntegral B)
    (hR : IntegralPolynomial R) (hT : IntegralPolynomial T)
    (he : A * compositionMap η T = B * compositionMap ω R) :
    coefficientGcd T = coefficientGcd R :=
  (gcd_mul_image hη hA hT).symm.trans
    ((congrArg coefficientGcd he).trans (gcd_mul_image hω hB hR))

private abbrev pivot (η : MarkedInner) (hη : η.IsLegal) := pv (periodPNat η hη) η.width

private theorem period_le_pivot {η : MarkedInner} (hη : η.IsLegal) (j : ℕ+) :
    η.period.toNat ≤ (pivot η hη j : ℕ) := by
  change η.period.toNat ≤ (pv (periodPNat η hη) η.width j : ℕ)
  exact (Nat.le_add_right _ η.width).trans (by
    simpa only [periodPNat_coe] using le_pv (periodPNat η hη) η.width j)

private theorem shared_pivot {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b : ℕ} (hclock : b * ω.period.toNat = a * η.period.toNat)
    (J : ℕ+) (hJ : (J : ℕ) = a + span V) : pivot ω hω b.succPNat = pivot η hη J := by
  have hωL := hω.1.span_eq
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at hωL
  have hηL := MarkedInner.span_compose hV hη
  rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner,
    ← Int.toNat_of_nonneg hη.period_pos.le] at hηL
  have hLω : span ω.E = ω.period.toNat + ω.width := by exact_mod_cast hωL
  have hLη : span ω.E = span V * η.period.toNat + η.width := by exact_mod_cast hηL
  apply PNat.eq
  change (b + 1) * ω.period.toNat + ω.width = (J : ℕ) * η.period.toNat + η.width
  rw [hJ, Nat.add_mul, Nat.add_mul, one_mul, hclock]
  omega

private theorem pderiv_image_top {η : MarkedInner} (hη : η.IsLegal) (J : ℕ+) {F : Lambda}
    (hF : F ∈ supported ℚ {j : ℕ+ | j ≤ J}) :
    ∃ γ : Lambda, IsPrimitiveIntegral γ ∧
      pderiv (pivot η hη J) (compositionMap η F) = compositionMap η (pderiv J F) * γ := by
  obtain ⟨c, d, -, hc, hd, hcp, -, hform⟩ := compositionMap_primitive_form hη
  refine ⟨c J, hcp J, ?_⟩
  rw [hform F, hform (pderiv J F)]
  exact pderiv_aeval_top hc hd J hF

private theorem gcd_top_of_cleared_identity {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) {A B R T : Lambda} {I J : ℕ+}
    (hIJ : pivot ω hω I = pivot η hη J)
    (hA : IsPrimitiveIntegral A) (hB : IsPrimitiveIntegral B)
    (hAδ : pderiv (pivot η hη J) A = 0) (hBδ : pderiv (pivot η hη J) B = 0)
    (hRi : IntegralPolynomial R) (hTi : IntegralPolynomial T)
    (hR : IsWeightedHomogeneous degWeight R (I : ℕ))
    (hRc : R.coeff (Finsupp.single I 1) ≠ 0)
    (hT : T ∈ supported ℚ {j : ℕ+ | j ≤ J})
    (he : A * compositionMap η T = B * compositionMap ω R) :
    coefficientGcd (pderiv J T) = (R.coeff (Finsupp.single I 1)).num.natAbs := by
  obtain ⟨hRs, hRd⟩ := homogeneous_top hR
  obtain ⟨γω, hγω, hωd⟩ := pderiv_image_top hω I hRs
  obtain ⟨γη, hγη, hηd⟩ := pderiv_image_top hη J hT
  rw [hIJ, hRd] at hωd
  have hd := congrArg (pderiv (pivot η hη J)) he
  rw [Derivation.leibniz, Derivation.leibniz, hAδ, hBδ] at hd
  simp only [smul_eq_mul, mul_zero, add_zero, hηd, hωd] at hd
  have he' : (A * γη) * compositionMap η (pderiv J T) =
      (B * γω) * compositionMap ω (C (R.coeff (Finsupp.single I 1))) := by
    calc
      _ = A * (compositionMap η (pderiv J T) * γη) := by ac_rfl
      _ = B * (compositionMap ω (C (R.coeff (Finsupp.single I 1))) * γω) := hd
      _ = _ := by ac_rfl
  have hRdi : IntegralPolynomial (pderiv I R) := (isInt_pderiv I (isInt_of_integral hRi)).coeff
  rw [hRd] at hRdi
  have hTdi : IntegralPolynomial (pderiv J T) := (isInt_pderiv J (isInt_of_integral hTi)).coeff
  rw [gcd_eq_of_cleared_identity hω hη (hA.mul hγη) (hB.mul hγω) hRdi hTdi he']
  classical
  unfold coefficientGcd
  rw [clear_denominators_of_integral hRdi, support_C, ite_eq_right hRc]
  simp

/-- The raw identity and both integer-content equalities for the supplied mixed section grid.
The candidate's top is its partial derivative at `h_{a + span V}`, not a scalar coefficient. -/
theorem mixed_raw_high_content {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℤ}
    (hωCov : WeightedCov ω χω (ρω : ℚ)) (hηCov : WeightedCov η χη (ρη : ℚ))
    (hphase : |(ρω : ℚ)| < (ω.period : ℚ))
    {D Y V : Diagram} (hY : IsConnectedSkew Y) (hV : IsConnectedSkew V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    {a b K : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hG : SectionGrid B P) (hm : B.m = 1) (hBa : B.a = b)
    (ht : (CornerGluing.diagramInterior D).card = B.t)
    (hTotal : ∑ i ∈ range (B.t + 1), B.k i = K) :
    let r := a * (K - 1)
    let s := b * (K - 1)
    let J : ℕ+ := ⟨a + span V, by omega⟩
    ∃ R T : Lambda, IntegralPolynomial R ∧ IntegralPolynomial T ∧
      IsWeightedHomogeneous degWeight R (b + 1) ∧
      ¬ X 1 ∣ R ∧ R.coeff (Finsupp.single b.succPNat 1) ≠ 0 ∧ ¬ cellSchur V ∣ T ∧
      mixedOp (ω.period : ℚ) (ρω : ℚ) s (cellSchur D) = X 1 ^ B.t * R ∧
      mixedOp (η.period : ℚ) (ρη : ℚ) r (cellSchur Y) = cellSchur V ^ B.t * T ∧
      (fullNormalizer ω D * χη ^ r * fullNormalizer η V ^ B.t) * compositionMap η T =
        (fullNormalizer η Y * χω ^ s) * compositionMap ω R ∧
      coefficientGcd T = coefficientGcd R ∧
      coefficientGcd (pderiv J T) = (R.coeff (Finsupp.single b.succPNat 1)).num.natAbs ∧
      ∃ W : Lambda, pderiv J T ≠ 0 ∧ IntegralPolynomial (pderiv J T) ∧
        IsBelow (span V) (pderiv J T) ∧ IsBelow (J : ℕ) W ∧ T = pderiv J T * X J + W := by
  let r := a * (K - 1)
  let s := b * (K - 1)
  let J : ℕ+ := ⟨a + span V, by omega⟩
  obtain ⟨R, T, hRi, hTi, hRw, hRn, hRc, hTn, hR, hT, he, U, W, hU₀, hU, hW, hlin⟩ :=
    MixedHighQuotients.high_quotients_of_section_grid hω hη hωCov hηCov hphase
      hY hV hparent hinner hdis ha hb hclock B P hG hm hBa ht hTotal
  have hIJ := shared_pivot hω hη hV hinner hclock J rfl
  let L := pivot η hη J
  have hp : ω.period.toNat ≤ (L : ℕ) := by
    rw [show L = pivot ω hω b.succPNat from hIJ.symm]
    exact period_le_pivot hω b.succPNat
  have hq : η.period.toNat ≤ (L : ℕ) := period_le_pivot hη J
  let A := fullNormalizer ω D * χη ^ r * fullNormalizer η V ^ B.t
  let C₀ := fullNormalizer η Y * χω ^ s
  have hA : IsPrimitiveIntegral A :=
    ((isPrimitiveIntegral_fullNormalizer hω D).mul ((hηCov.isPrimitiveIntegral hη).pow r)).mul
      ((isPrimitiveIntegral_fullNormalizer hη V).pow B.t)
  have hC₀ : IsPrimitiveIntegral C₀ :=
    (isPrimitiveIntegral_fullNormalizer hη Y).mul ((hωCov.isPrimitiveIntegral hω).pow s)
  have liftLow {n : ℕ} {F : Lambda} (hn : n ≤ (L : ℕ)) (hF : IsBelow n F) : IsBelow (L : ℕ) F :=
    supported_mono (fun _ hi => lt_of_lt_of_le hi hn) hF
  have hAδ : pderiv L A = 0 := pderiv_eq_zero_of_supported_lt
    (((liftLow hp (fullNormalizer_mem_supported hω D)).mul
      ((liftLow hq (hηCov.mem_supported hη)).pow r)).mul
      ((liftLow hq (fullNormalizer_mem_supported hη V)).pow B.t)) le_rfl
  have hC₀δ : pderiv L C₀ = 0 := pderiv_eq_zero_of_supported_lt
    ((liftLow hq (fullNormalizer_mem_supported hη Y)).mul
      ((liftLow hp (hωCov.mem_supported hω)).pow s)) le_rfl
  have hUJ : IsBelow (J : ℕ) U := supported_mono
    (fun _ hi => lt_of_lt_of_le hi (Nat.le_add_left (span V) a)) hU
  have hTd : pderiv J T = U := by
    rw [hlin, map_add, Derivation.leibniz, pderiv_eq_zero_of_supported_lt hUJ le_rfl,
      pderiv_X_self, pderiv_eq_zero_of_supported_lt hW le_rfl]
    simp
  have widen {F : Lambda} (hF : IsBelow (J : ℕ) F) : F ∈ supported ℚ {j : ℕ+ | j ≤ J} :=
    supported_mono (fun j hi => show j ≤ J from le_of_lt (show (j : ℕ) < (J : ℕ) from hi)) hF
  have hTs : T ∈ supported ℚ {j : ℕ+ | j ≤ J} := by
    rw [hlin]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (widen hUJ)
      (X_mem_supported.mpr (show J ≤ J from le_rfl))) (widen hW)
  have hGcd := gcd_eq_of_cleared_identity hω hη hA hC₀ hRi hTi he
  have hTop := gcd_top_of_cleared_identity hω hη hIJ hA hC₀ hAδ hC₀δ hRi hTi hRw hRc hTs he
  refine ⟨R, T, hRi, hTi, hRw, hRn, hRc, hTn, hR, hT, he, hGcd, hTop, W, ?_, ?_, ?_, hW, ?_⟩
  · rw [hTd]; exact hU₀
  · exact (isInt_pderiv J (isInt_of_integral hTi)).coeff
  · rw [hTd]; exact hU
  · rw [hTd]; exact hlin

end SkewPeriodComparison.MixedRawHighContent
