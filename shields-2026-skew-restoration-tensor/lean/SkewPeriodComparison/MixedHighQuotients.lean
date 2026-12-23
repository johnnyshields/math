-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedHighQuotients.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedHighQuotients.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedHighQuotients.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryNarrowFinish
import SkewPeriodComparison.MixedLongIdentity

/-!
# Short quotients of actual mixed charts

The source and candidate of `lem:high-quotients` in the supplied mixed readings.
The candidate need not have a uniform interior. The first high coefficient
can be a polynomial, and the fine support bound is strictly below the inherited span.
-/

noncomputable section

namespace SkewPeriodComparison.MixedHighQuotients

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private theorem weighted_chart {ω : MarkedInner} (hω : ω.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov ω χ ρ)
    {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 1 ≤ s) :
    fullNormalizer ω D * wDeriv (s * ω.period.toNat) (cellSchur (ω.compose D)) =
      χ ^ s * compositionMap ω (mixedOp (ω.period : ℚ) ρ s (cellSchur D)) := by
  have h := hCov.2 s hs (cellSchur D)
  rw [compositionMap_cellSchur hω hD, Derivation.leibniz, vKilled_fullNormalizer hω D s hs] at h
  simpa only [smul_eq_mul, mul_zero, add_zero] using h

private theorem span_stock {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V)
    (hE : cellSchur (η.compose V) = cellSchur ω.E) :
    span ω.E = ω.period.toNat + ω.width ∧ span ω.E = span V * η.period.toNat + η.width := by
  have hx := hω.1.span_eq
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at hx
  have hy := MarkedInner.span_compose hV hη
  rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hE,
    ← Int.toNat_of_nonneg hη.period_pos.le] at hy
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

private theorem enlarge_support {L L' : ℕ} {P : Lambda} (h : IsBelow L P) (he : L ≤ L') :
    IsBelow L' P := supported_mono (fun _ hi => lt_of_lt_of_le hi he) h

private theorem not_dvd_low {F A : Lambda} {L : ℕ+} (hF0 : F ≠ 0)
    (hF : degreeOf L F = 1) (hA : IsBelow (L : ℕ) A) (hA0 : A ≠ 0) : ¬ F ∣ A := by
  rintro ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := fun he => hA0 (by rw [hQ, he, mul_zero])
  have he := degreeOf_zero_of_supported hA (k := L) (lt_irrefl (L : ℕ))
  rw [hQ, degreeOf_mul_eq hF0 hQ0, hF] at he
  omega

private theorem cancel_prime_power {F A T : Lambda} (hF : Prime F) (hA : ¬ F ∣ A)
    (n : ℕ) : F ^ n ∣ A * T → F ^ n ∣ T := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    intro h
    have hT := (hF.dvd_or_dvd ((dvd_pow_self F (Nat.succ_ne_zero n)).trans h)).resolve_left hA
    obtain ⟨U, rfl⟩ := hT
    rw [pow_succ', mul_left_comm A F, mul_dvd_mul_iff_left hF.ne_zero] at h
    rw [pow_succ', mul_dvd_mul_iff_left hF.ne_zero]
    exact ih h

private theorem mixedOp_integral (p ρ : ℤ) {k : ℕ} (hk : 1 ≤ k) {D : Diagram} (hD : IsSkew D) :
    IntegralPolynomial (mixedOp (p : ℚ) (ρ : ℚ) k (cellSchur D)) := by
  have hi := isInt_of_integral (integral_polynomial_cell_schur hD)
  have hV := (isInt_weightDer (s := k) hi).smul_int p
  have hδ := (isInt_hallDer (s := k) hi).smul_int ρ
  rw [← wDeriv_eq_weightDer hk] at hV
  rw [← pDeriv_eq_hallDer k] at hδ
  simpa only [IntegralPolynomial, mixedOp, Derivation.add_apply, Derivation.smul_apply]
    using (hV.add hδ).coeff

/-- Exact polynomial division in the candidate's supplied reading. The quotient has
order zero at the inherited prime and is integral by primitive division. The last equation
retains the original signed factors for the top-coefficient comparison. -/
theorem candidate_short_quotient {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℤ}
    (hωCov : WeightedCov ω χω (ρω : ℚ)) (hηCov : WeightedCov η χη (ρη : ℚ))
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y) (hV : IsConnectedSkew V)
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {s r t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hclock : s * ω.period.toNat = r * η.period.toNat)
    {R : Lambda} (hR : mixedOp (ω.period : ℚ) (ρω : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hRnot : ¬ X 1 ∣ R) :
    ∃ T : Lambda, ¬ cellSchur V ∣ T ∧ IntegralPolynomial T ∧
      mixedOp (η.period : ℚ) (ρη : ℚ) r (cellSchur Y) = cellSchur V ^ t * T ∧
      (fullNormalizer ω D * χη ^ r * fullNormalizer η V ^ t) * compositionMap η T =
        (fullNormalizer η Y * χω ^ s) * compositionMap ω R := by
  let f := cellSchur ω.E
  let g := cellSchur V
  let F := mixedOp (η.period : ℚ) (ρη : ℚ) r (cellSchur Y)
  let A := fullNormalizer ω D * χη ^ r
  let B := fullNormalizer η Y * χω ^ s
  let ν := fullNormalizer η V
  have hf : Prime f := (irreducible_cellSchur_connected hω.1.1).prime
  have hΦg : compositionMap η g = ν * f := by
    change compositionMap η (cellSchur V) = _
    rw [compositionMap_cellSchur hη hV, hinner]
  have hΦx : compositionMap ω (X 1) = (1 : Lambda) * f := by
    rw [compositionMap_X_one, one_mul]
  have hΦR : ¬ f ∣ compositionMap ω R := by
    intro h
    have hd : f ^ 1 ∣ compositionMap ω R := by simpa only [pow_one] using h
    have he := (pow_dvd_compositionMap_iff (F := R) hω one_ne_zero
      (Subalgebra.one_mem _) hΦx 1).mp hd
    exact hRnot (by simpa only [pow_one] using he)
  have hcross : A * compositionMap η F = B * (f ^ t * compositionMap ω R) := by
    have hx := weighted_chart hω hωCov hD hs
    rw [hR, map_mul, map_pow, compositionMap_X_one, hclock, hparent] at hx
    have hy := weighted_chart hη hηCov hY hr
    dsimp only [A, B, F, f]
    calc
      _ = fullNormalizer ω D * (χη ^ r *
          compositionMap η (mixedOp (η.period : ℚ) (ρη : ℚ) r (cellSchur Y))) := by ring
      _ = fullNormalizer η Y * (χω ^ s *
          (cellSchur ω.E ^ t * compositionMap ω R)) := by rw [← hy, ← hx]; ring
      _ = _ := by ring
  obtain ⟨hLω, hLη⟩ := span_stock hω hη hV hinner
  let L : ℕ+ := ⟨span ω.E, card_pos.mpr (hω.1.1.2.1.image _)⟩
  have hL : degreeOf L f = 1 := degreeOf_cellSchur_span hω.1.1 L rfl
  have hwL : ω.period.toNat ≤ (L : ℕ) := by change ω.period.toNat ≤ span ω.E; omega
  have heL : η.period.toNat ≤ (L : ℕ) := by
    have hm : 1 ≤ span V := card_pos.mpr (hV.2.1.image _)
    have h := Nat.mul_le_mul_right η.period.toNat hm
    change η.period.toNat ≤ span ω.E
    omega
  have hA : IsBelow (L : ℕ) A := (enlarge_support (fullNormalizer_mem_supported hω D) hwL).mul
    ((enlarge_support (hηCov.mem_supported hη) heL).pow _)
  have hB : IsBelow (L : ℕ) B := (enlarge_support (fullNormalizer_mem_supported hη Y) heL).mul
    ((enlarge_support (hωCov.mem_supported hω) hwL).pow _)
  have hA0 : A ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
    (pow_ne_zero _ (hηCov.ne_zero hη))
  have hB0 : B ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη Y)
    (pow_ne_zero _ (hωCov.ne_zero hω))
  have hAn := not_dvd_low hf.ne_zero hL hA hA0
  have hBn := not_dvd_low hf.ne_zero hL hB hB0
  have hexact : f ^ t ∣ compositionMap η F ∧ ¬ f ^ (t + 1) ∣ compositionMap η F := by
    constructor
    · apply cancel_prime_power hf hAn
      rw [hcross, mul_left_comm]
      exact dvd_mul_right _ _
    · intro h
      have h' : f ^ (t + 1) ∣ B * (f ^ t * compositionMap ω R) :=
        hcross ▸ dvd_mul_of_dvd_right h A
      have h'' := cancel_prime_power hf hBn _ h'
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero t hf.ne_zero)] at h''
      exact hΦR h''
  have htransfer (j : ℕ) : f ^ j ∣ compositionMap η F ↔ g ^ j ∣ F :=
    pow_dvd_compositionMap_iff hη (SkewRibbonPeriod.fullNormalizer_ne_zero hη V)
      (fullNormalizer_mem_supported hη V) hΦg j
  obtain ⟨T, hT⟩ := (htransfer t).1 hexact.1
  have hTn : ¬ g ∣ T := by
    intro h
    apply hexact.2
    apply (htransfer (t + 1)).2
    rw [hT, pow_succ]
    exact mul_dvd_mul_left _ h
  refine ⟨T, hTn, ?_, hT, ?_⟩
  · apply integral_of_mul_primitive ((isPrimitiveIntegral_cellSchur hV.1).pow t)
    rw [← hT]
    exact mixedOp_integral η.period ρη hr hY.1
  · rw [hT, map_mul, map_pow, hΦg, mul_pow] at hcross
    apply mul_left_cancel₀ (pow_ne_zero t hf.ne_zero)
    calc
      _ = A * ((ν ^ t * f ^ t) * compositionMap η T) := by ring
      _ = B * (f ^ t * compositionMap ω R) := hcross
      _ = _ := by ring

private abbrev pivot (ω : MarkedInner) (hω : ω.IsLegal) :=
  pv (periodPNat ω hω) ω.width

private theorem period_le_pivot {ω : MarkedInner} (hω : ω.IsLegal) (i : ℕ+) :
    ω.period.toNat ≤ (pivot ω hω i : ℕ) := by
  change ω.period.toNat ≤ (pv (periodPNat ω hω) ω.width i : ℕ)
  exact (Nat.le_add_right _ ω.width).trans (by
    simpa only [periodPNat_coe] using le_pv (periodPNat ω hω) ω.width i)

private theorem pivot_mono {ω : MarkedInner} (hω : ω.IsLegal) :
    Monotone (pivot ω hω) := by
  have h : StrictMono (pivot ω hω) := fun _ _ h => pv_lt_pv h
  exact h.monotone

private theorem pivot_degree_at_top {ω : MarkedInner} (hω : ω.IsLegal)
    {I : ℕ+} {F : Lambda} (hF : F ≠ 0) (hI : ∀ j, I < j → degreeOf j F = 0) :
    degreeOf (pivot ω hω I) (compositionMap ω F) = degreeOf I F := by
  obtain ⟨hd, ho⟩ := freshPivotCoefficient hω
  rw [MvPolynomial.aeval_unique (compositionMap ω)]
  by_cases h : degreeOf I F = 0
  · have hh := degreeOf_aeval_top_leK hd ho I F hI
    rw [h] at hh ⊢
    exact Nat.le_zero.mp hh
  · exact degreeOf_aeval_topK hd ho hF (by omega) hI

private theorem lift_support_image {ω : MarkedInner} (hω : ω.IsLegal) {F : Lambda}
    {S : Set ℕ+} {N : ℕ} (hF : F ∈ supported ℚ S)
    (hS : ∀ i ∈ S, (pivot ω hω i : ℕ) < N) :
    IsBelow N (compositionMap ω F) := by
  let T := supported ℚ {i : ℕ+ | (i : ℕ) < N}
  have hle : supported ℚ S ≤ T.comap (compositionMap ω) := by
    rw [supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    change IsBelow N (compositionMap ω (X i))
    obtain ⟨d, hd, he, -, hc⟩ := ooGamma_spec hω i
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
      (enlarge_support hc ((period_le_pivot hω i).trans (hS i hi).le))
      (X_mem_supported.mpr (hS i hi))) (enlarge_support hd (hS i hi).le)
  exact hle hF

private theorem support_left_of_product {A F : Lambda} {N : ℕ} (hA : A ≠ 0) (hF : F ≠ 0)
    (h : IsBelow N (A * F)) : IsBelow N F := by
  apply mem_supported.mpr
  intro j hj
  change (j : ℕ) < N
  by_contra hn
  have he := degreeOf_zero_of_supported h (k := j) hn
  rw [degreeOf_mul_eq hA hF] at he
  exact (mem_vars_iff_degreeOf_ne_zero.mp (mem_coe.mp hj)) (by omega)

private theorem reflect_support {ω : MarkedInner} (hω : ω.IsLegal)
    {N : ℕ} {F : Lambda} (hF : F ≠ 0) (h : IsBelow N (compositionMap ω F)) :
    F ∈ supported ℚ {j : ℕ+ | (pivot ω hω j : ℕ) < N} := by
  classical
  apply mem_supported.mpr
  intro i hi
  change (pivot ω hω i : ℕ) < N
  have hne : F.vars.Nonempty := ⟨i, mem_coe.mp hi⟩
  let J := F.vars.max' hne
  have hiJ : i ≤ J := le_max' _ _ (mem_coe.mp hi)
  have hJ : J ∈ F.vars := max'_mem _ _
  have htop (j : ℕ+) (hj : J < j) : degreeOf j F = 0 := by
    by_contra hn
    exact (not_le_of_gt hj) (le_max' _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hn))
  have hp : degreeOf (pivot ω hω J) (compositionMap ω F) ≠ 0 := by
    rw [pivot_degree_at_top hω hF htop]
    exact mem_vars_iff_degreeOf_ne_zero.mp hJ
  have hm : (pivot ω hω J : ℕ) < N :=
    (mem_supported.mp h) (mem_coe.mpr (mem_vars_iff_degreeOf_ne_zero.mpr hp))
  exact lt_of_le_of_lt (pivot_mono hω hiJ) hm

private theorem affine_at_top {T : Lambda} {J : ℕ+} (hT : T ≠ 0)
    (hJ : degreeOf J T = 1) (hS : ∀ i, J < i → degreeOf i T = 0) :
    ∃ U W : Lambda, U ≠ 0 ∧ IsBelow (J : ℕ) U ∧ IsBelow (J : ℕ) W ∧ T = U * X J + W := by
  let U := leadPartK T J 1
  let W := lowPartK T J 1
  have hU : U ≠ 0 := by
    have h := leadPart_ne_zeroK T J hT
    rwa [hJ] at h
  have hEq := (leadPart_add_lowPartK T J 1).symm
  rw [pow_one] at hEq
  have below {P : Lambda} (hP : ∀ i, J ≤ i → degreeOf i P = 0) : IsBelow (J : ℕ) P := by
    apply mem_supported.mpr
    intro i hi
    by_contra hn
    exact (mem_vars_iff_degreeOf_ne_zero.mp (mem_coe.mp hi)) (hP i (le_of_not_gt hn))
  refine ⟨U, W, hU, below ?_, below ?_, hEq⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | h
    · exact degreeOf_leadPart_selfK T J 1
    · exact degreeOf_leadPart_otherK T J 1 i (hS i h)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl | h
    · exact Nat.lt_one_iff.mp (degreeOf_lowPart_ltK T J hJ (by decide))
    · exact degreeOf_lowPart_otherK T J 1 i (hS i h)

private theorem deriv_pivot_affine {ω : MarkedInner} (hω : ω.IsLegal)
    {T U W : Lambda} (J : ℕ+) (hU : IsBelow (J : ℕ) U) (hW : IsBelow (J : ℕ) W)
    (hT : T = U * X J + W) :
    pderiv (pivot ω hω J) (compositionMap ω T) = compositionMap ω U * ooGamma ω hω J := by
  have lift {F : Lambda} (h : IsBelow (J : ℕ) F) :
      IsBelow (pivot ω hω J : ℕ) (compositionMap ω F) :=
    lift_support_image hω h (fun _ hi => pv_lt_pv hi)
  have h0 {F : Lambda} (h : IsBelow (J : ℕ) F) : pderiv (pivot ω hω J) (compositionMap ω F) = 0 :=
    pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported' (lift h) (by simp))
  rw [hT, map_add, map_mul, map_add, Derivation.leibniz, h0 hU, h0 hW]
  simp [ooGamma, smul_eq_mul]

private theorem source_affine {R : Lambda} {I : ℕ+}
    (hR : IsWeightedHomogeneous degWeight R (I : ℕ)) :
    ∃ W : Lambda, IsBelow (I : ℕ) W ∧ R = C (R.coeff (Finsupp.single I 1)) * X I + W := by
  let c := R.coeff (Finsupp.single I 1)
  let W := R - C c * X I
  have hW := hR.sub ((isWeightedHomogeneous_X ℚ degWeight I).C_mul c)
  have hc : W.coeff (Finsupp.single I 1) = 0 := by simp [W, c, coeff_C_mul, coeff_X]
  have hd := degreeOf_top_eq_zero hW hc
  refine ⟨W, ?_, by dsimp only [W]; ring⟩
  apply mem_supported.mpr
  intro j hj
  have hle := mem_supported.mp (homogeneous_top hW).1 hj
  have hne : j ≠ I := fun h => by
    subst j
    exact (mem_vars_iff_degreeOf_ne_zero.mp (mem_coe.mp hj)) hd
  exact lt_of_le_of_ne hle hne

/-- The candidate's top is read in the common parent polynomial ring. It is linear at
the shared pivot. Pulling back the top coefficient forces its fine support below `m`,
even if the candidate interior is heterogeneous and `T` is not of weight `a+m`. -/
private theorem candidate_top_of_short_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {R T A B : Lambda} {I J m : ℕ+} (hR : IsWeightedHomogeneous degWeight R (I : ℕ))
    (hRc : R.coeff (Finsupp.single I 1) ≠ 0)
    (hPiv : pivot ω hω I = pivot η hη J)
    (hL : (pivot η hη m : ℕ) ≤ (pivot η hη J : ℕ))
    (hp : ω.period.toNat ≤ (pivot η hη m : ℕ))
    (hA : IsBelow (pivot η hη m : ℕ) A) (hB : IsBelow (pivot η hη m : ℕ) B)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (he : A * compositionMap η T = B * compositionMap ω R) :
    ∃ U W : Lambda, U ≠ 0 ∧ IsBelow (m : ℕ) U ∧ IsBelow (J : ℕ) W ∧ T = U * X J + W := by
  let H := pivot η hη J
  let L := pivot η hη m
  let c := R.coeff (Finsupp.single I 1)
  have hR0 : R ≠ 0 := fun h => hRc (by rw [h]; simp)
  have hΦR0 : compositionMap ω R ≠ 0 := fun h =>
    hR0 (compositionMap_injective hω (h.trans (map_zero _).symm))
  have hΦT0 : compositionMap η T ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact mul_ne_zero hB0 hΦR0 he.symm
  have hT0 : T ≠ 0 := fun h => hΦT0 (by rw [h, map_zero])
  have hRsupp : IsBelow ((H : ℕ) + 1) (compositionMap ω R) := by
    apply lift_support_image hω (homogeneous_top hR).1
    intro i hi
    have h : pivot ω hω i ≤ pivot ω hω I :=
      pivot_mono hω (show i ≤ I from hi)
    rw [hPiv] at h
    exact Nat.lt_succ_of_le h
  have hPsupp : IsBelow ((H : ℕ) + 1) (A * compositionMap η T) := by
    rw [he]
    exact (enlarge_support hB (hL.trans (Nat.le_succ _))).mul hRsupp
  have hTsupp := reflect_support hη hT0 (support_left_of_product hA0 hΦT0 hPsupp)
  have hTupper (j : ℕ+) (hj : J < j) : degreeOf j T = 0 := by
    apply degreeOf_zero_of_supported hTsupp
    change ¬ (pivot η hη j : ℕ) < (H : ℕ) + 1
    have h := pv_lt_pv (p := periodPNat η hη) (w := η.width) hj
    change (H : ℕ) < (pivot η hη j : ℕ) at h
    omega
  have hRupper (j : ℕ+) (hj : I < j) : degreeOf j R = 0 :=
    degreeOf_zero_of_supported (homogeneous_top hR).1 (not_le.mpr hj)
  obtain ⟨S, hS, hRlin⟩ := source_affine hR
  have hRdeg : degreeOf I R = 1 := by
    rw [hRlin]
    exact degreeOf_affine_K (degreeOf_C _ _)
      (degreeOf_zero_of_supported hS (lt_irrefl (I : ℕ))) (C_ne_zero.mpr hRc)
  have hΦRdeg : degreeOf H (compositionMap ω R) = 1 := by
    rw [show H = pivot ω hω I from hPiv.symm, pivot_degree_at_top hω hR0 hRupper, hRdeg]
  have hdeg := congrArg (degreeOf H) he
  have hAH := degreeOf_zero_of_supported hA (k := H) (not_lt.mpr hL)
  have hBH := degreeOf_zero_of_supported hB (k := H) (not_lt.mpr hL)
  rw [degreeOf_mul_eq hA0 hΦT0, degreeOf_mul_eq hB0 hΦR0, hAH, hBH, zero_add, zero_add,
    hΦRdeg, pivot_degree_at_top hη hT0 hTupper] at hdeg
  obtain ⟨U, W, hU0, hUJ, hW, hT⟩ := affine_at_top hT0 hdeg hTupper
  have hcI : IsBelow (I : ℕ) (C c) := Subalgebra.algebraMap_mem _ c
  have hRd := deriv_pivot_affine hω I hcI hS hRlin
  have hTd := deriv_pivot_affine hη J hUJ hW hT
  have hAδ : pderiv H A = 0 := pderiv_eq_zero_of_notMem_vars
    (notMem_vars_of_mem_supported' hA (not_lt.mpr hL))
  have hBδ : pderiv H B = 0 := pderiv_eq_zero_of_notMem_vars
    (notMem_vars_of_mem_supported' hB (not_lt.mpr hL))
  have hδ := congrArg (pderiv H) he
  rw [Derivation.leibniz, Derivation.leibniz, hAδ, hBδ] at hδ
  simp only [smul_eq_mul, mul_zero, add_zero] at hδ
  rw [hPiv, compositionMap_C] at hRd
  rw [hTd, hRd] at hδ
  obtain ⟨_, _, _, hγ0, _⟩ := ooGamma_spec hη J
  obtain ⟨_, _, _, _, hγw⟩ := ooGamma_spec hω I
  have hΦU0 : compositionMap η U ≠ 0 := fun h =>
    hU0 (compositionMap_injective hη (h.trans (map_zero _).symm))
  have hCl : IsBelow (L : ℕ) (C c) := Subalgebra.algebraMap_mem _ c
  have hδlow : IsBelow (L : ℕ) (A * ooGamma η hη J * compositionMap η U) := by
    have hh : A * ooGamma η hη J * compositionMap η U =
        B * (C c * ooGamma ω hω I) := by
      calc
        _ = A * (compositionMap η U * ooGamma η hη J) := by ac_rfl
        _ = _ := hδ
    rw [hh]
    exact hB.mul (hCl.mul (enlarge_support hγw hp))
  have hΦU := support_left_of_product (mul_ne_zero hA0 hγ0) hΦU0 hδlow
  have href := reflect_support hη hU0 hΦU
  refine ⟨U, W, hU0, supported_mono ?_ href, hW, hT⟩
  intro j hj
  by_contra hn
  exact (not_lt_of_ge (pivot_mono hη (le_of_not_gt hn))) hj

private theorem source_weight_of_short {ω : MarkedInner} {ρ : ℚ} {D : Diagram}
    (hD : IsConnectedSkew D) {s t b : ℕ} (hs : 1 ≤ s)
    (ht : (CornerGluing.diagramInterior D).card = t)
    (hspan : span D = s + (b + 1))
    {R : Lambda} (hR0 : R ≠ 0)
    (hR : mixedOp (ω.period : ℚ) ρ s (cellSchur D) = X 1 ^ t * R) :
    R.IsWeightedHomogeneous degWeight (b + 1) := by
  have hcard := CornerGluing.card_eq_span_add_interior hD.1
  change D.card = span D + (CornerGluing.diagramInterior D).card at hcard
  have hsize : D.card - s = t + (b + 1) := by omega
  have hX0 : (X (1 : ℕ+) : Lambda) ^ t ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have hx := (isWeightedHomogeneous_X ℚ degWeight (1 : ℕ+)).pow t
  have hx' : ((X (1 : ℕ+) : Lambda) ^ t).IsWeightedHomogeneous degWeight t := by
    simpa [degWeight, Nat.nsmul_eq_mul] using hx
  have hy := (mixedOp_homogeneous (ω.period : ℚ) ρ hs
    (isWeightedHomogeneous_cellSchur hD.1)).1
  rw [hR, hsize] at hy
  obtain ⟨j, hj⟩ := exists_isWeightedHomogeneous_of_mul hR0 hX0 (by rw [mul_comm]; exact hy)
  have h := (hx'.mul hj).inj_right (mul_ne_zero hX0 hR0) hy
  rwa [Nat.add_left_cancel h] at hj

/-- Both short quotients on the supplied charts, using the actual source section
lattice of `lem:corner-spacing`. No candidate component uniformity or quotient is assumed. -/
theorem high_quotients_of_section_grid {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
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
      ∃ U W : Lambda, U ≠ 0 ∧ IsBelow (span V) U ∧ IsBelow (J : ℕ) W ∧ T = U * X J + W := by
  let r := a * (K - 1)
  let s := b * (K - 1)
  let M : ℕ+ := ⟨span V, card_pos.mpr (hV.2.1.image _)⟩
  let J : ℕ+ := ⟨a + span V, by omega⟩
  have hH : OutsideDeterminant.HeightTwo P.profile :=
    OutsideDeterminant.heightTwo_of_discrete P.translation P.diagram_eq hdis
  have hg (i : Fin B.t) : P.entry i.succ i.castSucc = X 1 := by
    apply P.singleton_entry i.succ i.castSucc
    change outsideSink P i.castSucc = outsideSource P i.succ + 1
    have h := hG.band i
    rw [hm, Nat.cast_one] at h
    omega
  obtain ⟨R, hR, hRi, hRn, hRc⟩ := OrdinaryNarrowFinish.source_short_quotient hphase
    B P hH hG hm (by rwa [hBa]) hg
  rw [shift_eq_of_total B hTotal, hBa] at hR
  rw [hBa] at hRc
  have hK : B.t + 1 ≤ K := by
    rw [← hTotal]
    simpa using (Finset.sum_le_sum (s := range (B.t + 1))
      (f := fun _ => 1) (g := B.k) (fun i _ => B.k_pos i))
  have hK₂ : 2 ≤ K := by have := B.t_pos; omega
  have hs : 1 ≤ s := Nat.mul_pos (by omega) (by omega)
  have hr : 1 ≤ r := Nat.mul_pos ha (by omega)
  have hsr : s * ω.period.toNat = r * η.period.toNat := by
    dsimp only [s, r]
    rw [mul_right_comm b, mul_right_comm a, hclock]
  have hDspan : span D = 1 + b * K := (OrdinaryNarrowFinish.source_span_on_grid B P hH hG).trans (by
    simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hTotal, hm, hBa])
  have hDs : span D = s + (b + 1) := by
    rw [hDspan]
    dsimp only [s]
    have hn : (K - 1) + 1 = K := by omega
    have he := congrArg (b * ·) hn
    rw [Nat.mul_add, mul_one] at he
    omega
  have hRw := source_weight_of_short P.connected hs ht hDs (fun h => hRc (by simp [h])) hR
  obtain ⟨T, hTn, hTi, hT, he⟩ := candidate_short_quotient hω hη hωCov hηCov
    P.connected hY hV hparent hinner hs hr hsr hR hRn
  obtain ⟨hLω, hLη⟩ := span_stock hω hη hV hinner
  have hL : (pivot η hη M : ℕ) = span ω.E := by
    change span V * (periodPNat η hη : ℕ) + η.width = span ω.E
    rw [periodPNat_coe]
    exact hLη.symm
  have hPiv : pivot ω hω b.succPNat = pivot η hη J := by
    apply PNat.eq
    change (b + 1) * ω.period.toNat + ω.width =
      (a + span V) * η.period.toNat + η.width
    rw [Nat.add_mul, Nat.add_mul, one_mul, hclock]
    omega
  have hLM : (pivot η hη M : ℕ) ≤ (pivot η hη J : ℕ) := by
    apply pivot_mono hη
    change span V ≤ a + span V
    omega
  have hLp : ω.period.toNat ≤ (pivot η hη M : ℕ) := by rw [hL, hLω]; omega
  have hLq : η.period.toNat ≤ (pivot η hη M : ℕ) := period_le_pivot hη M
  have hA : IsBelow (pivot η hη M : ℕ)
      (fullNormalizer ω D * χη ^ r * fullNormalizer η V ^ B.t) :=
    ((enlarge_support (fullNormalizer_mem_supported hω D) hLp).mul
      ((enlarge_support (hηCov.mem_supported hη) hLq).pow r)).mul
      ((enlarge_support (fullNormalizer_mem_supported hη V) hLq).pow B.t)
  have hB : IsBelow (pivot η hη M : ℕ) (fullNormalizer η Y * χω ^ s) :=
    (enlarge_support (fullNormalizer_mem_supported hη Y) hLq).mul
      ((enlarge_support (hωCov.mem_supported hω) hLp).pow s)
  have hA0 := mul_ne_zero (mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
      (pow_ne_zero r (hηCov.ne_zero hη)))
    (pow_ne_zero B.t (SkewRibbonPeriod.fullNormalizer_ne_zero hη V))
  have hB0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη Y)
    (pow_ne_zero s (hωCov.ne_zero hω))
  have hR' : IsWeightedHomogeneous degWeight R (b.succPNat : ℕ) := hRw
  have htop := candidate_top_of_short_identity hω hη hR' hRc hPiv hLM hLp hA hB hA0 hB0 he
  exact ⟨R, T, hRi, hTi, hRw, hRn, hRc, hTn, hR, hT, he, htop⟩

end SkewPeriodComparison.MixedHighQuotients


