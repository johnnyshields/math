-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/CandidateHighQuotient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/CandidateHighQuotient.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/CandidateHighQuotient.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SeamHighQuotient
import SkewPeriodComparison.OoPositiveGauge
import SkewPeriodComparison.ModularSaturation
import SkewRibbonPeriod.Aligned.CurrentTools
import SkewRibbonPeriod.Aligned.WeightFactor
import SkewRibbonPeriod.Empty.WeightedPeeling

/-!
# Candidate high quotients in positive ordinary readings

The candidate half of `lem:high-quotients` for the operator of `thm:ordinary-probes`.
The section data are geometric input. The order transfer is proved separately from triangular
cancellation and does not use the finer-field hypothesis of `lem:modular-saturation`.
-/

noncomputable section

namespace SkewPeriodComparison

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod MvPolynomial

private theorem prime_pow_dvd_mul_left_iff {f A B : Lambda} (hf : Prime f) (hA : ¬ f ∣ A)
    (n : ℕ) : f ^ n ∣ A * B ↔ f ^ n ∣ B := by
  refine ⟨?_, fun h => dvd_mul_of_dvd_right h A⟩
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    intro h
    have hB : f ∣ B := (hf.dvd_or_dvd ((dvd_pow_self f (Nat.succ_ne_zero n)).trans h)).resolve_left hA
    obtain ⟨B', rfl⟩ := hB
    rw [pow_succ', mul_left_comm A f] at h
    rw [pow_succ', mul_dvd_mul_iff_left hf.ne_zero]
    exact ih ((mul_dvd_mul_iff_left hf.ne_zero).1 h)

/-- A prime power pulls back through a legal triangular composition along an inner relation.
The complete normalizer lies below the chart's own period, not necessarily below a finer period. -/
theorem pow_dvd_compositionMap_iff {η : MarkedInner} (hη : η.IsLegal)
    {g f ν F : Lambda} (hν0 : ν ≠ 0)
    (hν : ν ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hg : compositionMap η g = ν * f) (t : ℕ) :
    f ^ t ∣ compositionMap η F ↔ g ^ t ∣ F := by
  by_cases hF : F = 0
  · simp [hF]
  have hνpow : ν ^ t ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} :=
    Subalgebra.pow_mem _ hν t
  have hmap : compositionMap η (g ^ t) = ν ^ t * f ^ t := by rw [map_pow, hg, mul_pow]
  constructor
  · intro h
    apply dvd_of_image_dvd hη hF (pow_ne_zero t hν0) (degreeOf_pv_eq_zero_of_low hη hνpow)
    rw [hmap]
    exact mul_dvd_mul_left _ h
  · intro h
    have h' := map_dvd (compositionMap η) h
    rw [hmap] at h'
    exact (dvd_mul_left _ _).trans h'

private theorem not_dvd_of_degreeOf_one {f u : Lambda} {L : ℕ+}
    (hf : degreeOf L f = 1) (hu : degreeOf L u = 0) (hu0 : u ≠ 0) : ¬ f ∣ u := by
  rintro ⟨z, hz⟩
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  have hz0 : z ≠ 0 := by intro h; exact hu0 (by simp [hz, h])
  rw [hz, degreeOf_mul_eq hf0 hz0, hf] at hu
  omega

private theorem not_dvd_of_supported_below {f u : Lambda} (L : ℕ+) (hf : degreeOf L f = 1)
    {n : ℕ} (hn : n ≤ (L : ℕ)) (hu : u ∈ supported ℚ {k : ℕ+ | (k : ℕ) < n})
    (hu0 : u ≠ 0) : ¬ f ∣ u := by
  apply not_dvd_of_degreeOf_one hf _ hu0
  exact degreeOf_zero_of_supported hu (by simpa only [Set.mem_ofPred_eq, not_lt] using hn)

/-- Cross multiplication by complete normalizers preserves exact order at the common prime. -/
private theorem exact_order_of_cross_product {f A B F R : Lambda} (hf : Prime f)
    (hA : ¬ f ∣ A) (hB : ¬ f ∣ B) (hR : ¬ f ∣ R) {t : ℕ}
    (h : A * F = B * (f ^ t * R)) : f ^ t ∣ F ∧ ¬ f ^ (t + 1) ∣ F := by
  constructor
  · apply (prime_pow_dvd_mul_left_iff hf hA t).1
    rw [h, mul_left_comm B]
    exact dvd_mul_right _ _
  · intro hnext
    have hd : f ^ (t + 1) ∣ B * (f ^ t * R) := h ▸ dvd_mul_of_dvd_right hnext A
    have h' := (prime_pow_dvd_mul_left_iff hf hB (t + 1)).1 hd
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero t hf.ne_zero)] at h'
    exact hR h'

/-! ### The positive ordinary operator -/

/-- The integral phase of `2 V + δ` in an ordinary reading. -/
def ordinaryProbePhase (η : MarkedInner) : ℤ := 2 * ordTheta η + gaugeSigma η

/-- The pullback of the positive operator on the parent in the ordinary reading `η`. -/
def ordinaryProbeSectionOp (η : MarkedInner) (k : ℕ) : Derivation ℚ Lambda Lambda :=
  mixedOp ((2 * η.period : ℤ) : ℚ) (ordinaryProbePhase η : ℚ) k

private theorem ordinary_probe_covariance {η : MarkedInner} (hη : η.IsLegal)
    (ho : η.IsOrdinary) {k : ℕ} (hk : 1 ≤ k) (F : Lambda) :
    2 * wDeriv (k * η.period.toNat) (compositionMap η F) +
        pDeriv (k * η.period.toNat) (compositionMap η F) =
      ooChi η ^ k * compositionMap η (ordinaryProbeSectionOp η k F) := by
  have hH := oo_hall_covariance hη ho hk F
  rw [ooSigma_eq_C] at hH
  rw [two_wDeriv_add_pDeriv (compositionMap η) (ooChi η) _ _ _ _ k F hH
    (oo_weighted_covariance hη ho hk F)]
  unfold ordinaryProbeSectionOp ordinaryProbePhase
  push_cast
  rfl

private theorem ordinary_probe_parent {η : MarkedInner} (hη : η.IsLegal)
    (ho : η.IsOrdinary) {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : 1 ≤ k) :
    fullNormalizer η D *
      (2 * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) +
        pDeriv (k * η.period.toNat) (cellSchur (η.compose D))) =
      ooChi η ^ k * compositionMap η (ordinaryProbeSectionOp η k (cellSchur D)) := by
  have hw := vKilled_fullNormalizer hη D k hk
  have hp : pDeriv (k * η.period.toNat) (fullNormalizer η D) = 0 := by
    unfold fullNormalizer
    exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _)
      (normalization_killed hη.readoutLegal D hk)
  have h := ordinary_probe_covariance hη ho hk (cellSchur D)
  rw [compositionMap_cellSchur hη hD, Derivation.leibniz, Derivation.leibniz, hw, hp] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  calc
    _ = 2 * (fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D))) +
        fullNormalizer η D * pDeriv (k * η.period.toNat) (cellSchur (η.compose D)) := by ring
    _ = _ := h

private theorem ordinary_probe_section_integral (η : MarkedInner) {k : ℕ} (hk : 1 ≤ k)
    {F : Lambda} (hF : IntegralPolynomial F) :
    IntegralPolynomial (ordinaryProbeSectionOp η k F) := by
  have h := isInt_of_integral hF
  have hV := (isInt_weightDer (s := k) h).smul_int (2 * η.period)
  have hH := (isInt_hallDer (s := k) h).smul_int (ordinaryProbePhase η)
  rw [← wDeriv_eq_weightDer hk] at hV
  rw [← pDeriv_eq_hallDer k] at hH
  simpa only [IntegralPolynomial, ordinaryProbeSectionOp, mixedOp, Derivation.add_apply,
    Derivation.smul_apply]
    using (hV.add hH).coeff

/-! ### Integral division and triangular readout -/

private theorem exists_int_of_integral_smul {q : ℚ} {P : Lambda} (hP : IsPrimitiveIntegral P)
    (h : IntegralPolynomial (q • P)) : ∃ z : ℤ, q = (z : ℚ) := by
  have hd : q.den = 1 := by
    by_contra hne
    have hp := Nat.minFac_prime hne
    apply hP.2.2 _ hp.one_lt
    intro m
    obtain ⟨z, hz⟩ := h m
    rw [coeff_smul, smul_eq_mul, ← integral_coefficient_num hP.1] at hz
    have hkey : (q.den : ℤ) * z = q.num * (P.coeff m).num := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [← hz]
      have hnum := (div_eq_iff (show (q.den : ℚ) ≠ 0 by positivity)).1 (Rat.num_div_den q)
      rw [hnum]
      ring
    have hdiv : (q.den.minFac : ℤ) ∣ q.num * (P.coeff m).num := by
      rw [← hkey]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.minFac_dvd _)) _
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hdiv with hn | hc
    · exfalso
      have hnum : q.den.minFac ∣ q.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hn
      have hg := Nat.dvd_gcd hnum (Nat.minFac_dvd q.den)
      rw [q.reduced] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
    · obtain ⟨c, hc⟩ := hc
      refine ⟨c, ?_⟩
      rw [← integral_coefficient_num hP.1, hc]
      push_cast
      rfl
  exact ⟨q.num, by simpa [hd] using (Rat.num_div_den q).symm⟩

/-- Gauss's lemma when only the divisor is primitive: the quotient of an integral polynomial
by a primitive divisor, if it is a rational polynomial, has integral coefficients. -/
theorem integral_of_mul_primitive {G T : Lambda} (hG : IsPrimitiveIntegral G)
    (hGT : IntegralPolynomial (G * T)) : IntegralPolynomial T := by
  by_cases hT : T = 0
  · subst T; exact fun _ => ⟨0, by simp⟩
  obtain ⟨μ, hμ, hprim⟩ := exists_primitive_smul hT
  have he : μ⁻¹ • (G * (μ • T)) = G * T := by
    rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  obtain ⟨z, hz⟩ := exists_int_of_integral_smul (hG.mul hprim) (by rwa [he])
  have hTz : (z : ℚ) • (μ • T) = T := by rw [← hz, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [← hTz]
  exact ((isInt_of_integral hprim.1).smul_int z).coeff

private theorem linear_top_of_homogeneous {T : Lambda} {J : ℕ+}
    (hT : IsWeightedHomogeneous degWeight T (J : ℕ))
    (hc : T.coeff (Finsupp.single J 1) ≠ 0) :
    ∃ c : ℚ, ∃ Q : Lambda, c ≠ 0 ∧ IsBelow (J : ℕ) Q ∧ T = MvPolynomial.C c * X J + Q := by
  let c := T.coeff (Finsupp.single J 1)
  let Q := T - MvPolynomial.C c * X J
  have hlin : IsWeightedHomogeneous degWeight (MvPolynomial.C c * X J) (J : ℕ) :=
    (isWeightedHomogeneous_X ℚ degWeight J).C_mul c
  have hQ : IsWeightedHomogeneous degWeight Q (J : ℕ) := hT.sub hlin
  have hcQ : Q.coeff (Finsupp.single J 1) = 0 := by
    simp [Q, c, coeff_C_mul, coeff_X]
  have hQJ := degreeOf_top_eq_zero hQ hcQ
  refine ⟨c, Q, hc, ?_, by unfold Q; ring⟩
  apply mem_supported.mpr
  intro j hj
  have hj' := (mem_supported.mp (homogeneous_top hQ).1) hj
  have hn : j ≠ J := fun e => by
    subst j
    exact (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 hj)) hQJ
  exact lt_of_le_of_ne hj' hn

private theorem nonzero_top_of_aligned_images {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegal) {R T A B : Lambda} {I J : ℕ+}
    (hR : IsWeightedHomogeneous degWeight R (I : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (J : ℕ))
    (hcR : R.coeff (Finsupp.single I 1) ≠ 0)
    (hL : pv (periodPNat ω hω) ω.width I = pv (periodPNat η hη) η.width J)
    {n : ℕ} (hn : n ≤ (pv (periodPNat ω hω) ω.width I : ℕ))
    (hA : IsBelow n A) (hB : IsBelow n B) (hB0 : B ≠ 0)
    (hid : A * compositionMap η T = B * compositionMap ω R) :
    T.coeff (Finsupp.single J 1) ≠ 0 := by
  intro hcT
  have hI : ∀ j, I < j → degreeOf j R = 0 := fun j hj =>
    degreeOf_zero_of_supported (homogeneous_top hR).1 (by
      simpa only [Set.mem_ofPred_eq, not_le] using hj)
  have hJ : ∀ j, J < j → degreeOf j T = 0 := fun j hj =>
    degreeOf_zero_of_supported (homogeneous_top hT).1 (by
      simpa only [Set.mem_ofPred_eq, not_le] using hj)
  have hR0 : R ≠ 0 := fun h => hcR (by simp [h])
  have hdeg : 1 ≤ degreeOf I R := by
    simpa using monomial_le_degreeOf I (mem_support_iff.2 hcR)
  obtain ⟨hdw, how⟩ := freshPivotCoefficient hω
  obtain ⟨hde, hoe⟩ := freshPivotCoefficient hη
  have hΦω := MvPolynomial.aeval_unique (compositionMap ω)
  have hΦη := MvPolynomial.aeval_unique (compositionMap η)
  have hRdeg : degreeOf (pv (periodPNat ω hω) ω.width I) (compositionMap ω R) =
      degreeOf I R := by
    rw [hΦω]
    exact degreeOf_aeval_topK hdw how hR0 hdeg hI
  have hTdeg : degreeOf (pv (periodPNat ω hω) ω.width I) (compositionMap η T) = 0 := by
    rw [hL, hΦη]
    have hd := degreeOf_aeval_top_leK hde hoe J T hJ
    rw [degreeOf_top_eq_zero hT hcT] at hd
    exact Nat.le_zero.mp hd
  have hΦR0 : compositionMap ω R ≠ 0 := by
    intro h
    rw [h, degreeOf_zero] at hRdeg
    omega
  have h := congrArg (degreeOf (pv (periodPNat ω hω) ω.width I)) hid
  rw [degreeOf_low_mul_zero hA hn hTdeg, degreeOf_low_mul hB hB0 hΦR0 hn, hRdeg] at h
  omega

/-- **`lem:high-quotients`, candidate half for `thm:ordinary-probes`.**
The supplied short-shift grid gives the discrete source's end sections and the candidate span.
For the positive ordinary operator, the candidate numerator factors as `s_V^t * T` with
`s_V ∤ T`. The integral quotient has weight `a + span V` and is affine in that generator with a
nonzero scalar coefficient. No factorization of the candidate numerator is assumed. -/
theorem ordinary_candidate_high_quotient {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hωρ : 0 ≤ ordTheta ω) (hωzero : ordTheta ω = 0 → ω.case = .a)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y) (hV : Plan.IsRibbon V)
    (hpar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hE : cellSchur ω.E = cellSchur (η.compose V))
    {a b K t : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hK : 2 ≤ K)
    (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hNY : span Y = span V + a * K)
    (hκ : cellSchur (CornerGluing.diagramInterior Y) = cellSchur V ^ t)
    {n : ℕ} (P : SkewGluing.Profile n) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hg : ∀ j, P.g j ≤ 1) (ht : (∑ j, P.g j) = t)
    (hS3 : SeamHigh.SectionsAtLeastThree P)
    (l r : Fin n) (hlr : l ≤ r) (hl : P.g l = 1) (hr : P.g r = 1)
    (hbl : ∀ j, j < l → P.g j = 0) (har : ∀ j, r < j → P.g j = 0)
    {k₀ kₜ : ℕ} (hk₀ : 1 ≤ k₀) (hkₜ : 1 ≤ kₜ)
    (ha₀ : P.xi 0 - P.xi l.succ = b * k₀)
    (haₜ : P.zeta r.castSucc - P.zeta (Fin.last n) = b * kₜ)
    (hND : P.xi 0 - P.zeta (Fin.last n) = 1 + b * K) :
    ∃ J : ℕ+, (J : ℕ) = a + span V ∧
      ∃ T : Lambda,
        ordinaryProbeSectionOp η (a * (K - 1)) (cellSchur Y) = cellSchur V ^ t * T ∧
        ¬ cellSchur V ∣ T ∧ IntegralPolynomial T ∧
        IsWeightedHomogeneous degWeight T (J : ℕ) ∧
        ∃ c : ℚ, ∃ Q : Lambda, c ≠ 0 ∧ IsBelow (J : ℕ) Q ∧
          T = MvPolynomial.C c * X J + Q := by
  let s := b * (K - 1)
  let k := a * (K - 1)
  have hs : 1 ≤ s := Nat.mul_pos (by omega) (by omega)
  have hk : 1 ≤ k := Nat.mul_pos ha (by omega)
  have hshift : k * η.period.toNat = s * ω.period.toNat := by
    dsimp [k, s]
    rw [mul_right_comm a, mul_right_comm b, ← hℓ]
  let I : ℕ+ := ⟨b + 1, by omega⟩
  let J : ℕ+ := ⟨a + span V, by omega⟩
  have hσ0 : ordTheta ω = 0 → gaugeSigma ω = 1 := fun hz => by
    simp [gaugeSigma, hωzero hz]
  obtain ⟨hθ, hθQ⟩ :=
    positive_gauge_phase hωρ (ordTheta_bound hω).2 (gaugeSigma_cases ω) hσ0
  have hρabs : |(ordinaryProbePhase ω : ℚ)| < ((2 * ω.period : ℤ) : ℚ) := by
    unfold ordinaryProbePhase
    have hθ' : (0 : ℚ) < ((2 * ordTheta ω + gaugeSigma ω : ℤ) : ℚ) := by exact_mod_cast hθ
    rw [abs_of_pos hθ']
    exact_mod_cast hθQ
  obtain ⟨R, hRs, hRwt, cR, hRc, -, hRpos⟩ :=
    SeamHigh.source_high_quotient_spacing P hg hS3 l r hlr hl hr hbl har hb hk₀ hkₜ hK
      ha₀ haₜ hND ((2 * ω.period : ℤ) : ℚ) (ordinaryProbePhase ω : ℚ)
  obtain ⟨hcR, hRh₁⟩ := hRpos hρabs
  have hRtop : R.coeff (Finsupp.single I 1) ≠ 0 := by
    change R.coeff (Finsupp.single ⟨b + 1, by omega⟩ 1) ≠ 0
    rw [hRc]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcR
  have hRD : ordinaryProbeSectionOp ω s (cellSchur D) = X 1 ^ t * R := by
    rw [hDP, cellSchur_translate, cellSchur_cells, ordinaryProbeSectionOp, mixedOp,
      wDeriv_eq_weightDer hs, pDeriv_eq_hallDer s, ← ht]
    exact hRs
  let f := cellSchur ω.E
  let g := cellSchur V
  let ν := fullNormalizer η V
  let F := ordinaryProbeSectionOp η k (cellSchur Y)
  let A := fullNormalizer ω D * ooChi η ^ k
  let B := fullNormalizer η Y * ooChi ω ^ s
  have hf : Prime f := (irreducible_cellSchur_connected hω.1.1).prime
  have hΦg : compositionMap η g = ν * f := by
    dsimp [g, ν, f]
    rw [compositionMap_cellSchur hη hV.1, ← hE]
  have hν0 : ν ≠ 0 := SkewMarkedFactor.fullNormalizer_ne_zero hη V
  have hν : IsBelow η.period.toNat ν := fullNormalizer_mem_supported hη V
  have hΦR : ¬ f ∣ compositionMap ω R := by
    intro h
    have h₁ : compositionMap ω (X 1) = (1 : Lambda) * f := by
      rw [compositionMap_X_one, one_mul]
    have hd := (pow_dvd_compositionMap_iff (F := R) hω one_ne_zero (Subalgebra.one_mem _) h₁ 1).1
      (by simpa only [pow_one] using h)
    exact hRh₁ (by simpa only [pow_one] using hd)
  have hparentω := ordinary_probe_parent hω hoω hD hs
  have hparentη := ordinary_probe_parent hη hoη hY hk
  rw [hRD, map_mul, map_pow, compositionMap_X_one] at hparentω
  rw [hshift, ← hpar] at hparentη
  have hcross : A * compositionMap η F = B * (f ^ t * compositionMap ω R) := by
    dsimp only [A, B, F, f]
    calc
      _ = fullNormalizer ω D *
          (ooChi η ^ k * compositionMap η (ordinaryProbeSectionOp η k (cellSchur Y))) := by ring
      _ = fullNormalizer η Y *
          (ooChi ω ^ s * (cellSchur ω.E ^ t * compositionMap ω R)) := by
            rw [← hparentη, ← hparentω]
            ring
      _ = _ := by ring
  have hLω : span ω.E = ω.period.toNat + ω.width := by
    have h := hω.1.span_eq
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hLη : span ω.E = span V * η.period.toNat + η.width := by
    have he := span_eq_of_cellSchur_eq hω.1.1 (hη.isConnectedSkew_compose hV.1) hE
    have h := MarkedInner.span_compose hV.1 hη
    rw [← he, ← Int.toNat_of_nonneg hη.period_pos.le] at h
    exact_mod_cast h
  let L : ℕ+ := pv (periodPNat ω hω) ω.width 1
  have hL : (L : ℕ) = span ω.E := by simp [L, periodPNat_coe, hLω]
  have hpL : ω.period.toNat ≤ (L : ℕ) := by omega
  have hqL : η.period.toNat ≤ (L : ℕ) := by
    have := hV.1.2.1
    have hm : 1 ≤ span V := Finset.card_pos.2 (this.image content)
    rw [hL, hLη]
    have hmq : η.period.toNat ≤ span V * η.period.toNat := by
      simpa only [one_mul] using Nat.mul_le_mul_right η.period.toNat hm
    omega
  have hfL : degreeOf L f = 1 := degreeOf_cellSchur_span hω.1.1 L hL
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  have hχw : IsBelow ω.period.toNat (ooChi ω) := hωχ.mem_supported hω
  have hχη : IsBelow η.period.toNat (ooChi η) := hηχ.mem_supported hη
  have hχw0 := hωχ.ne_zero hω
  have hχη0 := hηχ.ne_zero hη
  have hLift : ∀ {d : ℕ} {U : Lambda}, d ≤ (L : ℕ) → IsBelow d U → IsBelow (L : ℕ) U :=
    fun hd hU => supported_mono (fun _ hj => lt_of_lt_of_le hj hd) hU
  have hA : IsBelow (L : ℕ) A :=
    (hLift hpL (fullNormalizer_mem_supported hω D)).mul ((hLift hqL hχη).pow k)
  have hB : IsBelow (L : ℕ) B :=
    (hLift hqL (fullNormalizer_mem_supported hη Y)).mul ((hLift hpL hχw).pow s)
  have hA0 : A ≠ 0 :=
    mul_ne_zero (SkewMarkedFactor.fullNormalizer_ne_zero hω D) (pow_ne_zero _ hχη0)
  have hB0 : B ≠ 0 :=
    mul_ne_zero (SkewMarkedFactor.fullNormalizer_ne_zero hη Y) (pow_ne_zero _ hχw0)
  have hOrder := exact_order_of_cross_product hf
    (not_dvd_of_supported_below L hfL le_rfl hA hA0)
    (not_dvd_of_supported_below L hfL le_rfl hB hB0) hΦR hcross
  have htransfer (j : ℕ) : f ^ j ∣ compositionMap η F ↔ g ^ j ∣ F :=
    pow_dvd_compositionMap_iff hη hν0 hν hΦg j
  obtain ⟨T, hT⟩ := (htransfer t).1 hOrder.1
  have hTnodvd : ¬ g ∣ T := by
    intro hd
    apply hOrder.2
    apply (htransfer (t + 1)).2
    rw [hT, pow_succ]
    exact mul_dvd_mul_left _ hd
  have hTint : IntegralPolynomial T := by
    apply integral_of_mul_primitive ((isPrimitiveIntegral_cellSchur hV.1.1).pow t)
    rw [← hT]
    exact ordinary_probe_section_integral η hk (integral_polynomial_cell_schur hY.1)
  have hgwt : IsWeightedHomogeneous degWeight g (span V) := by
    rw [← hV.2]
    exact isWeightedHomogeneous_cellSchur hV.1.1
  have hgwt' : IsWeightedHomogeneous degWeight (g ^ t) (t * span V) := by
    simpa only [Nat.nsmul_eq_mul] using hgwt.pow t
  have hg0 : g ^ t ≠ 0 := pow_ne_zero _ (irreducible_cellSchur_connected hV.1).ne_zero
  have hκwt := isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hY.1)
  rw [hκ] at hκwt
  have hIcard := IsWeightedHomogeneous.inj_right hg0 hκwt hgwt'
  have hYcard : Y.card = span V + a * K + t * span V := by
    have h := CornerGluing.card_eq_span_add_interior hY.1
    change Y.card = span Y + (CornerGluing.diagramInterior Y).card at h
    rw [hNY, hIcard] at h
    exact h
  have hFwt : IsWeightedHomogeneous degWeight F (Y.card - k) :=
    (mixedOp_homogeneous _ _ hk (isWeightedHomogeneous_cellSchur hY.1)).1
  have hT0 : T ≠ 0 := fun h => hTnodvd (by rw [h]; exact dvd_zero g)
  obtain ⟨j, hTwt⟩ := exists_isWeightedHomogeneous_of_mul hT0 hg0 (by
    rw [mul_comm, ← hT]
    exact hFwt)
  have hwt := IsWeightedHomogeneous.inj_right (mul_ne_zero hg0 hT0)
    (hgwt'.mul hTwt) (hT ▸ hFwt)
  have hj : j = (J : ℕ) := by
    have hk' : k + a = a * K := by
      calc
        k + a = a * ((K - 1) + 1) := by dsimp [k]; ring
        _ = a * K := by rw [Nat.sub_add_cancel (show 1 ≤ K by omega)]
    change j = a + span V
    omega
  rw [hj] at hTwt
  have hquot : (A * ν ^ t) * compositionMap η T = B * compositionMap ω R := by
    rw [hT, map_mul, map_pow, hΦg, mul_pow] at hcross
    apply mul_left_cancel₀ (pow_ne_zero t hf.ne_zero)
    calc
      _ = A * ((ν ^ t * f ^ t) * compositionMap η T) := by ring
      _ = B * (f ^ t * compositionMap ω R) := hcross
      _ = _ := by ring
  have htopShare : pv (periodPNat ω hω) ω.width I = pv (periodPNat η hη) η.width J := by
    apply PNat.eq
    change (b + 1) * ω.period.toNat + ω.width = (a + span V) * η.period.toNat + η.width
    simp only [Nat.add_mul, one_mul]
    omega
  have htopAbove : (L : ℕ) ≤ (pv (periodPNat ω hω) ω.width I : ℕ) := by
    change 1 * ω.period.toNat + ω.width ≤ (I : ℕ) * ω.period.toNat + ω.width
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (show 1 ≤ (I : ℕ) from I.pos)) _
  have hRI : IsWeightedHomogeneous degWeight R (I : ℕ) := hRwt
  have hcT := nonzero_top_of_aligned_images hω hη hRI hTwt hRtop htopShare htopAbove
    (hA.mul ((hLift hqL hν).pow t)) hB hB0 hquot
  exact ⟨J, rfl, T, hT, hTnodvd, hTint, hTwt, linear_top_of_homogeneous hTwt hcT⟩

end SkewPeriodComparison
