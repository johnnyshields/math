-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedProbeConsumers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedProbeConsumers.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedProbeConsumers.lean (dependency closure of the cell admission)
import SkewPeriodComparison.MixedHighQuotients
import SkewPeriodComparison.OrdinaryWideResidue
import SkewPeriodComparison.ProbeResidueReduction
import SkewPeriodComparison.ModularSaturation
import SkewPeriodComparison.RootedTransport

/-!
# Mixed uniform-ribbon probe consumers

The short-quotient and rooted-comparison steps of `prop:mixed-zero-join-probes`.
The candidate's literal endpoint words and complementary pencils are explicit inputs.
-/

noncomputable section

namespace SkewPeriodComparison.MixedProbeConsumers

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private theorem below_of_dvd {q : ℕ} {F G : Lambda} (hG : IsBelow q G)
    (hG0 : G ≠ 0) (h : F ∣ G) : IsBelow q F := by
  obtain ⟨H, rfl⟩ := h
  have hF0 : F ≠ 0 := fun e => hG0 (by simp [e])
  have hH0 : H ≠ 0 := fun e => hG0 (by simp [e])
  apply mem_supported.mpr
  intro j hj
  by_contra hbad
  have hz := degreeOf_zero_of_supported hG (k := j) (by simpa using hbad)
  rw [degreeOf_mul_eq hF0 hH0] at hz
  exact (mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hj)) (by omega)

private theorem narrow_multiplier_below {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov ω χ ρ) {V : Diagram} (hV : Plan.IsRibbon V)
    (hV₂ : 2 ≤ V.card) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hn : ω.width < η.period.toNat) : IsBelow η.period.toNat χ := by
  obtain ⟨A, B, _, hB, _, hB0, he⟩ :=
    ProbeResidueReduction.narrow_middle_ancestry hω hη hV.1 hV₂ hinner hn
  change A * normalizerDiagonal ω = B * compositionMap η
    (cellSchur (CornerGluing.diagramInterior V)) at he
  rw [interior_ribbon hV, cellSchur_empty, map_one, mul_one] at he
  have hZ : IsBelow η.period.toNat (normalizerDiagonal ω) :=
    below_of_dvd hB hB0 ⟨A, by rw [← he, mul_comm]⟩
  have hrow : IsBelow η.period.toNat (normalizerRow ω) :=
    supported_mono (fun _ h => lt_of_le_of_lt h hn) (cellSchur_mem_smallGens hω.isSkew_W)
  have hcol : IsBelow η.period.toNat (normalizerColumn ω) :=
    supported_mono (fun _ h => lt_of_le_of_lt (h.trans (MarkedInner.span_hatMarkFin_le ω)) hn)
      (cellSchur_mem_smallGens hω.isSkew_hatMarkFin)
  obtain ⟨e, he, rfl⟩ := hCov.1
  exact Subalgebra.mul_mem _ (he.mem_supported' _) ((hrow.mul hcol).mul hZ)

private theorem fine_ratio_of_below {q : ℕ} {P D : Lambda}
    (hP : IsPrimitiveIntegral P) (hD : IsPrimitiveIntegral D)
    (hp : IsBelow q P) (hd : IsBelow q D) : FineFieldRatio q P D := by
  intro ℓ hℓ
  let φ : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
  have hφ (r : ℤ) : φ r = 0 ↔ (ℓ : ℤ) ∣ r :=
    ZMod.intCast_zmod_eq_zero_iff_dvd r ℓ
  exact ⟨redK φ P, redK φ D, redK_mem_supported φ hP.1 hp, redK_mem_supported φ hD.1 hd,
    redK_ne_zero φ hℓ hφ hD, mul_comm _ _⟩

private theorem primitive_variable (i : ℕ+) : IsPrimitiveIntegral (X i : Lambda) := by
  refine ⟨integral_polynomial_X i, X_ne_zero i, fun n hn hd => ?_⟩
  obtain ⟨z, hz⟩ := hd (Finsupp.single i 1)
  have hz' : (n : ℤ) * z = 1 := by
    apply Int.cast_injective (α := ℚ)
    simpa [coeff_X] using hz.symm
  have hnd : (n : ℤ) ∣ 1 := ⟨z, hz'.symm⟩
  have he := Int.natCast_dvd_natCast.mp (show (n : ℤ) ∣ (1 : ℕ) from hnd)
  exact hn.ne' (Nat.dvd_one.mp he)

private theorem positive_primitive_part {P : Lambda} (hP : P ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ ∃ P₀ : Lambda, IsPrimitiveIntegral P₀ ∧ P = c • P₀ := by
  obtain ⟨u, hu, hp⟩ := exists_primitive_smul hP
  rcases lt_or_gt_of_ne hu with hn | hp'
  · refine ⟨(-u)⁻¹, inv_pos.mpr (neg_pos.mpr hn), -(u • P), hp.neg, ?_⟩
    rw [← neg_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hu), one_smul]
  · exact ⟨u⁻¹, inv_pos.mpr hp', u • P, hp, by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]⟩

private theorem normalized_integral {P P₀ : Lambda} {c : ℚ}
    (hc : 0 < c) (hP : P = c • P₀) (hp : IsPrimitiveIntegral P₀) {i : ℕ+}
    (ht : |P.coeff (Finsupp.single i 1)| = c) :
    IntegralPolynomial ((P.coeff (Finsupp.single i 1))⁻¹ • P) := by
  set d := P.coeff (Finsupp.single i 1) with hd
  have hs : d = c ∨ d = -c := by
    rcases le_total 0 d with h | h
    · left; rwa [abs_of_nonneg h] at ht
    · right; rw [abs_of_nonpos h] at ht; linarith
  rcases hs with h | h
  · rw [h, hP, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hp.1
  · have h' : (-c)⁻¹ * c = -1 := by field_simp
    rw [h, hP, smul_smul, h', neg_one_smul]
    exact hp.neg.1

private theorem normalize_rays {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hωCov : WeightedCov ω χω ρω) (hηCov : WeightedCov η χη ρη)
    {V : Diagram} (hV : Plan.IsRibbon V) {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    {j : ℕ+} (hj : (j : ℕ) = a + span V) (hcop : IsCoprime (a : ℤ) b)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (hL : span ω.E = span V * η.period.toNat + η.width)
    (hΦV : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E)
    {R T ε : Lambda} (hε : IsSign ε)
    (hR : IsWeightedHomogeneous degWeight R (b + 1))
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hcR : R.coeff (Finsupp.single b.succPNat 1) ≠ 0)
    (hId : χω ^ b * compositionMap η T = ε * fullNormalizer η V * χη ^ a * compositionMap ω R)
    (hbranch : FineFieldRatio η.period.toNat (χη ^ a) (χω ^ b * fullNormalizer η V ^ b) ∨
      R = R.coeff (Finsupp.single b.succPNat 1) • X b.succPNat) :
    T.coeff (Finsupp.single j 1) ≠ 0 ∧
      IntegralPolynomial ((R.coeff (Finsupp.single b.succPNat 1))⁻¹ • R) ∧
      IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T) := by
  let d := R.coeff (Finsupp.single b.succPNat 1)
  obtain ⟨e, he, ht⟩ := top_coeff_eq hω hη hωCov hηCov hV hclock hL hΦV
    b.succPNat j rfl hj hR hT hε hId
  have hcT : T.coeff (Finsupp.single j 1) ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (by rcases he with rfl | rfl <;> norm_num) hcR
  have hAbs : |T.coeff (Finsupp.single j 1)| = |d| := by
    rw [ht, abs_mul]
    rcases he with rfl | rfl <;> simp [d]
  obtain ⟨c, hc, R₀, hpR, hRc⟩ := positive_primitive_part (P := R) (fun h => hcR (by simp [h]))
  obtain ⟨c', hc', T₀, hpT, hTc'⟩ := positive_primitive_part (P := T) (fun h => hcT (by simp [h]))
  have heq := content_eq_of_identity hη hω hωCov hηCov (V := V) hε hpR hpT hc' hc
    (by simpa only [← hRc, ← hTc'] using hId)
  have hTc : T = c • T₀ := heq ▸ hTc'
  have hA : |d| = c := by
    rcases hbranch with hFine | hRow
    · have hj' : j = (⟨a + span V, by omega⟩ : ℕ+) := PNat.eq hj
      apply modular_saturation hω hη hωCov hηCov hV ha hb hcop hclock hL hΦV hε hpR hpT hc
      · rwa [← hRc]
      · rwa [← hTc, ← hj]
      · rw [← hRc]
      · rw [← hTc, ← hj', hAbs]
      · simpa only [← hRc, ← hTc] using hId
      · exact hFine
    · have hx : (d / c) • (X b.succPNat : Lambda) = R₀ := by
        apply smul_right_injective _ hc.ne'
        change c • ((d / c) • (X b.succPNat : Lambda)) = c • R₀
        rw [smul_smul, mul_div_cancel₀ _ hc.ne', ← hRc]
        exact hRow.symm
      rcases eq_one_or_neg_one_of_smul hpR (primitive_variable _) hx with h | h
      · simp [(div_eq_iff hc.ne').mp h, hc.le]
      · simp [(div_eq_iff hc.ne').mp h, hc.le]
  exact ⟨hcT, normalized_integral hc hRc hpR hA,
    normalized_integral hc hTc hpT (hAbs.trans hA)⟩

private theorem span_compose_nat {ω : MarkedInner} (hω : ω.IsLegal) {J : Diagram}
    (hJ : IsConnectedSkew J) : span (ω.compose J) = span J * ω.period.toNat + ω.width := by
  have h := MarkedInner.span_compose hJ hω
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
  exact_mod_cast h

private theorem inner_span_nat {ω : MarkedInner} (hω : ω.IsLegal) :
    span ω.E = ω.period.toNat + ω.width := by
  have h := hω.1.span_eq
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
  exact_mod_cast h

private theorem weight_le_of_dvd {F G : Lambda} {a b : ℕ}
    (hF : IsWeightedHomogeneous degWeight F a) (hG : IsWeightedHomogeneous degWeight G b)
    (hG0 : G ≠ 0) (hd : F ∣ G) : a ≤ b := by
  classical
  obtain ⟨H, rfl⟩ := hd
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hG0 (support_eq_empty.mp h))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp (MvPolynomial.support_mul F H hm)
  have hf := hF (mem_support_iff.mp hx)
  have hg := hG (mem_support_iff.mp hm)
  rw [← hxy, map_add, hf] at hg
  omega

theorem equal_smaller_composites {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω : ℚ} (hωCov : WeightedCov ω χω ρω)
    {D J B V : Diagram} (hD : IsConnectedSkew D) (hJ : Plan.IsRibbon J)
    (hB : Plan.IsRibbon B) {a b K t : ℕ} (hb : 2 ≤ b) (hK : 2 ≤ K)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (hJsize : J.card = b + 1) (hBsize : B.card = a + span V) (hm : 0 < span V)
    (hL : span ω.E = span V * η.period.toNat + η.width)
    {R T ε : Lambda} {cR cT : ℚ} (hcR : cR ≠ 0) (hcT : cT ≠ 0)
    (hR : R = cR • cellSchur J) (hT : T = cT • cellSchur B)
    (hQuot : mixedOp (ω.period : ℚ) ρω (b * (K - 1)) (cellSchur D) = X 1 ^ t * R)
    (hId : χω ^ b * compositionMap η T = ε * fullNormalizer η V * χη ^ a * compositionMap ω R) :
    let ℓ := b * ω.period.toNat
    let s := ℓ * (K - 1)
    span (ω.compose J) = ℓ + span ω.E ∧ span (η.compose B) = ℓ + span ω.E ∧
      cellSchur (ω.compose J) = cellSchur (η.compose B) ∧
      cellSchur (ω.compose J) ∣ wDeriv s (cellSchur (ω.compose D)) ∧
      wDeriv s (cellSchur (ω.compose D)) ≠ 0 ∧
      (ω.compose J).card ≤ (ω.compose D).card - s ∧
      (ω.compose D).card - s < (ω.compose D).card := by
  let N := b * ω.period.toNat + span ω.E
  let s := b * ω.period.toNat * (K - 1)
  have hJc := hω.isConnectedSkew_compose hJ.1
  have hBc := hη.isConnectedSkew_compose hB.1
  have hDc := hω.isConnectedSkew_compose hD
  have hNJ : span (ω.compose J) = N := by
    unfold N
    rw [span_compose_nat hω hJ.1, ← hJ.2, hJsize, Nat.add_mul, one_mul, inner_span_nat hω,
      Nat.add_assoc]
  have hNB : span (η.compose B) = N := by
    rw [span_compose_nat hη hB.1, ← hB.2, hBsize, Nat.add_mul, ← hclock]
    unfold N
    omega
  have hp : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have hpN : ω.period.toNat ≤ N := by unfold N; rw [inner_span_nat hω]; omega
  have hqN : η.period.toNat ≤ N := by
    have he : η.period.toNat ≤ span V * η.period.toNat := by
      simpa only [one_mul] using Nat.mul_le_mul_right η.period.toNat (show 1 ≤ span V from hm)
    unfold N
    omega
  let i : ℕ+ := ⟨N, hp.trans_le hpN⟩
  let F := cellSchur (ω.compose J)
  have hF := irreducible_cellSchur_connected hJc
  have hFdeg : F.degreeOf i = 1 := degreeOf_cellSchur_span hJc i hNJ.symm
  have notDiv {S : Lambda} (hS : IsBelow N S) (hS0 : S ≠ 0) : ¬ F ∣ S := by
    intro he
    have h := degreeOf_zero_of_supported (below_of_dvd hS hS0 he) (k := i) (lt_irrefl N)
    omega
  have raise {x : ℕ} {U : Lambda} (hx : x ≤ N) (hU : IsBelow x U) : IsBelow N U :=
    supported_mono (fun _ (h : _ < x) => h.trans_le hx) hU
  have hA : IsBelow N (χω ^ b * C cT * fullNormalizer η B) :=
    (((raise hpN (hωCov.mem_supported hω)).pow b).mul (by
      rw [← algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ _)).mul (raise hqN (fullNormalizer_mem_supported hη B))
  have hA0 : χω ^ b * C cT * fullNormalizer η B ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hωCov.ne_zero hω)) (C_ne_zero.mpr hcT))
      (SkewRibbonPeriod.fullNormalizer_ne_zero hη B)
  have hEq : cellSchur (ω.compose J) = cellSchur (η.compose B) := by
    rw [hR, hT, map_smul, map_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      compositionMap_cellSchur hω hJ.1, compositionMap_cellSchur hη hB.1] at hId
    have he : (χω ^ b * C cT * fullNormalizer η B) * cellSchur (η.compose B) =
        (ε * fullNormalizer η V * χη ^ a * C cR * fullNormalizer ω J) * F := by
      dsimp only [F]
      linear_combination hId
    have hd := (hF.prime.dvd_or_dvd
      (show F ∣ _ * cellSchur (η.compose B) by rw [he]; exact dvd_mul_left _ _)).resolve_left
        (notDiv hA hA0)
    have hass := hF.associated_of_dvd (irreducible_cellSchur_connected hBc) hd
    rw [cellSchur_eq_corner hJc, cellSchur_eq_corner hBc]
    apply CornerGluing.cellSchur_eq_of_associated hJc.1 hBc.1
    rwa [← cellSchur_eq_corner hJc, ← cellSchur_eq_corner hBc]
  have hk : 0 < b * (K - 1) := Nat.mul_pos (by omega) (by omega)
  have hshift : b * (K - 1) * ω.period.toNat = s := by unfold s; ring
  let P := wDeriv s (cellSchur (ω.compose D))
  let H := χω ^ (b * (K - 1)) * cellSchur ω.E ^ t * C cR * fullNormalizer ω J
  have he : fullNormalizer ω D * P = H * F := by
    have h := hωCov.2 _ hk (cellSchur D)
    rw [compositionMap_cellSchur hω hD, Derivation.leibniz,
      vKilled_fullNormalizer hω D _ hk, hshift, hQuot, hR, map_mul, map_pow,
      compositionMap_X_one, map_smul, MvPolynomial.smul_eq_C_mul,
      compositionMap_cellSchur hω hJ.1] at h
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    dsimp only [P, H, F]
    linear_combination h
  have hH0 : H ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (hωCov.ne_zero hω)) (pow_ne_zero _ (irreducible_cellSchur_connected hω.1.1).ne_zero))
    (C_ne_zero.mpr hcR)) (SkewRibbonPeriod.fullNormalizer_ne_zero hω J)
  have hP0 : P ≠ 0 := fun hz => (mul_ne_zero hH0 hF.ne_zero) (by simpa [hz] using he.symm)
  have hd : F ∣ P := (hF.prime.dvd_or_dvd
    (show F ∣ fullNormalizer ω D * P by rw [he]; exact dvd_mul_left _ _)).resolve_left
    (notDiv (raise hpN (fullNormalizer_mem_supported hω D))
      (SkewRibbonPeriod.fullNormalizer_ne_zero hω D))
  have hs : 0 < s := hshift ▸ Nat.mul_pos hk hp
  exact ⟨hNJ, hNB, hEq, hd, hP0, weight_le_of_dvd (isWeightedHomogeneous_cellSchur hJc.1)
    (wDeriv_homogeneous (isWeightedHomogeneous_cellSchur hDc.1)).1 hP0 hd,
    Nat.sub_lt (Finset.card_pos.mpr hDc.2.1) hs⟩

private theorem fine_quotient_weight {Y V : Diagram} (hY : IsConnectedSkew Y)
    (hV : Plan.IsRibbon V) {a K t : ℕ} (ha : 1 ≤ a) (hK : 2 ≤ K)
    (hYspan : span Y = span V + a * K)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    {Q θ : ℚ} {T : Lambda} (hT0 : T ≠ 0)
    (hT : mixedOp Q θ (a * (K - 1)) (cellSchur Y) = cellSchur V ^ t * T) :
    IsWeightedHomogeneous degWeight T (a + span V) := by
  have hcard : (CornerGluing.diagramInterior Y).card = t * span V := by
    rw [CornerGluing.card_eq_sum_edgeComponents]
    calc
      _ = ∑ _Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y), span V := by
        refine sum_congr rfl fun Z hZ => ?_
        obtain ⟨hr, hs⟩ := hcomp Z hZ
        rw [hr.2, span_eq_of_cellSchur_eq hr.1 hV.1 hs]
      _ = _ := by rw [sum_const, hCt, Nat.nsmul_eq_mul]
  have hYcard := CornerGluing.card_eq_span_add_interior hY.1
  change Y.card = span Y + (CornerGluing.diagramInterior Y).card at hYcard
  rw [hYspan, hcard] at hYcard
  have hsize : Y.card - a * (K - 1) = t * span V + (a + span V) := by
    have he := congrArg (a * ·) (show K - 1 + 1 = K by omega)
    rw [Nat.mul_add, mul_one] at he
    omega
  have hG0 : cellSchur V ^ t ≠ 0 := pow_ne_zero _ (irreducible_cellSchur_connected hV.1).ne_zero
  have hG : IsWeightedHomogeneous degWeight (cellSchur V ^ t) (t * span V) := by
    simpa only [hV.2, Nat.nsmul_eq_mul] using (isWeightedHomogeneous_cellSchur hV.1.1).pow t
  have hs : 0 < a * (K - 1) := Nat.mul_pos ha (by omega)
  have h := (mixedOp_homogeneous Q θ hs (isWeightedHomogeneous_cellSchur hY.1)).1
  rw [hT, hsize] at h
  obtain ⟨n, hn⟩ := exists_isWeightedHomogeneous_of_mul hT0 hG0 (by rw [mul_comm]; exact h)
  have he := (hG.mul hn).inj_right (mul_ne_zero hG0 hT0) h
  rwa [Nat.add_left_cancel he] at hn

/-- The rooted-key step of `prop:older-probe-consumers`, applied to the actual smaller
pair furnished by `mixed_zero_join_probes`. -/
theorem mixed_zero_join_rooted_exclusion {ω η : MarkedInner} {D J B : Diagram}
    (hη : (Chart.mk B η).IsProperLegal) (hJ : IsConnectedSkew J) (hJ₂ : 2 ≤ J.card)
    (hJC : IsConnectedSkew (ω.compose J)) (hBC : IsConnectedSkew (η.compose B))
    (hEq : cellSchur (ω.compose J) = cellSchur (η.compose B))
    (hArea : (ω.compose J).card < (ω.compose D).card) (hStrict : η.period < ω.period)
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hKeys : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) : False := by
  let ψ := GluingCore.Chart.mk B (toCornerMark η).toGluing
  have hψ : ψ.IsProperLegal :=
    ⟨hη.1, hη.2.1, hη.2.2.1, (toCornerMark_isLegal hη.2.2.2).toGluing⟩
  have hJcomp : (toCornerMark ω).toGluing.compose J = ω.compose J :=
    ((toCornerMark ω).toGluing_compose J).trans (toCornerMark_compose ω J)
  have hBcomp : ψ.parent = η.compose B :=
    ((toCornerMark η).toGluing_compose B).trans (toCornerMark_compose η B)
  have bridge {G : Diagram} (hG : IsConnectedSkew G) :
      cellSchur G = GluingCore.cellSchur G :=
    (cellSchur_eq_corner hG).trans (CornerGluing.cellSchur_eq_gluing G hG.1)
  have hs : GluingCore.cellSchur ((toCornerMark ω).toGluing.compose J) =
      GluingCore.cellSchur ψ.parent := by
    rw [hJcomp, hBcomp]
    exact (bridge hJC).symm.trans (hEq.trans (bridge hBC))
  have hArea' : ((toCornerMark ω).toGluing.compose J).card < (ω.compose D).card :=
    by rwa [hJcomp]
  have hdvd : ω.period ∣ η.period :=
    conditional_coverage_probes hKeys hmin hnl hJ hJ₂ hψ hs hArea'
  exact (not_lt_of_ge (Int.le_of_dvd hη.2.2.2.period_pos hdvd)) hStrict

/-- Actual smaller probes for `prop:mixed-zero-join-probes`, given the fine endpoint
contract. The two section orders need not agree, and no lower-area hypothesis is used. -/
theorem mixed_zero_join_probes {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed) {sω tω sη tη : ℤ}
    (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    (hParent : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hnd : ¬ η.period ∣ ω.period)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hV : Plan.IsRibbon V) (hm : 2 ≤ span V)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b K : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (W E : BandLattice) (Bw : ProbeOutsideBoard D (W.t + 1))
    (Be : ProbeOutsideBoard Y (E.t + 1))
    (hGW : SectionGrid W Bw) (hGE : SectionGrid E Be)
    (hWm : W.m = 1) (hWa : W.a = b) (hEm : E.m = span V) (hEa : E.a = a)
    (hDt : (CornerGluing.diagramInterior D).card = W.t)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = W.t)
    (hte : E.t = W.t)
    (hWtotal : ∑ i ∈ range (W.t + 1), W.k i = K)
    (hEtotal : ∑ i ∈ range (E.t + 1), E.k i = K)
    (hgE : ∀ i : Fin E.t, Be.entry i.succ i.castSucc = cellSchur V)
    (hEnds : EndWords E (stripCuts Be))
    (hFirst : E.FirstComplement (stripCuts Be) (η.period : ℚ) ((sη - tη : ℤ) : ℚ))
    (hLast : E.LastComplement (stripCuts Be) (η.period : ℚ) ((sη - tη : ℤ) : ℚ)) :
    let k := b * ω.period.toNat * (K - 1)
    ∃ J B₀ : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon B₀ ∧
      J.card = b + 1 ∧ B₀.card = a + span V ∧
      (Chart.mk J ω).IsProperLegal ∧ (Chart.mk B₀ η).IsProperLegal ∧
      IsConnectedSkew (ω.compose J) ∧ IsConnectedSkew (η.compose B₀) ∧
      span (ω.compose J) = b * ω.period.toNat + span ω.E ∧
      span (η.compose B₀) = b * ω.period.toNat + span ω.E ∧
      cellSchur (ω.compose J) = cellSchur (η.compose B₀) ∧
      (ω.compose J).card = (η.compose B₀).card ∧
      cellSchur (ω.compose J) ∣ wDeriv k (cellSchur (ω.compose D)) ∧
      wDeriv k (cellSchur (ω.compose D)) ≠ 0 ∧
      (ω.compose J).card ≤ (ω.compose D).card - k ∧
      (ω.compose D).card - k < (ω.compose D).card := by
  classical
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hωCov := weightedCov_mixed hωl hmω hφω
  have hηCov := weightedCov_mixed hηl hmη hφη
  have hp : 0 < (ω.period : ℚ) := by exact_mod_cast hωl.period_pos
  have hphase := MixedLongIdentity.mixed_long_phase_bound hωl hmω hφω
  have ⟨hpθ, hpQ⟩ := (mixed_covariance_paper hωl hmω hφω).1
  have ⟨hqθ, hqQ⟩ := (mixed_covariance_paper hηl hmη hφη).1
  have hHW := OutsideDeterminant.heightTwo_of_discrete Bw.translation Bw.diagram_eq hdis
  have hHE := heightTwo_of_board_components Be (fun Z hZ => (hcomp Z hZ).1)
  have hgW (i : Fin W.t) : Bw.entry i.succ i.castSucc = X 1 := by
    apply Bw.singleton_entry i.succ i.castSucc
    change outsideSink Bw i.castSucc = outsideSource Bw i.succ + 1
    have h := hGW.band i
    rw [hWm, Nat.cast_one] at h
    omega
  have hK' : W.t + 1 ≤ K := by
    rw [← hWtotal]
    simpa using (Finset.sum_le_sum (s := range (W.t + 1))
      (f := fun _ => 1) (g := W.k) (fun i _ => W.k_pos i))
  have hK : 2 ≤ K := by have := W.t_pos; omega
  have hND : span D = 1 + b * K :=
    (OrdinaryNarrowFinish.source_span_on_grid W Bw hHW hGW).trans (by
      simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hWtotal, hWm, hWa])
  have hNY : span Y = span V + a * K :=
    (OrdinaryNarrowFinish.source_span_on_grid E Be hHE hGE).trans (by
      simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hEtotal, hEm, hEa])
  have hSW : W.shift = b * (K - 1) := by rw [shift_eq_of_total W hWtotal, hWa]
  have hSE : E.shift = a * (K - 1) := by rw [shift_eq_of_total E hEtotal, hEa]
  have hL : span ω.E = span V * η.period.toNat + η.width :=
    (span_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hV.1) hωl.1.1 hinner).symm.trans
      (span_compose_nat hηl hV.1)
  have hΦV : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
    rw [compositionMap_cellSchur hηl hV.1, hinner]
  obtain ⟨R, T, _, _, hRw, _, hcR, hnT, hR, hT, _, _⟩ :=
    MixedHighQuotients.high_quotients_of_section_grid hωl hηl hωCov hηCov hphase
      hη.1 hV.1 hParent hinner hdis ha hb hclock W Bw hGW hWm hWa hDt hWtotal
  have hT0 : T ≠ 0 := fun h => hnT (by rw [h]; exact dvd_zero _)
  have hTw := fine_quotient_weight hη.1 hV ha hK hNY hCt hcomp hT0 hT
  obtain ⟨ε, hε, hId⟩ := exact_high_identity hωl hηl hωCov hηCov
    hω.1 hη.1 hParent ha (by omega) hK W.t_pos hclock hdis hDt hND hV hcomp hCt hNY
    hinner.symm hL hR.symm hT.symm
  have hbranch :
      FineFieldRatio η.period.toNat (mixedChi η ^ a)
          (mixedChi ω ^ b * fullNormalizer η V ^ b) ∨
        R = R.coeff (Finsupp.single b.succPNat 1) • X b.succPNat := by
    by_cases hn : ω.width < η.period.toNat
    · left
      have hχ := narrow_multiplier_below hωl hηl hωCov hV (by rwa [hV.2]) hinner hn
      have hηlow : IsBelow η.period.toNat (mixedChi η) := hηCov.mem_supported hηl
      have hνlow : IsBelow η.period.toNat (fullNormalizer η V) := fullNormalizer_mem_supported hηl V
      exact fine_ratio_of_below ((hηCov.isPrimitiveIntegral hηl).pow a)
        (((hωCov.isPrimitiveIntegral hωl).pow b).mul ((isPrimitiveIntegral_fullNormalizer hηl V).pow b))
        (hηlow.pow a) ((hχ.pow b).mul (hνlow.pow b))
    · right
      have hrows := OrdinaryWideResidue.wide_source_row_count hωl hηl hω.1 hη.1 hV.1
        hω.2.1 hη.2.1 hdis hParent hinner (Nat.le_of_not_gt hn) hnd
      rw [hDt] at hrows
      obtain ⟨c, _, hc⟩ := OrdinaryWideResidue.source_row_quotient hp (abs_lt.mp hphase)
        W Bw hHW hGW hWm (by rwa [hWa]) hrows
      rw [hSW, hWa, hR] at hc
      have he : R = c • (X b.succPNat : Lambda) :=
        mul_left_cancel₀ (pow_ne_zero W.t (X_ne_zero 1)) hc
      have hc' : R.coeff (Finsupp.single b.succPNat 1) = c := by rw [he, coeff_smul, coeff_X]; simp
      rwa [hc']
  let j : ℕ+ := ⟨a + span V, by omega⟩
  obtain ⟨hcT, hIR, hIT⟩ := normalize_rays hωl hηl hωCov hηCov hV ha hb
    (j := j) rfl hcop hclock hL hΦV hε hRw hTw hcR hId hbranch
  have hWEnds := sourceEndWords hHW hGW hWm
  obtain ⟨hwF, hwL⟩ := hWEnds.complements (ω.period : ℚ) ((sω - tω : ℤ) : ℚ)
  obtain ⟨J, hJ, hJsize, cR, hcR', hJR⟩ := probe_realize_of_actual_pencil
    W Bw hHW hGW (X_ne_zero 1) hgW (ω.period : ℚ) ((sω - tω : ℤ) : ℚ)
    (by exact_mod_cast hpθ) (by exact_mod_cast hpQ) hWEnds hwF hwL
    (j := b.succPNat) (by simp [hWa, hWm]) (by rwa [hSW]) hcR hIR
  obtain ⟨B₀, hB, hBsize, cT, hcT', hBT⟩ := probe_realize_of_actual_pencil
    E Be hHE hGE (irreducible_cellSchur_connected hV.1).ne_zero hgE
    (η.period : ℚ) ((sη - tη : ℤ) : ℚ) (by exact_mod_cast hqθ) (by exact_mod_cast hqQ)
    hEnds hFirst hLast (j := j) (congrArg₂ Nat.add hEa.symm hEm.symm)
    (by rwa [hSE, hte]) hcT hIT
  rw [hWa, hWm] at hJsize
  rw [hEa, hEm] at hBsize
  have hJlegal : (Chart.mk J ω).IsProperLegal :=
    ⟨hJ.1, (show 2 ≤ J.card by omega), hω.2.2.1, hωl⟩
  have hBlegal : (Chart.mk B₀ η).IsProperLegal :=
    ⟨hB.1, (show 2 ≤ B₀.card by omega), hη.2.2.1, hηl⟩
  have hJC := hωl.isConnectedSkew_compose hJ.1
  have hBC := hηl.isConnectedSkew_compose hB.1
  obtain ⟨hNJ, hNB, hEq, hdvd, hNZ, hle, hlt⟩ := equal_smaller_composites
    hωl hηl hωCov hω.1 hJ hB hb hK hclock hJsize hBsize (by omega) hL hcR' hcT'
    hJR hBT hR hId
  exact ⟨J, B₀, hJ, hB, hJsize, hBsize, hJlegal, hBlegal, hJC, hBC, hNJ, hNB, hEq,
    SkewGluing.card_eq_of_cellSchur_eq hBC hJC.1 hEq, hdvd, hNZ, hle, hlt⟩

end SkewPeriodComparison.MixedProbeConsumers
