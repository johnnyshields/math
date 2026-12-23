-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeNormalizedIntegrality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeNormalizedIntegrality.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeNormalizedIntegrality.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeCompositeFinish

/-!
# Top-normalized integral ordinary probe rays

Uses `prop:exact-high-identity` and `lem:modular-saturation` in `thm:ordinary-probes`.
The wide branch does not impose a finer-field condition on the source normalizers.
-/

noncomputable section

namespace SkewPeriodComparison.ProbeNormalizedIntegrality

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open ProbeHighRayRealization OutsideHighRay ProbeCompositeFinish

/-- Integrality of the positive ordinary pencil, before division by any component. -/
theorem ordinaryProbeSectionOp_integral (η : MarkedInner) {s : ℕ} (hs : 0 < s)
    {F : Lambda} (hF : IntegralPolynomial F) : IntegralPolynomial (ordinaryProbeSectionOp η s F) := by
  have h := isInt_of_integral hF
  have hV := (isInt_weightDer (s := s) h).smul_int (2 * η.period)
  have hH := (isInt_hallDer (s := s) h).smul_int (ordinaryProbePhase η)
  rw [← wDeriv_eq_weightDer hs] at hV
  rw [← pDeriv_eq_hallDer s] at hH
  simpa only [IntegralPolynomial, ordinaryProbeSectionOp, mixedOp, Derivation.add_apply,
    Derivation.smul_apply] using (hV.add hH).coeff

private theorem primitive_variable (j : ℕ+) : IsPrimitiveIntegral (X j : Lambda) := by
  refine ⟨integral_polynomial_X j, X_ne_zero j, fun n hn hd => ?_⟩
  obtain ⟨z, hz⟩ := hd (Finsupp.single j 1)
  have hz' : (n : ℤ) * z = 1 := by
    apply Int.cast_injective (α := ℚ)
    simpa [coeff_X] using hz.symm
  have hnd : (n : ℤ) ∣ 1 := ⟨z, hz'.symm⟩
  have he := Int.natCast_dvd_natCast.mp (show (n : ℤ) ∣ (1 : ℕ) from hnd)
  exact hn.ne' (Nat.dvd_one.mp he)

/-- Dividing the source derivative by its actual seam power is integral. -/
theorem source_short_quotient_integral (ω : MarkedInner) {D : Diagram} (hD : IsSkew D)
    {s t : ℕ} (hs : 0 < s) {R : Lambda}
    (hR : ordinaryProbeSectionOp ω s (cellSchur D) = X 1 ^ t * R) : IntegralPolynomial R :=
  integral_of_mul_primitive ((primitive_variable 1).pow t)
    (hR ▸ ordinaryProbeSectionOp_integral ω hs (isPrimitiveIntegral_cellSchur hD).1)

/-- Dividing the fine derivative by the actual primitive component power is integral. -/
theorem fine_short_quotient_integral (η : MarkedInner) {Y V : Diagram}
    (hY : IsSkew Y) (hV : IsSkew V) {s t : ℕ} (hs : 0 < s) {T : Lambda}
    (hT : ordinaryProbeSectionOp η s (cellSchur Y) = cellSchur V ^ t * T) :
    IntegralPolynomial T :=
  integral_of_mul_primitive ((isPrimitiveIntegral_cellSchur hV).pow t)
    (hT ▸ ordinaryProbeSectionOp_integral η hs (isPrimitiveIntegral_cellSchur hY).1)

private theorem positive_primitive_part {P : Lambda} (hP : P ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ ∃ P₀ : Lambda, IsPrimitiveIntegral P₀ ∧ P = c • P₀ := by
  obtain ⟨u, hu, hp⟩ := exists_primitive_smul hP
  rcases lt_or_gt_of_ne hu with hn | hp'
  · refine ⟨(-u)⁻¹, inv_pos.mpr (neg_pos.mpr hn), -(u • P), hp.neg, ?_⟩
    rw [← neg_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hu), one_smul]
  · exact ⟨u⁻¹, inv_pos.mpr hp', u • P, hp, by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]⟩

private theorem normalized_integral_of_primitive_scale {P P₀ : Lambda} {c : ℚ}
    (hc : 0 < c) (hP : P = c • P₀) (hP₀ : IsPrimitiveIntegral P₀)
    {i : ℕ+} (htop : |P.coeff (Finsupp.single i 1)| = c) :
    IntegralPolynomial ((P.coeff (Finsupp.single i 1))⁻¹ • P) := by
  set d := P.coeff (Finsupp.single i 1) with hd
  have hsign : d = c ∨ d = -c := by
    rcases le_total 0 d with h | h
    · left; exact (abs_of_nonneg h).symm.trans htop
    · right; rw [abs_of_nonpos h] at htop; linarith
  rcases hsign with h | h
  · rw [h, hP, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hP₀.1
  · have h' : (-c)⁻¹ * c = -1 := by field_simp
    rw [h, hP, smul_smul, h', neg_one_smul]
    exact hP₀.neg.1

private theorem span_and_inherited_pullback {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : Plan.IsRibbon V) (hE : cellSchur ω.E = cellSchur (η.compose V)) :
    span ω.E = span V * η.period.toNat + η.width ∧
      compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
  have hs := span_eq_of_cellSchur_eq hω.1.1 (hη.isConnectedSkew_compose hV.1) hE
  refine ⟨?_, by rw [compositionMap_cellSchur hη hV.1, hE]⟩
  have h := MarkedInner.span_compose hV.1 hη
  rw [← hs, ← Int.toNat_of_nonneg hη.period_pos.le] at h
  exact_mod_cast h

/-- The signed high identity supplies a common positive content scale and equal absolute tops.
No integrality of the normalized rays is used. -/
theorem common_primitive_scales {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {V : Diagram} (hV : Plan.IsRibbon V)
    (hE : cellSchur ω.E = cellSchur (η.compose V)) {a b : ℕ}
    (hℓ : b * ω.period.toNat = a * η.period.toNat)
    {R T ε : Lambda} (hε : IsSign ε) {i j : ℕ+} (hi : (i : ℕ) = b + 1)
    (hj : (j : ℕ) = a + span V)
    (hR : IsWeightedHomogeneous degWeight R (i : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    ∃ c : ℚ, 0 < c ∧ ∃ R₀ T₀ : Lambda,
      IsPrimitiveIntegral R₀ ∧ IsPrimitiveIntegral T₀ ∧ R = c • R₀ ∧ T = c • T₀ ∧
        |R.coeff (Finsupp.single i 1)| = |T.coeff (Finsupp.single j 1)| := by
  obtain ⟨hL, hΦV⟩ := span_and_inherited_pullback hω hη hV hE
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  obtain ⟨e, he, htop⟩ := top_coeff_eq hω hη hωχ hηχ hV hℓ hL hΦV i j hi hj hR hT hε hId
  have hAbs : |R.coeff (Finsupp.single i 1)| = |T.coeff (Finsupp.single j 1)| := by
    rw [htop, abs_mul]
    rcases he with rfl | rfl <;> simp
  have hR0 : R ≠ 0 := fun h => hcR (by simp [h])
  have hT0 : T ≠ 0 := by
    intro h
    simp [h, abs_eq_zero, hcR] at hAbs
  obtain ⟨cR, hcR', R₀, hRp, hRc⟩ := positive_primitive_part hR0
  obtain ⟨cT, hcT', T₀, hTp, hTc⟩ := positive_primitive_part hT0
  have hc : cT = cR := content_eq_of_identity hη hω hωχ hηχ (V := V) hε hRp hTp
    hcT' hcR' (by simpa only [← hRc, ← hTc] using hId)
  exact ⟨cR, hcR', R₀, T₀, hRp, hTp, hRc, hc ▸ hTc, hAbs⟩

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

/-- In the narrow case the actual source multiplier lies below the fine period. The
middle factor is controlled by the inherited ribbon's corner, not by the source width. -/
theorem narrow_source_multiplier_below {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) {V : Diagram}
    (hV : Plan.IsRibbon V) (hE : cellSchur ω.E = cellSchur (η.compose V))
    (hw : ω.width < η.period.toNat) : IsBelow η.period.toNat (ooChi ω) := by
  obtain ⟨hL, hΦV⟩ := span_and_inherited_pullback hω hη hV hE
  have hm : 0 < span V := Finset.card_pos.mpr (hV.1.2.1.image content)
  have hEpos : 0 < span ω.E := Finset.card_pos.mpr (hω.1.1.2.1.image content)
  let I : ℕ+ := ⟨span V, hm⟩
  let J : ℕ+ := ⟨span ω.E, hEpos⟩
  have hJ : (J : ℤ) = (I : ℤ) * η.period + η.width := by
    have h : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    rw [← h]
    exact_mod_cast hL
  obtain ⟨s, s', hs, hs', hCorner⟩ :=
    ribbon_top_relation hη hV hω.1.1 I J rfl hJ rfl hΦV
  obtain ⟨hAη, hBη, hCη⟩ := normalizers_mem_supported hη
  let H := toCornerMark_isLegal hη
  have hTheta : IsBelow η.period.toNat ((toCornerMark η).normalTheta H) := by
    apply isBelow_of_polynomialSpan_lt
    have ht := H.normalTheta_span_le
    have hp := hη.period_pos
    have hwη := hη.2.2.1.2
    change (SkewCornerDescent.Matrix.polynomialSpan ((toCornerMark η).normalTheta H) : ℤ) ≤
      max 0 ((η.width : ℤ) - 1) at ht
    omega
  have hκ : IsBelow η.period.toNat (cellSchur (CornerGluing.diagramInterior η.E)) := by
    have h := H.interiorSchur_single_normalization
    rw [cornerCellSchur_eq, ← normalizerDiagonal_eq hη] at h
    change cellSchur (CornerGluing.diagramInterior η.E) = _ at h
    rw [h]
    exact hTheta.mul hCη
  have hProd : IsBelow η.period.toNat
      (s * cellSchur (CornerGluing.diagramInterior η.E) *
        (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ (span V - 1)) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hs.mem_supported' _) hκ)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hAη hBη) hCη) _)
  have hωκ0 := Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hω.1.1.1)
  have hCorner0 : fullNormalizer η V * (s' * cellSchur (CornerGluing.diagramInterior ω.E)) ≠ 0 :=
    mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη V) (mul_ne_zero hs'.ne_zero' hωκ0)
  have hωκ : IsBelow η.period.toNat (cellSchur (CornerGluing.diagramInterior ω.E)) := by
    apply below_of_dvd (hCorner ▸ hProd : IsBelow η.period.toNat
      (fullNormalizer η V * (s' * cellSchur (CornerGluing.diagramInterior ω.E)))) hCorner0
    refine ⟨fullNormalizer η V * s', ?_⟩
    ring
  have hdiag : normalizerDiagonal ω ∣ cellSchur (CornerGluing.diagramInterior ω.E) := by
    have he := (toCornerMark_isLegal hω).interiorSchur_single_normalization
    rw [cornerCellSchur_eq, ← normalizerDiagonal_eq hω] at he
    change cellSchur (CornerGluing.diagramInterior ω.E) = _ at he
    rw [he]
    exact dvd_mul_left _ _
  have hCω := below_of_dvd hωκ hωκ0 hdiag
  have hAω : IsBelow η.period.toNat (normalizerRow ω) :=
    supported_mono (fun _ h => lt_of_le_of_lt h hw) (cellSchur_mem_smallGens hω.isSkew_W)
  have hBω : IsBelow η.period.toNat (normalizerColumn ω) :=
    supported_mono
      (fun _ h => lt_of_le_of_lt (h.trans (MarkedInner.span_hatMarkFin_le ω)) hw)
      (cellSchur_mem_smallGens hω.isSkew_hatMarkFin)
  obtain ⟨z, hz, he⟩ := (weightedCov_ordinary hω hoω).1
  rw [he]
  exact Subalgebra.mul_mem _ (hz.mem_supported' _)
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hAω hBω) hCω)

private theorem fine_ratio_of_below {q : ℕ} {P D : Lambda}
    (hP : IsPrimitiveIntegral P) (hD : IsPrimitiveIntegral D) (hp : IsBelow q P)
    (hd : IsBelow q D) : FineFieldRatio q P D := by
  intro ℓ hℓ
  let φ : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
  have hφ (r : ℤ) : φ r = 0 ↔ (ℓ : ℤ) ∣ r :=
    ZMod.intCast_zmod_eq_zero_iff_dvd r ℓ
  exact ⟨redK φ P, redK φ D, redK_mem_supported φ hP.1 hp, redK_mem_supported φ hD.1 hd,
    redK_ne_zero φ hℓ hφ hD, mul_comm _ _⟩

/-- The narrow branch of `thm:ordinary-probes`, with its finer-field input produced by the
actual inherited component and the width inequality. -/
theorem narrow_top_normalized_integral {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {V : Diagram} (hV : Plan.IsRibbon V)
    (hE : cellSchur ω.E = cellSchur (η.compose V)) {a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hw : ω.width < η.period.toNat) {R T ε : Lambda} (hε : IsSign ε)
    {i j : ℕ+} (hi : (i : ℕ) = b + 1) (hj : (j : ℕ) = a + span V)
    (hR : IsWeightedHomogeneous degWeight R (i : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    IntegralPolynomial ((R.coeff (Finsupp.single i 1))⁻¹ • R) ∧
    IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T) := by
  obtain ⟨hL, hΦV⟩ := span_and_inherited_pullback hω hη hV hE
  obtain ⟨c, hc, R₀, T₀, hRp, hTp, hRc, hTc, hAbs⟩ :=
    common_primitive_scales hω hη hoω hoη hV hE hℓ hε hi hj hR hT hcR hId
  have hωχ := weightedCov_ordinary hω hoω
  have hηχ := weightedCov_ordinary hη hoη
  have hν : IsBelow η.period.toNat (fullNormalizer η V) := fullNormalizer_mem_supported hη V
  have hηlow : IsBelow η.period.toNat (ooChi η) := hηχ.mem_supported hη
  have hωlow := narrow_source_multiplier_below hω hη hoω hV hE hw
  have hFine := fine_ratio_of_below
    ((hηχ.isPrimitiveIntegral hη).pow a)
    (((hωχ.isPrimitiveIntegral hω).pow b).mul ((isPrimitiveIntegral_fullNormalizer hη V).pow b))
    (hηlow.pow a) ((hωlow.pow b).mul (hν.pow b))
  have hi' : i = b.succPNat := PNat.eq (by simpa only [Nat.succPNat_coe] using hi)
  have hj' : j = (⟨a + span V, by omega⟩ : ℕ+) := PNat.eq hj
  have hA : |R.coeff (Finsupp.single i 1)| = c := by
    apply modular_saturation hω hη hωχ hηχ hV ha hb hcop hℓ hL hΦV hε hRp hTp hc
    · rwa [← hRc, ← hi]
    · rwa [← hTc, ← hj]
    · rw [← hRc, ← hi']
    · rw [← hTc, ← hj', hAbs]
    · simpa only [← hRc, ← hTc] using hId
    · exact hFine
  exact ⟨normalized_integral_of_primitive_scale hc hRc hRp hA,
    normalized_integral_of_primitive_scale hc hTc hTp (hAbs.symm.trans hA)⟩

private theorem ribbonPoly_empty_eq_X {N : ℕ} (hN : 0 < N) :
    ribbonPoly (R := ℚ) N ∅ = X N := by
  have hp : (0 : ℤ) < N := by exact_mod_cast hN
  simp [ribbonPoly, chainProd_pair (R := ℚ) (Nat.zero_le N), SkewPeriodComparison.hh,
    hp.not_gt, hN.ne']

/-- An actual empty-cut source strip gives a one-row high quotient. The optional endpoint
omissions may change its scalar, but do not create any lower terms. -/
theorem source_row_quotient_of_empty_strip {D : Diagram} (B : BandLattice)
    (P : ProbeOutsideBoard D (B.t + 1)) (hH : OutsideDeterminant.HeightTwo P.profile)
    (hG : SectionGrid B P) (hm : B.m = 1)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1)
    (hcuts : stripCuts P = ∅) (ω : MarkedInner) {R : Lambda}
    (hQuot : ordinaryProbeSectionOp ω B.shift (cellSchur D) = X 1 ^ B.t * R)
    {i : ℕ+} (hi : (i : ℕ) = B.a + 1) :
    R = (R.coeff (Finsupp.single i 1)) • X i := by
  let N := B.a + B.m
  have hN : 0 < N := by have := B.m_pos; omega
  let Q := probeQ ω
  let θ := (ordinaryProbePhase ω : ℚ)
  obtain ⟨hf, hl⟩ := (sourceEndWords hH hG hm).complements Q θ
  have he := correctedRay_of_actual_board B P hH hG (X 1) hg ω hf hl
  let c : ℚ := (N : ℚ) * Q + θ -
    (if B.k 0 = 1 then B.m * Q + θ else 0) -
    (if B.k B.t = 1 then B.m * Q + θ else 0)
  have hW : B.correctedWindow (stripCuts P) Q θ = c • (X N : MvPolynomial ℕ ℚ) := by
    rw [hcuts]
    have hwindow := windowSum_self Q θ hN (A := ∅) (empty_subset _) false false
    dsimp only [N] at hwindow
    have hX := ribbonPoly_empty_eq_X hN
    dsimp only [N] at hX
    unfold BandLattice.correctedWindow
    simp only [firstCuts, lastCuts, empty_inter, image_empty, notMem_empty, decide_false,
      hwindow, Bool.toNat_false, Nat.cast_zero, sub_zero, one_mul, hX,
      BandLattice.firstCorrection, BandLattice.lastCorrection]
    dsimp only [c, N]
    by_cases h₁ : B.k 0 = 1 <;> by_cases h₂ : B.k B.t = 1 <;>
      simp [h₁, h₂, MvPolynomial.smul_eq_C_mul] <;> ring
  change (-1 : MvPolynomial ℕ ℚ) ^ P.rows *
      windowRename (ordinaryProbeSectionOp ω B.shift (cellSchur D)) =
    (windowRename (X (1 : ℕ+))) ^ B.t * B.correctedWindow (stripCuts P) Q θ at he
  rw [hQuot, hW, map_mul, map_pow] at he
  let s : ℚ := (-1) ^ P.rows
  have hss : s * s = 1 := by unfold s; rw [← mul_pow]; norm_num
  have hX : windowRename (X (1 : ℕ+)) = X 1 := rename_X _ _
  rw [hX] at he
  have hh : C s * windowRename R = c • (X N : MvPolynomial ℕ ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero B.t (X_ne_zero 1 : (X 1 : MvPolynomial ℕ ℚ) ≠ 0))
    simpa only [s, map_pow, map_neg, map_one, mul_left_comm, ← mul_assoc] using he
  have hi' : (i : ℕ) = N := by simp [N, hm, hi]
  have h' : windowRename R = windowRename ((s * c) • X i) := by
    calc
      _ = C s * (C s * windowRename R) := by rw [← mul_assoc, ← C_mul, hss, map_one, one_mul]
      _ = _ := by rw [hh, map_smul, show windowRename (X i) = X N by rw [windowRename, rename_X, hi'],
              MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, C_mul, mul_assoc]
  have hr : R = (s * c) • X i := rename_injective _ PNat.coe_injective h'
  have hd : R.coeff (Finsupp.single i 1) = s * c := by rw [hr, coeff_smul, coeff_X]; simp
  rwa [hd]

/-- The wide branch uses the row quotient and common content. It requires no bound below the
fine period for a source normalizer. -/
theorem wide_top_normalized_integral {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) {V : Diagram} (hV : Plan.IsRibbon V)
    (hE : cellSchur ω.E = cellSchur (η.compose V)) {a b : ℕ}
    (hℓ : b * ω.period.toNat = a * η.period.toNat) {R T ε : Lambda} (hε : IsSign ε)
    {i j : ℕ+} (hi : (i : ℕ) = b + 1) (hj : (j : ℕ) = a + span V)
    (hR : IsWeightedHomogeneous degWeight R (i : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0)
    (hRow : R = (R.coeff (Finsupp.single i 1)) • X i)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    IntegralPolynomial ((R.coeff (Finsupp.single i 1))⁻¹ • R) ∧
    IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T) := by
  obtain ⟨c, hc, R₀, T₀, hRp, hTp, hRc, hTc, hAbs⟩ :=
    common_primitive_scales hω hη hoω hoη hV hE hℓ hε hi hj hR hT hcR hId
  let d := R.coeff (Finsupp.single i 1)
  have he : (d / c) • (X i : Lambda) = R₀ := by
    apply smul_right_injective _ hc.ne'
    change c • ((d / c) • (X i : Lambda)) = c • R₀
    rw [smul_smul, mul_div_cancel₀ _ hc.ne', ← hRc]
    exact hRow.symm
  have he' := eq_one_or_neg_one_of_smul hRp (primitive_variable i) he
  have htop : |d| = c := by
    rcases he' with he₁ | he₁
    · have hz := (div_eq_iff hc.ne').mp he₁
      simp [hz, hc.le]
    · have hz := (div_eq_iff hc.ne').mp he₁
      simp [hz, hc.le]
  exact ⟨normalized_integral_of_primitive_scale hc hRc hRp htop,
    normalized_integral_of_primitive_scale hc hTc hTp (hAbs.symm.trans htop)⟩

/-- A wide source mark cannot occur in the fine corner: it is too wide for a fine
normalizer and too short for a uniform fine child. The source row exponent is zero. -/
theorem wide_source_row_count {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    (hD₂ : 2 ≤ D.card) (hY₂ : 2 ≤ Y.card) (hdis : CornerGluing.HasDiscreteInterior D)
    (hV : Plan.IsRibbon V)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hE : cellSchur ω.E = cellSchur (η.compose V))
    (hwide : η.period.toNat ≤ ω.width) :
    (D.image Prod.fst).card = (CornerGluing.diagramInterior D).card + 1 := by
  let W := toCornerMark ω
  let U := toCornerMark η
  let hW := toCornerMark_isLegal hω
  let hU := toCornerMark_isLegal hη
  let F := W.normalA hW
  have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hw : 0 < W.width := by change 0 < ω.width; omega
  obtain ⟨hF, hFs⟩ := hW.normalA_irreducible_span hw
  have hthreshold : U.period ≤ (SkewCornerDescent.Matrix.polynomialSpan F : ℤ) := by
    change η.period ≤ _
    rw [hFs, ← Int.toNat_of_nonneg hη.period_pos.le]
    exact_mod_cast hwide
  have hD' : CornerGluing.IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hY' : CornerGluing.IsConnectedSkew (η.compose Y) := hη.isConnectedSkew_compose hY
  have he : CornerGluing.cellSchur (ω.compose D) hD'.1 =
      CornerGluing.cellSchur (η.compose Y) hY'.1 := by
    rwa [cornerCellSchur_eq, cornerCellSchur_eq]
  have hcorner := CornerGluing.interiorSchur_eq_of_cellSchur_eq hD' hY' he
  have hnot : ¬ F ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior (U.compose Y))
      (hU.connected_compose hY).1.interior := by
    intro hd
    obtain ⟨Z, hZ⟩ := hU.highSpan_factor_is_child hY hY₂ hF hthreshold hd
    have hZc : IsConnectedSkew Z.1 :=
      CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hY.1) Z.2
    have hZm := hcomp Z.1 Z.2
    have hZs : cellSchur (η.compose Z.1) = cellSchur ω.E :=
      (SkewGluing.olsonHarrisComposition η hη Z.1 V hZc hV.1 hZm.2).trans hE.symm
    have hh : Associated F (cellSchur ω.E) := by
      rw [cornerCellSchur_eq, toCornerMark_compose] at hZ
      exact hZ.trans (hZs ▸ Associated.refl _)
    have hspan := CornerGluing.MarkedInner.polynomialSpan_eq_of_associated
      (irreducible_cellSchur_connected hω.1.1).ne_zero hh
    have hEspan : SkewCornerDescent.Matrix.polynomialSpan (cellSchur ω.E) = span ω.E := by
      have h := CornerGluing.polynomialSpan_cellSchur hω.1.1
      change SkewCornerDescent.Matrix.polynomialSpan (cellSchur ω.E) =
        CornerGluing.span ω.E
      simpa only [cornerCellSchur_eq] using h
    rw [hFs, hEspan] at hspan
    change ω.width = span ω.E at hspan
    have hs := hω.1.span_eq
    have hp := hω.period_pos
    omega
  have hnot' : ¬ F ∣ CornerGluing.cellSchur (CornerGluing.diagramInterior (W.compose D))
      (hW.connected_compose hD).1.interior := by
    intro hd
    apply hnot
    simpa only [W, U, toCornerMark_compose, hcorner] using hd
  let e := (D.image Prod.fst).card - 1 - ((CornerGluing.diagramInterior D).image Prod.fst).card
  have he0 : e = 0 := by
    by_contra hn
    apply hnot'
    rw [hW.corner_transport hD hD₂, CornerGluing.MarkedInner.transportScalar]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self F hn) _) _) _) _
  have hle := (CornerGluing.MarkedInner.IsLegal.corner_transport_exponents hD hD₂).1
  have hr := (discrete_interior_counts hD hdis).1
  omega

private theorem normalized_discrete {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d)
    (hd : CornerGluing.HasDiscreteInterior D) :
    CornerGluing.HasDiscreteInterior P.profile.cells := by
  intro C hC
  have hmem : CornerGluing.translate P.translation C ∈
      CornerGluing.edgeComponents (CornerGluing.diagramInterior D) := by
    have hD : D = CornerGluing.translate P.translation P.profile.cells := P.diagram_eq
    have he := congrArg CornerGluing.diagramInterior hD
    rw [he, CornerGluing.interior_translate, CornerGluing.edgeComponents_translate]
    exact mem_image_of_mem _ hC
  have he := hd (CornerGluing.translate P.translation C) hmem
  change #(C.image (· + P.translation)) = 1 at he
  rwa [Finset.card_image_of_injective _ (add_left_injective P.translation)] at he

private theorem discrete_eq_of_same_col {D : Diagram} (hD : CornerGluing.IsSkew D)
    (hd : CornerGluing.HasDiscreteInterior D) {x y : ℤ × ℤ}
    (hx : x ∈ CornerGluing.diagramInterior D) (hy : y ∈ CornerGluing.diagramInterior D)
    (hcol : x.2 = y.2) : x = y := by
  let I := CornerGluing.diagramInterior D
  have hx' : x ∈ (CornerGluing.edgeComponents I).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]; exact hx
  have hy' : y ∈ (CornerGluing.edgeComponents I).biUnion id := by
    rw [CornerGluing.biUnion_edgeComponents]; exact hy
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx'
  obtain ⟨B, hB, hyB⟩ := mem_biUnion.mp hy'
  have hAB := CornerGluing.component_eq_of_col hD.interior hA hB hxA hyB hcol
  subst B
  obtain ⟨z, rfl⟩ := card_eq_one.mp (hd A hA)
  exact (mem_singleton.mp hxA).trans (mem_singleton.mp hyB).symm

private theorem strip_empty_of_one_gaps {D : Diagram} {d : ℕ} (P : ProbeOutsideBoard D d)
    (hd : CornerGluing.HasDiscreteInterior D) (hg : ∀ j, P.profile.g j = 1) :
    stripCuts P = ∅ := by
  let A := P.profile
  have hd' := normalized_discrete P hd
  have hthree (j : Fin P.rows) (k : Fin P.rows) (hjk : (k : ℕ) = (j : ℕ) + 1) :
      3 ≤ A.r j.succ := by
    have hk : k.castSucc = j.succ := Fin.ext hjk
    have h₁ := A.xi_succ_sub_zeta_castSucc j
    have h₂ := A.xi_succ_sub_zeta_castSucc k
    have h₃ := A.xi_sub_zeta j.succ
    have h₄ := A.g_lt_succ j
    have hj : A.g j = 1 := hg j
    have hk' : A.g k = 1 := hg k
    rw [hj] at h₁ h₄
    rw [hk', hk] at h₂
    by_contra ht
    have hr : A.r j.succ = 2 := by omega
    let x : ℤ × ℤ := ((j : ℤ), A.zeta j.castSucc + j)
    let y : ℤ × ℤ := ((k : ℤ), A.zeta k.castSucc + k)
    have hx : x ∈ CornerGluing.diagramInterior A.cells := by
      rw [A.mem_interior_cells]
      exact ⟨j, rfl, le_rfl, by omega⟩
    have hy : y ∈ CornerGluing.diagramInterior A.cells := by
      rw [A.mem_interior_cells]
      refine ⟨k, rfl, le_rfl, ?_⟩
      rw [hk]
      omega
    have hcol : x.2 = y.2 := by dsimp [x, y]; rw [hk]; omega
    have he := congrArg Prod.fst (discrete_eq_of_same_col A.isSkew_cells hd' hx hy hcol)
    dsimp [x, y] at he
    omega
  have hdis : OutsideDeterminant.xiSet A ∩ OutsideDeterminant.zetaSet A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_image.mp (mem_inter.mp hz).1
    obtain ⟨j, _, hj⟩ := mem_image.mp (mem_inter.mp hz).2
    have he : A.xi i = A.zeta j := hi.trans hj.symm
    by_cases hij : (i : ℕ) ≤ j
    · have hl := A.xi_strictAnti.antitone (Fin.le_iff_val_le_val.mpr hij)
      have hs := A.xi_sub_zeta j
      have hp := A.r_pos j
      omega
    have hjb : (j : ℕ) < P.rows := by have := i.isLt; omega
    let u : Fin P.rows := ⟨j, hjb⟩
    have hu : u.castSucc = j := Fin.ext rfl
    have h₁ := A.xi_succ_sub_zeta_castSucc u
    rw [show A.g u = 1 from hg u, hu] at h₁
    by_cases hu' : (i : ℕ) = (j : ℕ) + 1
    · have hi' : u.succ = i := Fin.ext hu'.symm
      rw [hi'] at h₁
      omega
    let v : Fin P.rows := ⟨(j : ℕ) + 1, by have := i.isLt; omega⟩
    have hv : v.castSucc = u.succ := Fin.ext rfl
    have h₂ := A.xi_succ_sub_zeta_castSucc v
    rw [show A.g v = 1 from hg v, hv] at h₂
    have h₃ := A.xi_sub_zeta u.succ
    have h₄ := hthree u v rfl
    have hvi : v.succ ≤ i := Fin.le_iff_val_le_val.mpr (by simp [v]; omega)
    have h₅ := A.xi_strictAnti.antitone hvi
    omega
  change (OutsideDeterminant.xiSet A ∩ OutsideDeterminant.zetaSet A).image Int.toNat = ∅
  simp [hdis]

/-- The two normalized-integrality conclusions needed by `ordinaryProbe_realize_pair`.
The source and fine rays enter with their signed identity and their short quotients, not as
already normalized integral polynomials. -/
theorem ordinary_probe_normalized_integrality {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary) (hV : Plan.IsRibbon V)
    (hd : CornerGluing.HasDiscreteInterior D)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hE : cellSchur ω.E = cellSchur (η.compose V))
    {a b : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    (hcop : IsCoprime (a : ℤ) b) (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid B P)
    (hBm : B.m = 1) (hBa : B.a = b)
    (hg : ∀ i : Fin B.t, P.entry i.succ i.castSucc = X 1)
    {R T ε : Lambda} (hε : IsSign ε)
    {i j : ℕ+} (hi : (i : ℕ) = b + 1) (hj : (j : ℕ) = a + span V)
    (hR : IsWeightedHomogeneous degWeight R (i : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hcR : R.coeff (Finsupp.single i 1) ≠ 0)
    (hQuot : ordinaryProbeSectionOp ω B.shift (cellSchur D) = X 1 ^ B.t * R)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    IntegralPolynomial ((R.coeff (Finsupp.single i 1))⁻¹ • R) ∧
    IntegralPolynomial ((T.coeff (Finsupp.single j 1))⁻¹ • T) := by
  have hωl : ω.IsLegal := hω.2.2.2
  have hηl : η.IsLegal := hη.2.2.2
  by_cases hw : ω.width < η.period.toNat
  · exact narrow_top_normalized_integral hωl hηl hoω hoη hV hE ha hb hcop hℓ
      hw hε hi hj hR hT hcR hId
  · have hr := wide_source_row_count hωl hηl hω.1 hη.1 hω.2.1 hη.2.1 hd hV
      hcomp hPar hE (le_of_not_gt hw)
    have hGap := P.profile.gaps_eq_one_of_discrete_row_count P.translation P.diagram_eq hd hr
    have hcuts := strip_empty_of_one_gaps P hd hGap
    have hRow := source_row_quotient_of_empty_strip B P hH hG hBm hg hcuts ω hQuot
      (i := i) (by rw [hBa, hi])
    exact wide_top_normalized_integral hωl hηl hoω hoη hV hE hℓ
      hε hi hj hR hT hcR hRow hId

/-- The signed high identity for the positive ordinary derivative. It uses the same corner
elimination as `prop:exact-high-identity`, with the positive operator on the original parent. -/
theorem ordinary_probe_signed_high_identity {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hV : Plan.IsRibbon V) (hE : cellSchur ω.E = cellSchur (η.compose V))
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    {a b K t : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : 2 ≤ K) (ht : 0 < t)
    (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hDt : (CornerGluing.diagramInterior D).card = t)
    (hYt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t)
    (hND : span D = 1 + b * K) (hNY : span Y = span V + a * K)
    {R T : Lambda}
    (hR : ordinaryProbeSectionOp ω (b * (K - 1)) (cellSchur D) = X 1 ^ t * R)
    (hT : ordinaryProbeSectionOp η (a * (K - 1)) (cellSchur Y) = cellSchur V ^ t * T) :
    ∃ ε : Lambda, IsSign ε ∧ ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hωl : ω.IsLegal := hω.2.2.2
  have hηl : η.IsLegal := hη.2.2.2
  obtain ⟨hL, hΦV⟩ := span_and_inherited_pullback hωl hηl hV hE
  have hm : 0 < span V := Finset.card_pos.mpr (hV.1.2.1.image content)
  have hEpos : 0 < span ω.E := Finset.card_pos.mpr (hωl.1.1.2.1.image content)
  let I : ℕ+ := ⟨span V, hm⟩
  let J : ℕ+ := ⟨span ω.E, hEpos⟩
  have hJ : (J : ℤ) = (I : ℤ) * η.period + η.width := by
    rw [← Int.toNat_of_nonneg hηl.period_pos.le]
    exact_mod_cast hL
  obtain ⟨s₁, h₁, hS⟩ := source_corner_identity hωl hω.1 hdis hDt ht
  obtain ⟨s₂, h₂, hY⟩ := candidate_corner_identity hηl hη.1 hη.2.1 hV hcomp hYt
  obtain ⟨s₃, s₄, h₃, h₄, hVt⟩ :=
    ribbon_top_relation hηl hV hωl.1.1 I J rfl hJ rfl hΦV
  have hYwt : span Y - 1 = (span V - 1) + a * (K' + 1) := by omega
  have hconD : CornerGluing.IsConnectedSkew (ω.compose D) :=
    hωl.isConnectedSkew_compose hω.1
  have hconY : CornerGluing.IsConnectedSkew (η.compose Y) :=
    hηl.isConnectedSkew_compose hη.1
  have hparents := CornerGluing.interiorSchur_eq_of_cellSchur_eq hconD hconY
    (by simpa only [cornerCellSchur_eq] using hPar)
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hparents
  rw [hND, Nat.add_sub_cancel_left] at hS
  rw [hYwt, ← hE, ← hparents] at hY
  simp only [Nat.add_sub_cancel] at hR hT
  let Z := parentShift (b * K' * ω.period.toNat) (cellSchur (ω.compose D))
  have hkb : 0 < b * K' := Nat.mul_pos hb (by omega)
  have hka : 0 < a * K' := Nat.mul_pos ha (by omega)
  have hEq : a * K' * η.period.toNat = b * K' * ω.period.toNat := by
    rw [mul_right_comm a, mul_right_comm b, ← hℓ]
  have hZω : fullNormalizer ω D * Z =
      ooChi ω ^ (b * K') * (cellSchur ω.E ^ t * compositionMap ω R) := by
    have he := ordinary_parentShift_eq hωl hoω hω.1 hkb
    rw [hR, map_mul, map_pow, compositionMap_X_one] at he
    exact he
  have hZη : fullNormalizer η Y * Z =
      ooChi η ^ (a * K') * ((fullNormalizer η V * cellSchur ω.E) ^ t * compositionMap η T) := by
    have he := ordinary_parentShift_eq hηl hoη hη.1 hka
    rw [hEq, ← hPar, hT, map_mul, map_pow, hΦV] at he
    exact he
  have hωχ := weightedCov_ordinary hωl hoω
  have hηχ := weightedCov_ordinary hηl hoη
  obtain ⟨sω, hsω, hχw⟩ := hωχ.1
  obtain ⟨sη, hsη, hχη⟩ := hηχ.1
  exact high_identity_algebra (K' := K') (m1 := span V - 1)
    h₁ h₂ h₃ h₄ hsω hsη
    (SkewMarkedFactor.fullNormalizer_ne_zero hωl D)
    (SkewMarkedFactor.fullNormalizer_ne_zero hηl V) (hηχ.ne_zero hηl)
    (Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hωl.1.1.1))
    (irreducible_cellSchur_connected hωl.1.1).ne_zero
    hS hY hVt hχw hχη hZω hZη

end SkewPeriodComparison.ProbeNormalizedIntegrality
