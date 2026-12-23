-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeCompositeFinish.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeCompositeFinish.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeCompositeFinish.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ProbeHighRayRealization
import SkewRibbonPeriod.Aligned.AlignedClosing

/-!
# Closing the ordinary probe construction

For `thm:ordinary-probes`, the signed high identity matches the actual composite Schur primes.
The source prime divides the original high derivative, giving the strict area bound.
-/

noncomputable section

namespace SkewPeriodComparison.ProbeCompositeFinish

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod

/-- The positive ordinary operator on the parent before any normalization. -/
def parentShift (L : ℕ) : Derivation ℚ Lambda Lambda := mixedOp 2 1 L

private lemma parentShift_apply (L : ℕ) (P : Lambda) :
    parentShift L P = 2 * wDeriv L P + pDeriv L P := by
  rw [parentShift, mixedOp_apply]
  simp [show (C 2 : Lambda) = 2 from rfl]

/-- The original parent derivative, with only the complete source normalizer cleared. -/
theorem ordinary_parentShift_eq {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 0 < s) :
    fullNormalizer ω D * parentShift (s * ω.period.toNat) (cellSchur (ω.compose D)) =
      ooChi ω ^ s * compositionMap ω (ordinaryProbeSectionOp ω s (cellSchur D)) := by
  have hw := vKilled_fullNormalizer hω D s hs
  have hp : pDeriv (s * ω.period.toNat) (fullNormalizer ω D) = 0 := by
    unfold fullNormalizer
    exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _)
      (normalization_killed hω.readoutLegal D hs)
  have hHall := oo_hall_covariance hω ho hs (cellSchur D)
  rw [ooSigma_eq_C] at hHall
  have hpull := two_wDeriv_add_pDeriv (compositionMap ω) (ooChi ω)
    (gaugeSigma ω : ℚ) (ω.period : ℚ) (ordTheta ω : ℚ) ω.period.toNat s (cellSchur D)
    hHall (oo_weighted_covariance hω ho hs (cellSchur D))
  have hscalar : 2 * (ω.period : ℚ) = ((2 * ω.period : ℤ) : ℚ) := by push_cast; ring
  have hphase : 2 * (ordTheta ω : ℚ) + (gaugeSigma ω : ℚ) =
      (ordinaryProbePhase ω : ℚ) := by
    simp only [ordinaryProbePhase, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [hscalar, hphase, ← ordinaryProbeSectionOp, compositionMap_cellSchur hω hD,
    Derivation.leibniz, Derivation.leibniz, hw, hp] at hpull
  simp only [smul_eq_mul, mul_zero, add_zero] at hpull
  rw [parentShift_apply]
  linear_combination hpull

private lemma not_dvd_of_below {F G : Lambda} {j : ℕ+} (hF : F.degreeOf j = 1)
    (hG : IsBelow (j : ℕ) G) (hG0 : G ≠ 0) : ¬ F ∣ G := by
  have hF0 : F ≠ 0 := fun h => by simp [h] at hF
  intro h
  obtain ⟨U, hU⟩ := h
  have hU0 : U ≠ 0 := fun hu => hG0 (by simp [hU, hu])
  have hdeg := degreeOf_zero_of_supported hG (k := j) (lt_irrefl (j : ℕ))
  rw [hU, degreeOf_mul_eq hF0 hU0, hF] at hdeg
  omega

private lemma below_mono {n k : ℕ} {F : Lambda} (h : n ≤ k) (hF : IsBelow n F) : IsBelow k F :=
  supported_mono (fun _ (hi : _ < n) => hi.trans_le h) hF

private lemma compositionMap_smul (ω : MarkedInner) (c : ℚ) (P : Lambda) :
    compositionMap ω (c • P) = C c * compositionMap ω P := by
  rw [map_smul, MvPolynomial.smul_eq_C_mul]

private lemma eq_cellSchur_of_dvd {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hd : cellSchur X ∣ cellSchur Y) : cellSchur X = cellSchur Y := by
  obtain ⟨v, hv⟩ := (irreducible_cellSchur_connected hX).associated_of_dvd
    (irreducible_cellSchur_connected hY) hd
  obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  apply eq_of_scaled_cellSchur hX.1 hY.1 hc.ne_zero one_ne_zero
  rw [one_smul, ← hv, he, MvPolynomial.smul_eq_C_mul, mul_comm]

private lemma weight_le_of_dvd {F G : Lambda} {a b : ℕ}
    (hF : IsWeightedHomogeneous degWeight F a) (hG : IsWeightedHomogeneous degWeight G b)
    (hG0 : G ≠ 0) (hd : F ∣ G) : a ≤ b := by
  classical
  obtain ⟨H, rfl⟩ := hd
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hG0 (support_eq_empty.mp h))
  have hmem := MvPolynomial.support_mul F H hm
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hmem
  have hf := hF (mem_support_iff.mp hx)
  have hg := hG (mem_support_iff.mp hm)
  rw [← hxy, map_add, hf] at hg
  omega

private lemma span_compose_nat {ω : MarkedInner} (hω : ω.IsLegal) {J : Diagram}
    (hJ : IsConnectedSkew J) : span (ω.compose J) = span J * ω.period.toNat + ω.width := by
  have h := MarkedInner.span_compose hJ hω
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
  exact_mod_cast h

private lemma inner_span_nat {ω : MarkedInner} (hω : ω.IsLegal) :
    span ω.E = ω.period.toNat + ω.width := by
  have h := hω.1.span_eq
  rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
  exact_mod_cast h

/-- Equality of the two actual probes follows from the signed high identity and the
computed common span. All remaining factors are below the composite's top generator. -/
theorem composite_schur_eq_of_signed_high {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    {J B V : Diagram} (hJ : Plan.IsRibbon J) (hB : Plan.IsRibbon B) (hV : Plan.IsRibbon V)
    {a b : ℕ} (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hJsize : J.card = b + 1) (hBsize : B.card = a + span V)
    (hE : cellSchur ω.E = cellSchur (η.compose V))
    {R T ε : Lambda} (hε : IsSign ε) {cR cT : ℚ} (hcR : cR ≠ 0) (hcT : cT ≠ 0)
    (hR : R = cR • cellSchur J) (hT : T = cT • cellSchur B)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    cellSchur (ω.compose J) = cellSchur (η.compose B) ∧
      span (ω.compose J) = b * ω.period.toNat + span ω.E ∧
      span (η.compose B) = b * ω.period.toNat + span ω.E := by
  let N := b * ω.period.toNat + span ω.E
  have hJc := hω.isConnectedSkew_compose hJ.1
  have hBc := hη.isConnectedSkew_compose hB.1
  have hN1 : span (ω.compose J) = N := by
    unfold N
    rw [span_compose_nat hω hJ.1, ← hJ.2, hJsize, Nat.add_mul, one_mul, inner_span_nat hω,
      Nat.add_assoc]
  have hLη : span ω.E = span V * η.period.toNat + η.width :=
    (span_eq_of_cellSchur_eq hω.1.1 (hη.isConnectedSkew_compose hV.1) hE).trans
      (span_compose_nat hη hV.1)
  have hN2 : span (η.compose B) = N := by
    rw [span_compose_nat hη hB.1, ← hB.2, hBsize, Nat.add_mul, ← hℓ]
    unfold N
    omega
  have hωN : ω.period.toNat ≤ N := by have := inner_span_nat hω; unfold N; omega
  have hηN : η.period.toNat ≤ N := by
    have hm : 1 ≤ span V := Finset.card_pos.mpr (hV.1.2.1.image content)
    have h := Nat.mul_le_mul_right η.period.toNat hm
    simp only [one_mul] at h
    unfold N
    omega
  have hN : 0 < N := by have := hω.period_pos; omega
  let j : ℕ+ := ⟨N, hN⟩
  let P := cellSchur (ω.compose J)
  let H := cellSchur (η.compose B)
  let A := ooChi ω ^ b * C cT * fullNormalizer η B
  let D := ε * fullNormalizer η V * ooChi η ^ a * C cR * fullNormalizer ω J
  have hId' : A * H = D * P := by
    rw [hR, hT, compositionMap_smul, compositionMap_smul,
      compositionMap_cellSchur hω hJ.1, compositionMap_cellSchur hη hB.1] at hId
    dsimp [A, D, P, H]
    linear_combination hId
  have hA : IsBelow N A := by
    have h1 := below_mono hωN ((weightedCov_ordinary hω hoω).mem_supported hω)
    have h2 := below_mono hηN (fullNormalizer_mem_supported hη B)
    have hc : IsBelow N (C cT) := by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) hc) h2
  have hA0 : A ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _
    ((weightedCov_ordinary hω hoω).ne_zero hω)) (C_ne_zero.mpr hcT))
    (SkewRibbonPeriod.fullNormalizer_ne_zero hη B)
  have hPdeg : P.degreeOf j = 1 := degreeOf_cellSchur_span hJc j hN1.symm
  have hPrime : Prime P := (irreducible_cellSchur_connected hJc).prime
  have hdvd : P ∣ H := by
    apply (hPrime.dvd_or_dvd (show P ∣ A * H by rw [hId']; exact dvd_mul_left _ _)).resolve_left
    exact not_dvd_of_below hPdeg hA hA0
  exact ⟨eq_cellSchur_of_dvd hJc hBc hdvd, hN1, hN2⟩

/-- The source probe divides the original derivative, not merely its product with the
complete normalizer. The nonzero high quotient also proves that derivative is nonzero. -/
theorem source_probe_dvd_parentShift {ω : MarkedInner} (hω : ω.IsLegal) (hoω : ω.IsOrdinary)
    {D J : Diagram} (hD : IsConnectedSkew D) (hJ : Plan.IsRibbon J)
    {s b t : ℕ} (hs : 0 < s) (hJsize : J.card = b + 1)
    {R : Lambda} {cR : ℚ} (hcR : cR ≠ 0) (hR : R = cR • cellSchur J)
    (hQuot : ordinaryProbeSectionOp ω s (cellSchur D) = X 1 ^ t * R) :
    cellSchur (ω.compose J) ∣ parentShift (s * ω.period.toNat) (cellSchur (ω.compose D)) ∧
      parentShift (s * ω.period.toNat) (cellSchur (ω.compose D)) ≠ 0 := by
  let F := cellSchur (ω.compose J)
  let A := fullNormalizer ω D
  let P := parentShift (s * ω.period.toNat) (cellSchur (ω.compose D))
  let H := ooChi ω ^ s * cellSchur ω.E ^ t * C cR * fullNormalizer ω J
  have hJc := hω.isConnectedSkew_compose hJ.1
  have hF : Prime F := (irreducible_cellSchur_connected hJc).prime
  have hId : A * P = H * F := by
    have h := ordinary_parentShift_eq hω hoω hD hs
    rw [hQuot, hR, map_mul, map_pow, compositionMap_X_one,
      compositionMap_smul, compositionMap_cellSchur hω hJ.1] at h
    dsimp [A, P, H, F]
    linear_combination h
  have hA0 : A ≠ 0 := SkewRibbonPeriod.fullNormalizer_ne_zero hω D
  have hH0 : H ≠ 0 := by
    have hχ := (weightedCov_ordinary hω hoω).ne_zero hω
    have hE := (irreducible_cellSchur_connected hω.1.1).ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hχ) (pow_ne_zero _ hE))
      (C_ne_zero.mpr hcR)) (SkewRibbonPeriod.fullNormalizer_ne_zero hω J)
  have hP0 : P ≠ 0 := fun hz => (mul_ne_zero hH0 hF.ne_zero) (by simpa [hz] using hId.symm)
  have hsp : span (ω.compose J) = b * ω.period.toNat + span ω.E := by
    rw [span_compose_nat hω hJ.1, ← hJ.2, hJsize, Nat.add_mul, one_mul, inner_span_nat hω,
      Nat.add_assoc]
  let N := span (ω.compose J)
  have hpN : ω.period.toNat ≤ N := by
    dsimp [N]
    rw [hsp, inner_span_nat hω]
    omega
  have hN : 0 < N := by have := hω.period_pos; omega
  let j : ℕ+ := ⟨N, hN⟩
  have hdeg : F.degreeOf j = 1 := degreeOf_cellSchur_span hJc j rfl
  have hA' : IsBelow N A := below_mono hpN (fullNormalizer_mem_supported hω D)
  have hdvd := hF.dvd_or_dvd (show F ∣ A * P by rw [hId]; exact dvd_mul_left _ _)
  exact ⟨hdvd.resolve_left (not_dvd_of_below hdeg hA' hA0), hP0⟩

/-- The final construction in `thm:ordinary-probes`: actual proper connected probes, equality
of their Schur functions and areas, and the bound from the original positive parent derivative.
The signed identity and the source short quotient are upstream inputs. -/
theorem ordinary_probe_composite_finish {ω η : MarkedInner} {D Y J B V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hoω : ω.IsOrdinary) (hoη : η.IsOrdinary)
    (hJ : Plan.IsRibbon J) (hB : Plan.IsRibbon B) (hV : Plan.IsRibbon V)
    {a b K t : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (hK : 2 ≤ K)
    (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hJsize : J.card = b + 1) (hBsize : B.card = a + span V)
    (hE : cellSchur ω.E = cellSchur (η.compose V))
    {R T ε : Lambda} (hε : IsSign ε) {cR cT : ℚ} (hcR : cR ≠ 0) (hcT : cT ≠ 0)
    (hR : R = cR • cellSchur J) (hT : T = cT • cellSchur B)
    (hQuot : ordinaryProbeSectionOp ω (b * (K - 1)) (cellSchur D) = X 1 ^ t * R)
    (hId : ooChi ω ^ b * compositionMap η T =
      ε * fullNormalizer η V * ooChi η ^ a * compositionMap ω R) :
    let ℓ := b * ω.period.toNat
    let n := (ω.compose D).card
    (Chart.mk J ω).IsProperLegal ∧ (Chart.mk B η).IsProperLegal ∧
    IsConnectedSkew (ω.compose J) ∧ IsConnectedSkew (η.compose B) ∧
    span (ω.compose J) = ℓ + span ω.E ∧ span (η.compose B) = ℓ + span ω.E ∧
    cellSchur (ω.compose J) = cellSchur (η.compose B) ∧
    (ω.compose J).card = (η.compose B).card ∧
    cellSchur (ω.compose J) ∣ parentShift (ℓ * (K - 1)) (cellSchur (ω.compose D)) ∧
    parentShift (ℓ * (K - 1)) (cellSchur (ω.compose D)) ≠ 0 ∧
    (ω.compose J).card ≤ n - ℓ * (K - 1) ∧ n - ℓ * (K - 1) < n := by
  let ℓ := b * ω.period.toNat
  let n := (ω.compose D).card
  let k := ℓ * (K - 1)
  let P := cellSchur (ω.compose D)
  have hωl : ω.IsLegal := hω.2.2.2
  have hηl : η.IsLegal := hη.2.2.2
  have hJc : IsConnectedSkew (ω.compose J) := hωl.isConnectedSkew_compose hJ.1
  have hBc : IsConnectedSkew (η.compose B) := hηl.isConnectedSkew_compose hB.1
  have hDc : IsConnectedSkew (ω.compose D) := hωl.isConnectedSkew_compose hω.1
  have hm : 0 < span V := Finset.card_pos.mpr (hV.1.2.1.image content)
  have hJlegal : (Chart.mk J ω).IsProperLegal :=
    ⟨hJ.1, (show 2 ≤ J.card by omega), hω.2.2.1, hωl⟩
  have hBlegal : (Chart.mk B η).IsProperLegal :=
    ⟨hB.1, (show 2 ≤ B.card by omega), hη.2.2.1, hηl⟩
  obtain ⟨hEq, hspJ, hspB⟩ :=
    composite_schur_eq_of_signed_high hωl hηl hoω hoη hJ hB hV hℓ
      hJsize hBsize hE hε hcR hcT hR hT hId
  have hsize : (ω.compose J).card = (η.compose B).card :=
    SkewGluing.card_eq_of_cellSchur_eq hBc hJc.1 hEq
  have hs : 0 < b * (K - 1) := Nat.mul_pos (by omega) (by omega)
  have hshift : b * (K - 1) * ω.period.toNat = k := by
    unfold k ℓ
    ring
  obtain ⟨hdvd, hNZ⟩ := source_probe_dvd_parentShift hωl hoω hω.1 hJ
    hs hJsize hcR hR hQuot
  rw [hshift] at hdvd hNZ
  have hp : 0 < ω.period.toNat := by have := hωl.period_pos; omega
  have hk : 0 < k := hshift ▸ Nat.mul_pos hs hp
  have hP := isWeightedHomogeneous_cellSchur hDc.1
  have hW := mixedOp_homogeneous 2 1 hk hP
  have hW₀ : IsWeightedHomogeneous degWeight (parentShift k P) (n - k) := hW.1
  have hh := isWeightedHomogeneous_cellSchur hJc.1
  have hle := weight_le_of_dvd hh hW₀ hNZ hdvd
  have hn : 0 < n := Finset.card_pos.mpr hDc.2.1
  have hlt : n - k < n := Nat.sub_lt hn hk
  exact ⟨hJlegal, hBlegal, hJc, hBc, hspJ, hspB, hEq, hsize, hdvd, hNZ, hle, hlt⟩

end SkewPeriodComparison.ProbeCompositeFinish
