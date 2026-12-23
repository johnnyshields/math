-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedResidueReduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedResidueReduction.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedResidueReduction.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryWideResidue

/-!
# Mixed heterogeneous residue reduction

The two width regimes of `thm:heterogeneous-reduction`, from the original mixed short
quotients and the signed identity of `lem:mixed-raw-high`.
-/

noncomputable section

namespace SkewPeriodComparison.MixedResidueReduction

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open ProbeResidueReduction
open OrdinaryWideResidue
open OutsideHighRay ProbeHighRayRealization

private theorem mixedChi_low {ω : MarkedInner} (hω : ω.IsLegal)
    (hmω : ω.case.IsMixed) {s t : ℤ} (hφ : ω.dForm.IsPhases s t) :
    IsBelow ω.period.toNat (mixedChi ω) :=
  (weightedCov_mixed hω hmω hφ).mem_supported hω

private theorem mixedChi_nz {ω : MarkedInner} (hω : ω.IsLegal)
    (hmω : ω.case.IsMixed) {s t : ℤ} (hφ : ω.dForm.IsPhases s t) :
    mixedChi ω ≠ 0 := (weightedCov_mixed hω hmω hφ).ne_zero hω

private theorem source_mark_low {ω η : MarkedInner} (hω : ω.IsLegal)
    (hw : ω.width < η.period.toNat) :
    IsBelow η.period.toNat (normalizerRow ω) ∧ IsBelow η.period.toNat (normalizerColumn ω) := by
  have hs := (toCornerMark_isLegal hω).normal_mark_spans
  rw [toCornerMark_width] at hs
  constructor
  · apply isBelow_of_polynomialSpan_lt
    rw [normalizerRow_eq hω]
    exact (Int.ofNat_le.mp hs.1).trans_lt hw
  · apply isBelow_of_polynomialSpan_lt
    rw [normalizerColumn_eq hω]
    exact (Int.ofNat_le.mp hs.2).trans_lt hw

private theorem multiply_low_ratio {q : ℕ} {A B X Y : Lambda}
    (h : LowRatio q A B) (h' : LowRatio q X Y) : LowRatio q (A * X) (B * Y) := by
  obtain ⟨L, M, hL, hM, hL0, hM0, h⟩ := h
  obtain ⟨L', M', hL', hM', hL'0, hM'0, h'⟩ := h'
  refine ⟨L * L', M * M', hL.mul hL', hM.mul hM', mul_ne_zero hL0 hL'0,
    mul_ne_zero hM0 hM'0, ?_⟩
  calc
    _ = (L * A) * (L' * X) := by ring
    _ = (M * B) * (M' * Y) := by rw [h, h']
    _ = _ := by ring

private theorem low_ratio_pow {q : ℕ} {X Y : Lambda} (h : LowRatio q X Y) (n : ℕ) :
    LowRatio q (X ^ n) (Y ^ n) := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  exact ⟨A ^ n, B ^ n, hA.pow n, hB.pow n, pow_ne_zero n hA0, pow_ne_zero n hB0,
    by rw [← mul_pow, ← mul_pow, he]⟩

private theorem low_ratio_trans {q : ℕ} {X Y Z : Lambda}
    (h : LowRatio q X Y) (h' : LowRatio q Y Z) : LowRatio q X Z := by
  obtain ⟨A, B, hA, hB, hA0, hB0, he⟩ := h
  obtain ⟨A', B', hA', hB', hA'0, hB'0, he'⟩ := h'
  refine ⟨A' * A, B * B', hA'.mul hA, hB.mul hB', mul_ne_zero hA'0 hA0,
    mul_ne_zero hB0 hB'0, ?_⟩
  calc
    _ = A' * (A * X) := by ring
    _ = B * (A' * Y) := by rw [he]; ring
    _ = _ := by rw [he']; ring

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)

/-- The exact fraction-free form of `eq:mixed-raw-high`; its factors are the complete
signed normalizers of the three supplied outers and the original multipliers. -/
def MixedShortIdentity (ω η : MarkedInner) (D C V : Diagram) (s r t : ℕ) (R T : Lambda) : Prop :=
  (fullNormalizer ω D * mixedChi η ^ r * fullNormalizer η V ^ t) * compositionMap η T =
    (fullNormalizer η C * mixedChi ω ^ s) * compositionMap ω R

private theorem weighted_parent {ω : MarkedInner} (hω : ω.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov ω χ ρ)
    {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 1 ≤ s) :
    fullNormalizer ω D * wDeriv (s * ω.period.toNat) (cellSchur (ω.compose D)) =
      χ ^ s * compositionMap ω (mixedOp (ω.period : ℚ) ρ s (cellSchur D)) := by
  have h := hCov.2 s hs (cellSchur D)
  rw [compositionMap_cellSchur hω hD, Derivation.leibniz, vKilled_fullNormalizer hω D s hs] at h
  simpa only [smul_eq_mul, mul_zero, add_zero] using h

/-- Given both original quotient equations on the same parent shift, the exact signed
identity follows by covariance and cancellation of the common inner power. -/
theorem mixed_short_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed) {sω tω sη tη : ℤ}
    (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) {s r t : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hclock : s * ω.period.toNat = r * η.period.toNat)
    {R T : Lambda}
    (hR : mixedOp (ω.period : ℚ) ((sω - tω : ℤ) : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hT : mixedOp (η.period : ℚ) ((sη - tη : ℤ) : ℚ) r (cellSchur C) = cellSchur V ^ t * T) :
    MixedShortIdentity ω η D C V s r t R T := by
  let F := cellSchur ω.E
  let H := wDeriv (s * ω.period.toNat) (cellSchur (ω.compose D))
  have h₁ : fullNormalizer ω D * H = mixedChi ω ^ s * (F ^ t * compositionMap ω R) := by
    dsimp only [H, F]
    rw [weighted_parent hω (weightedCov_mixed hω hmω hφω) hD hs, hR, map_mul, map_pow,
      compositionMap_X_one]
  have h₂ : fullNormalizer η C * H =
      mixedChi η ^ r * ((fullNormalizer η V * F) ^ t * compositionMap η T) := by
    dsimp only [H, F]
    rw [hclock, hPar, weighted_parent hη (weightedCov_mixed hη hmη hφη) hC hr, hT, map_mul, map_pow,
      compositionMap_cellSchur hη hV, hinner]
  unfold MixedShortIdentity
  apply mul_right_cancel₀ (pow_ne_zero t (irreducible_cellSchur_connected hω.1.1).ne_zero)
  rw [mul_pow] at h₂
  calc
    _ = fullNormalizer ω D * (fullNormalizer η C * H) := by rw [h₂]; ring
    _ = fullNormalizer η C * (fullNormalizer ω D * H) := by ring
    _ = _ := by rw [h₁]; ring

private theorem candidate_quotient_nonzero {ω η : MarkedInner} (hω : ω.IsLegal)
    (hmω : ω.case.IsMixed) {sω tω : ℤ} (hφω : ω.dForm.IsPhases sω tω)
    (hη : η.IsLegal) {D C V : Diagram} {s r t : ℕ} {R T : Lambda}
    (hR : R ≠ 0) (h : MixedShortIdentity ω η D C V s r t R T) : T ≠ 0 := by
  intro hT
  have hΦ : compositionMap ω R ≠ 0 := fun he =>
    hR (compositionMap_injective hω (he.trans (map_zero _).symm))
  have hprod := mul_ne_zero (mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη C)
      (pow_ne_zero s (mixedChi_nz hω hmω hφω))) hΦ
  unfold MixedShortIdentity at h
  rw [hT, map_zero, mul_zero] at h
  exact hprod h.symm

private theorem with_high_child {η : MarkedInner} (hη : η.IsLegal)
    {W : Diagram} (hW : IsConnectedSkew W) (hq : η.period.toNat ≤ span (η.compose W))
    {P : Prop}
    (use : ∀ (L : Type) [Field L] [CharZero L] (ev : Lambda →ₐ[ℚ] L),
      (∀ F : Lambda, ev F = 0 ↔ cellSchur (η.compose W) ∣ F) →
      (∀ F : Lambda, IsBelow η.period.toNat F → F ≠ 0 → ev F ≠ 0) → P) : P := by
  let ξ := cellSchur (η.compose W)
  have hWc := hη.isConnectedSkew_compose hW
  have hp : Prime ξ := (irreducible_cellSchur_connected hWc).prime
  let I : Ideal Lambda := Ideal.span ({ξ} : Set Lambda)
  let : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let S := Lambda ⧸ I
  let L := FractionRing S
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap ℚ S).injective
  let : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective S L)
  let lift : S →ₐ[ℚ] L :=
    { toRingHom := algebraMap S L
      commutes' := fun q => DFunLike.congr_fun (Subsingleton.elim
        ((algebraMap S L).comp (algebraMap ℚ S)) (algebraMap ℚ L)) q }
  let ev := lift.comp (Ideal.Quotient.mkₐ ℚ I)
  have hker (F : Lambda) : ev F = 0 ↔ ξ ∣ F := by
    change algebraMap S L (Ideal.Quotient.mk I F) = 0 ↔ _
    rw [← map_zero (algebraMap S L), (IsFractionRing.injective S L).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine use L ev hker fun F hF hF0 hf => ?_
  let j : ℕ+ := ⟨span (η.compose W), by have := hη.period_pos; omega⟩
  have hdeg := degreeOf_cellSchur_span hWc j rfl
  have hFdeg := degreeOf_zero_of_supported hF (show ¬ (j : ℕ) < η.period.toNat from not_lt.mpr hq)
  obtain ⟨G, hG⟩ := (hker F).1 hf
  have hG0 : G ≠ 0 := fun he => hF0 (by rw [hG, he, mul_zero])
  rw [hG, degreeOf_mul_eq hp.ne_zero hG0, hdeg] at hFdeg
  omega

private theorem narrow_ratio {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {sω tω sη tη : ℤ} (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hV : IsConnectedSkew V) (hV₂ : 2 ≤ V.card)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hw : ω.width < η.period.toNat)
    {s r t : ℕ} (ht : (CornerGluing.diagramInterior D).card = t) (hst : t ≤ s)
    {R T : Lambda} (hCross : MixedShortIdentity ω η D C V s r t R T) :
    LowRatio η.period.toNat (compositionMap η T)
      ((compositionMap η (corner V)) ^ (s - t) * compositionMap ω R) := by
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let L := (-1 : Lambda) ^ signExponent ω D *
    (A ^ (D.card - numRows D) * B ^ (D.card - numCols D))
  let W := L * mixedChi η ^ r * fullNormalizer η V ^ t
  have hDc := CornerGluing.card_eq_span_add_interior hD.1
  change D.card = span D + (CornerGluing.diagramInterior D).card at hDc
  have hd : D.card - span D = t := by omega
  have hND : fullNormalizer ω D = L * Z ^ t := by
    unfold fullNormalizer normalizationFactor
    rw [hd]
    dsimp only [L, Z, A, B]
    ring
  obtain ⟨ε, hε, hχ⟩ := (weightedCov_mixed hω hmω hφω).1
  change mixedChi ω = ε * (A * B * Z) at hχ
  let H := fullNormalizer η C * (ε ^ s * (A ^ s * B ^ s))
  obtain ⟨hAl, hBl⟩ := source_mark_low hω hw
  obtain ⟨hA0, hB0, hZ0⟩ := normalizers_ne_zero hω.readoutLegal
  have hsign : IsBelow η.period.toNat ((-1 : Lambda) ^ signExponent ω D) :=
    (IsSign.neg_one.pow _).mem_supported' _
  have hχl := mixedChi_low hη hmη hφη
  have hVl : IsBelow η.period.toNat (fullNormalizer η V) := fullNormalizer_mem_supported hη V
  have hCl : IsBelow η.period.toNat (fullNormalizer η C) := fullNormalizer_mem_supported hη C
  have hW : IsBelow η.period.toNat W :=
    ((hsign.mul ((hAl.pow _).mul (hBl.pow _))).mul (hχl.pow _)).mul (hVl.pow _)
  have hW0 : W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0)))
      (pow_ne_zero _ (mixedChi_nz hη hmη hφη)))
      (pow_ne_zero _ (SkewRibbonPeriod.fullNormalizer_ne_zero hη V))
  have hεl : IsBelow η.period.toNat ε := hε.mem_supported' _
  have hH : IsBelow η.period.toNat H := hCl.mul ((hεl.pow _).mul ((hAl.pow _).mul (hBl.pow _)))
  have hH0 : H ≠ 0 := mul_ne_zero (SkewRibbonPeriod.fullNormalizer_ne_zero hη C)
    (mul_ne_zero (pow_ne_zero _ hε.ne_zero') (mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0)))
  have hχs : mixedChi ω ^ s = (ε ^ s * (A ^ s * B ^ s)) * Z ^ s := by
    rw [hχ]
    simp only [mul_pow]
    ring
  unfold MixedShortIdentity at hCross
  rw [hND, hχs] at hCross
  have hz : Z ^ s = Z ^ t * Z ^ (s - t) := by
    rw [← pow_add, Nat.add_sub_cancel' hst]
  rw [hz] at hCross
  have h' : W * compositionMap η T = H * (Z ^ (s - t) * compositionMap ω R) := by
    apply mul_left_cancel₀ (pow_ne_zero t hZ0)
    dsimp only [W, H]
    linear_combination hCross
  obtain ⟨U, V', hU, hV', hU0, hV'0, hratio⟩ := narrow_middle_ancestry hω hη hV hV₂ hinner hw
  change U * Z = V' * compositionMap η (corner V) at hratio
  refine ⟨U ^ (s - t) * W, H * V' ^ (s - t), (hU.pow _).mul hW, hH.mul (hV'.pow _),
    mul_ne_zero (pow_ne_zero _ hU0) hW0, mul_ne_zero hH0 (pow_ne_zero _ hV'0), ?_⟩
  calc
    _ = U ^ (s - t) * (W * compositionMap η T) := by ring
    _ = H * (U * Z) ^ (s - t) * compositionMap ω R := by rw [h', mul_pow]; ring
    _ = _ := by rw [hratio, mul_pow]; ring

private theorem quotient_weight {L P : Lambda} {j k : ℕ} (hL : L ≠ 0) (hP : P ≠ 0)
    (hw : L.IsWeightedHomogeneous degWeight j)
    (h : (L * P).IsWeightedHomogeneous degWeight (j + k)) :
    P.IsWeightedHomogeneous degWeight k := by
  obtain ⟨n, hn⟩ := exists_isWeightedHomogeneous_of_mul hP hL (by rw [mul_comm]; exact h)
  have he := (hw.mul hn).inj_right (mul_ne_zero hL hP) h
  rwa [Nat.add_left_cancel he] at hn

private theorem corner_nonzero {D : Diagram} (hD : IsSkew D) : corner D ≠ 0 := by
  change cellSchur (CornerGluing.diagramInterior D) ≠ 0
  rw [SkewRibbonPeriod.skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hD)]
  exact CornerGluing.cellSchur_ne_zero _ _

private theorem narrow_candidate_weight {η : MarkedInner} {C V : Diagram}
    (hC : IsConnectedSkew C) (hV : IsConnectedSkew V) {ρ : ℚ}
    {a b n e t r : ℕ} (hr : 1 ≤ r) (hn : n = e + (b + 1))
    (hspan : span C = r + (a + span V))
    (hcorner : corner C = cellSchur V ^ t * corner V ^ n)
    {P : Lambda} (hP0 : P ≠ 0)
    (hP : mixedOp (η.period : ℚ) ρ r (cellSchur C) = cellSchur V ^ t * (corner V ^ e * P)) :
    P.IsWeightedHomogeneous degWeight
      (a + span V + (b + 1) * (CornerGluing.diagramInterior V).card) := by
  let d := (CornerGluing.diagramInterior V).card
  have hg := isWeightedHomogeneous_cellSchur hV.1
  have hΓ : (corner V).IsWeightedHomogeneous degWeight d :=
    isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  have hg0 := (irreducible_cellSchur_connected hV).ne_zero
  have hΓ0 := corner_nonzero hV.1
  have hCw : (corner C).IsWeightedHomogeneous degWeight (CornerGluing.diagramInterior C).card :=
    isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hC.1)
  rw [hcorner] at hCw
  have hCw := hCw.inj_right (mul_ne_zero (pow_ne_zero t hg0) (pow_ne_zero n hΓ0))
    ((hg.pow t).mul (hΓ.pow n))
  simp only [Nat.nsmul_eq_mul] at hCw
  have hc : C.card = span C + (CornerGluing.diagramInterior C).card :=
    CornerGluing.card_eq_span_add_interior hC.1
  have hnum := (mixedOp_homogeneous (η.period : ℚ) ρ hr (isWeightedHomogeneous_cellSchur hC.1)).1
  rw [hP, ← mul_assoc] at hnum
  apply quotient_weight (mul_ne_zero (pow_ne_zero t hg0) (pow_ne_zero e hΓ0)) hP0
    (by simpa only [Nat.nsmul_eq_mul] using (hg.pow t).mul (hΓ.pow e))
  have hw : C.card - r = (t * V.card + e * d) + (a + span V + (b + 1) * d) := by
    rw [hc, hspan, hCw, hn, Nat.add_mul]
    omega
  simpa only [hw] using hnum

private theorem not_dvd_larger {X Y : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    (h : span X < span Y) : ¬ cellSchur X ∣ cellSchur Y := by
  intro he
  have hx := irreducible_cellSchur_connected hX
  have hy := irreducible_cellSchur_connected hY
  have hsp := CornerGluing.MarkedInner.polynomialSpan_eq_of_associated hy.ne_zero
    (hx.associated_of_dvd hy he)
  rw [cellSchur_eq_corner hX, cellSchur_eq_corner hY,
    CornerGluing.polynomialSpan_cellSchur hX, CornerGluing.polynomialSpan_cellSchur hY] at hsp
  exact h.ne hsp

private theorem wide_candidate_weight {η : MarkedInner} {C V : Diagram} {θ Δ ζ Q : Lambda}
    (hC : IsConnectedSkew C) (hV : IsConnectedSkew V) (hQ : Q ≠ 0) {ρ : ℚ}
    {dΘ dB dZ a b K t r : ℕ}
    (hwΘ : θ.IsWeightedHomogeneous degWeight dΘ) (hwB : Δ.IsWeightedHomogeneous degWeight dB)
    (hwZ : ζ.IsWeightedHomogeneous degWeight dZ) (hθ0 : θ ≠ 0) (hB0 : Δ ≠ 0) (hZ0 : ζ ≠ 0)
    (hΓ : θ * ζ = corner V)
    (hcorner : corner C = cellSchur V ^ t * θ * Δ ^ (b * K - 2 * t) *
      ζ ^ (1 + b * K - t))
    (hr : 1 ≤ r) (hspan : span C = r + (a + span V))
    (hBK : b * K = b * (K - 1) + b) (he : 2 * t ≤ b * (K - 1))
    (hT : mixedOp (η.period : ℚ) ρ r (cellSchur C) =
      cellSchur V ^ t * ((Δ ^ (b * (K - 1) - 2 * t) * ζ ^ (b * (K - 1) - t)) * Q)) :
    Q.IsWeightedHomogeneous degWeight (V.card + (a + b * (dB + dZ))) := by
  let eB := b * (K - 1) - 2 * t
  let eZ := b * (K - 1) - t
  have hwV := isWeightedHomogeneous_cellSchur hV.1
  have hV0 := (irreducible_cellSchur_connected hV).ne_zero
  have hVi : (corner V).IsWeightedHomogeneous degWeight (CornerGluing.diagramInterior V).card :=
    isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hV.1)
  rw [← hΓ] at hVi
  have hVweight := hVi.inj_right (mul_ne_zero hθ0 hZ0) (hwΘ.mul hwZ)
  have hCi : (corner C).IsWeightedHomogeneous degWeight (CornerGluing.diagramInterior C).card :=
    isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hC.1)
  rw [hcorner] at hCi
  have hCweight := hCi.inj_right (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero t hV0) hθ0) (pow_ne_zero _ hB0)) (pow_ne_zero _ hZ0))
    ((((hwV.pow t).mul hwΘ).mul (hwB.pow (b * K - 2 * t))).mul (hwZ.pow (1 + b * K - t)))
  simp only [Nat.nsmul_eq_mul] at hCweight
  have hnum := (mixedOp_homogeneous (η.period : ℚ) ρ hr (isWeightedHomogeneous_cellSchur hC.1)).1
  rw [hT, ← mul_assoc] at hnum
  apply quotient_weight
    (mul_ne_zero (pow_ne_zero t hV0) (mul_ne_zero (pow_ne_zero eB hB0) (pow_ne_zero eZ hZ0))) hQ
    (by simpa only [Nat.nsmul_eq_mul] using (hwV.pow t).mul ((hwB.pow eB).mul (hwZ.pow eZ)))
  have hVc : V.card = span V + (CornerGluing.diagramInterior V).card :=
    CornerGluing.card_eq_span_add_interior hV.1
  have hCc : C.card = span C + (CornerGluing.diagramInterior C).card :=
    CornerGluing.card_eq_span_add_interior hC.1
  have hBdeg : b * K - 2 * t = eB + b := by dsimp [eB]; omega
  have hZdeg : 1 + b * K - t = eZ + (b + 1) := by dsimp [eZ]; omega
  have hw : C.card - r = (t * V.card + (eB * dB + eZ * dZ)) +
      (V.card + (a + b * (dB + dZ))) := by
    rw [hCc, hspan, hCweight, hBdeg, hZdeg, Nat.add_mul, Nat.add_mul, Nat.add_mul b 1 dZ,
      one_mul, Nat.mul_add, hVc, hVweight]
    omega
  simpa only [hw] using hnum

/-- The narrow-width case, taking the exact mixed rays and their cleared identity as input.
Only the nonribbon condition on `V` is needed; no heterogeneity premise enters the proof. -/
theorem narrow_nonribbon_impossible {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {sω tω sη tη : ℤ} (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hw : ω.width < η.period.toNat) (hu : 0 < η.width) (hnr : ¬ IsRibbon V)
    {a b s r t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hst : t ≤ s)
    (ht : (CornerGluing.diagramInterior D).card = t)
    (hspanD : span D - t = (s - t) + (b + 1))
    (hspanC : span C = r + (a + span V)) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    {R T : Lambda} {n : ℕ+} (hn : (n : ℕ) = b + 1)
    (hR : mixedOp (ω.period : ℚ) ((sω - tω : ℤ) : ℚ) s (cellSchur D) = X 1 ^ t * R)
    (hT : mixedOp (η.period : ℚ) ((sη - tη : ℤ) : ℚ) r (cellSchur C) = cellSchur V ^ t * T)
    (hTop : R.coeff (Finsupp.single n 1) ≠ 0)
    (hCross : MixedShortIdentity ω η D C V s r t R T) : False := by
  have hcorner := narrow_candidate_corner hω hη hD hC hV hD₂ hC₂ hV₂ hPar hinner hdis ht hw
  have hΓ : corner V ≠ 1 := fun he => hnr (narrow_uniform_of_corner_one hV hcorner he).1
  obtain ⟨W, hWmem, hWc, hq, hspan, hchild, hnot⟩ :=
    narrow_residue_prime hω hη hV hV₂ hu hinner hw hΓ
  have hW := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hV.1) hWmem
  have hR0 : R ≠ 0 := fun h => hTop (by simp [h])
  have hT0 := candidate_quotient_nonzero hω hmω hφω hη hR0 hCross
  have hRwt : R.IsWeightedHomogeneous rowWeight (n : ℕ) := by
    have hcard := CornerGluing.card_eq_span_add_interior hD.1
    change D.card = span D + (CornerGluing.diagramInterior D).card at hcard
    have hsize : D.card - s = t + (n : ℕ) := by omega
    have hX0 : (X (1 : ℕ+) : Lambda) ^ t ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    have hx := (isWeightedHomogeneous_X ℚ degWeight (1 : ℕ+)).pow t
    have hx' : ((X (1 : ℕ+) : Lambda) ^ t).IsWeightedHomogeneous degWeight t := by
      simpa [degWeight, Nat.nsmul_eq_mul] using hx
    have hy := (mixedOp_homogeneous (ω.period : ℚ) ((sω - tω : ℤ) : ℚ) hs
      (isWeightedHomogeneous_cellSchur hD.1)).1
    rw [hR, hsize] at hy
    obtain ⟨j, hj⟩ := exists_isWeightedHomogeneous_of_mul hR0 hX0 (by rw [mul_comm]; exact hy)
    have h := (hx'.mul hj).inj_right (mul_ne_zero hX0 hR0) hy
    rw [Nat.add_left_cancel h] at hj
    exact hj
  have hray := narrow_ratio hω hη hmω hmη hφω hφη hD hV hV₂ hinner hw ht hst hCross
  obtain ⟨P, hP0, hTP, hratio⟩ := cancel_narrow_ancestor hη hV hT0 (s - t) hray
  rw [hTP] at hT
  have hP := narrow_candidate_weight hC hV hr hspanD hspanC hcorner hP0 hT
  apply with_high_child hη hW hq.le
  intro L _ _ ev hker hunit
  have hzero := (hker _).2 (dvd_rfl (a := cellSchur (η.compose W)))
  have hf : ev (cellSchur ω.E) ≠ 0 := fun h => hnot ((hker _).1 h)
  exact narrow_exclude_at_child hω hη hV hW hinner hchild ev hunit hzero hf
    (narrow_domino_residue_transcendental hω hη hw hWc hq hspan ev hker hf)
    hn hb hcop hRwt hTop hP hratio

private theorem wide_ratio {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {sω tω sη tη : ℤ} (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D C V : Diagram} {b K t r : ℕ} (heB : 2 * t ≤ b * (K - 1))
    (hBK : b * K = b * (K - 1) + b)
    (hND : fullNormalizer ω D = (-1) ^ signExponent ω D * normalizerRow ω ^ (b * K) *
      normalizerColumn ω ^ (2 * t) * normalizerDiagonal ω ^ t)
    {Δ ζ T : Lambda}
    (hB : LowRatio η.period.toNat (normalizerColumn ω) (compositionMap η Δ))
    (hZ : LowRatio η.period.toNat (normalizerDiagonal ω) (compositionMap η ζ))
    {c : ℚ} (hc : c ≠ 0)
    (hCross : MixedShortIdentity ω η D C V (b * (K - 1)) r t (c • X b.succPNat) T) :
    LowRatio η.period.toNat (compositionMap η T)
      (compositionMap η (Δ ^ (b * (K - 1) - 2 * t) * ζ ^ (b * (K - 1) - t)) *
        cellSchur (rowComposite ω (b + 1))) := by
  let s := b * (K - 1)
  let e := s - 2 * t
  let z := s - t
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let G := cellSchur (rowComposite ω (b + 1))
  let N := mixedChi η ^ r * fullNormalizer η V ^ t
  let μ := (-1 : Lambda) ^ signExponent ω D
  obtain ⟨hA0, hB0, hZ0⟩ := normalizers_ne_zero hω.readoutLegal
  obtain ⟨sgn, hsgn, hχ⟩ := (weightedCov_mixed hω hmω hφω).1
  have hμ : IsSign μ := IsSign.neg_one.pow _
  have hμl : IsBelow η.period.toNat μ := hμ.mem_supported' _
  have hsgnl : IsBelow η.period.toNat sgn := hsgn.mem_supported' _
  have hVlow : IsBelow η.period.toNat (fullNormalizer η V) := fullNormalizer_mem_supported hη V
  have hN : IsBelow η.period.toNat N := ((mixedChi_low hη hmη hφη).pow r).mul (hVlow.pow t)
  have hN0 : N ≠ 0 := mul_ne_zero (pow_ne_zero _ (mixedChi_nz hη hmη hφη))
    (pow_ne_zero _ (SkewRibbonPeriod.fullNormalizer_ne_zero hη V))
  have hp : compositionMap ω (c • X b.succPNat) = MvPolynomial.C c * A ^ b * G := by
    rw [map_smul, compositionMap_X, modifiedGen, MvPolynomial.smul_eq_C_mul]
    simp only [Nat.succPNat_coe, Nat.succ_sub_one]
    change MvPolynomial.C c * (A ^ b * G) = _
    exact (mul_assoc _ _ _).symm
  unfold MixedShortIdentity at hCross
  simp only [hND, hχ, hp, mul_pow] at hCross
  change (μ * A ^ (b * K) * B ^ (2 * t) * Z ^ t) * mixedChi η ^ r *
      fullNormalizer η V ^ t * compositionMap η T =
    fullNormalizer η C * (sgn ^ s * (A ^ s * B ^ s * Z ^ s)) *
      (MvPolynomial.C c * A ^ b * G) at hCross
  have hk : b * K = s + b := hBK
  have he : s = 2 * t + e := by dsimp [e, s]; omega
  have hz : s = t + z := by dsimp [z, s]; omega
  have heq : μ * N * compositionMap η T =
      (fullNormalizer η C * sgn ^ s * MvPolynomial.C c) * (B ^ e * Z ^ z * G) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0))
      (pow_ne_zero _ hZ0) : A ^ (b * K) * B ^ (2 * t) * Z ^ t ≠ 0)
    calc
      _ = (μ * A ^ (b * K) * B ^ (2 * t) * Z ^ t) * mixedChi η ^ r *
          fullNormalizer η V ^ t * compositionMap η T := by dsimp [N]; ring
      _ = _ := hCross
      _ = _ := by
        rw [hk, pow_add, show B ^ s = B ^ (2 * t) * B ^ e by rw [← pow_add, ← he],
          show Z ^ s = Z ^ t * Z ^ z by rw [← pow_add, ← hz]]
        ring
  have hcL : IsBelow η.period.toNat (MvPolynomial.C c) := Subalgebra.algebraMap_mem _ c
  have hClow : IsBelow η.period.toNat (fullNormalizer η C) := fullNormalizer_mem_supported hη C
  have hlow : LowRatio η.period.toNat (compositionMap η T) (B ^ e * Z ^ z * G) :=
    ⟨μ * N, fullNormalizer η C * sgn ^ s * MvPolynomial.C c, hμl.mul hN,
      (hClow.mul (hsgnl.pow _)).mul hcL,
      mul_ne_zero hμ.ne_zero' hN0, mul_ne_zero (mul_ne_zero
        (SkewRibbonPeriod.fullNormalizer_ne_zero hη C) (pow_ne_zero _ hsgn.ne_zero'))
        (MvPolynomial.C_ne_zero.mpr hc), heq⟩
  apply low_ratio_trans hlow
  rw [map_mul, map_pow, map_pow]
  exact multiply_low_ratio (multiply_low_ratio (low_ratio_pow hB e) (low_ratio_pow hZ z))
    ⟨1, 1, Subalgebra.one_mem _, Subalgebra.one_mem _, one_ne_zero, one_ne_zero, rfl⟩

/-- The wide-width case, at the original signed short identity and monomial source ray.
The corner ancestry and the actual high prime at which reduction takes place are derived. -/
theorem wide_nonribbon_impossible {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {sω tω sη tη : ℤ} (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hdis : CornerGluing.HasDiscreteInterior D)
    (hw : η.period.toNat ≤ ω.width) (hnd : ¬ η.period ∣ ω.period) (hnr : ¬ IsRibbon V)
    {a b K t r : ℕ} (hK : t + 1 ≤ K) (hr : 1 ≤ r)
    (ht : (CornerGluing.diagramInterior D).card = t) (hDspan : span D = 1 + b * K)
    (hCspan : span C = r + (a + span V)) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    {T : Lambda} {c : ℚ} (hc : c ≠ 0)
    (hT : mixedOp (η.period : ℚ) ((sη - tη : ℤ) : ℚ) r (cellSchur C) = cellSchur V ^ t * T)
    (hCross : MixedShortIdentity ω η D C V (b * (K - 1)) r t (c • X b.succPNat) T) :
    False := by
  let s := b * (K - 1)
  have hBK : b * K = s + b := by
    have h := Nat.mul_le_mul_left b (show 1 ≤ K by omega)
    simp only [mul_one] at h
    dsimp only [s]
    rw [Nat.mul_sub, mul_one]
    omega
  have he : 2 * t ≤ s := Nat.mul_le_mul hb (show t ≤ K - 1 by omega)
  have hT0 := candidate_quotient_nonzero hω hmω hφω hη (smul_ne_zero hc (X_ne_zero _)) hCross
  obtain ⟨θ, Δ, ζ, dΘ, dB, dZ, hΓ, hcorner, hB, hZ, hθw, hBw, hZw, hθ0, hB0, hZ0, hchild⟩ :=
    wide_corner_ancestry hω hη hD hC hV hD₂ hC₂ hV₂ hdis hPar hinner hw hnd ht hDspan hb hK
  have hΓn : corner V ≠ 1 := by
    intro h
    exact hnr (narrow_uniform_of_corner_one hV (C := V) (t := 0) (n := 1)
      (by simp only [pow_zero, one_mul, pow_one]) h).1
  have hNontrivial : θ ≠ 1 ∨ Δ ≠ 1 ∨ ζ ≠ 1 := by
    by_cases hθ : θ = 1
    · right; right
      intro hζ
      apply hΓn
      change θ * ζ = cellSchur (CornerGluing.diagramInterior V) at hΓ
      change cellSchur (CornerGluing.diagramInterior V) = 1
      rw [← hΓ, hθ, hζ, one_mul]
    · exact Or.inl hθ
  obtain ⟨W, hW, hWq, hWE, hWdiv⟩ := hchild hNontrivial
  have hrows := wide_source_row_count hω hη hD hC hV hD₂ hC₂ hdis hPar hinner hw hnd
  rw [ht] at hrows
  have hND := (wide_source_factors hω hD hD₂ hdis ht hrows hDspan).2
  have hratio := wide_ratio hω hη hmω hmη hφω hφη he hBK hND hB hZ hc hCross
  obtain ⟨Q, hQ0, hQ, hQratio⟩ := cancel_wide_powers hη
    (mul_ne_zero (pow_ne_zero (s - 2 * t) hB0) (pow_ne_zero (s - t) hZ0)) hT0 hratio
  rw [hQ] at hT
  have hwt := wide_candidate_weight hC hV hQ0 hθw hBw hZw hθ0 hB0 hZ0 hΓ hcorner
    hr hCspan hBK he hT
  let G := rowComposite ω (b + 1)
  have hGc : IsConnectedSkew G := (rowComposite_connected hω b.succPNat).1
  have hGspan : span ω.E < span G := by
    have he := hω.1.span_eq
    have hp := hω.period_pos
    have hp' : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hp.le
    have hspan := (rowComposite_connected hω b.succPNat).2
    change span G = (b + 1) * ω.period.toNat + ω.width at hspan
    have hm := Nat.mul_le_mul_right ω.period.toNat (show 2 ≤ b + 1 by omega)
    omega
  have hWc := hη.isConnectedSkew_compose hW
  apply with_high_child hη hW hWq
  intro L _ _ ev hker hunit
  have hzero : ev (cellSchur (η.compose W)) = 0 := (hker _).2 dvd_rfl
  have hf : ev (cellSchur ω.E) ≠ 0 := fun h =>
    not_dvd_larger hWc hω.1.1 hWE ((hker _).1 h)
  have hG : ev (cellSchur G) ≠ 0 := fun h =>
    not_dvd_larger hWc hGc (hWE.trans hGspan) ((hker _).1 h)
  exact wide_exclude_at_child hω hη hV hW hinner hWdiv ev hunit hzero hf hb hcop hG hwt hQratio

/-- `thm:heterogeneous-reduction` in the two supplied mixed readings. The actual section grid,
section spans, and the two exact short quotient equations with nonzero source top are inputs.
The wide case obtains the row quotient from the actual board rather than assuming its shape. -/
theorem heterogeneous_reduction {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {sω tω sη tη : ℤ} (hφω : ω.dForm.IsPhases sω tω) (hφη : η.dForm.IsPhases sη tη)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : IsConnectedSkew V) (hD₂ : 2 ≤ D.card) (hC₂ : 2 ≤ C.card) (hV₂ : 2 ≤ V.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hdis : CornerGluing.HasDiscreteInterior D)
    (hu : 0 < η.width) (hnd : ¬ η.period ∣ ω.period) (hnr : ¬ IsRibbon V)
    {a b K : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) b)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (B : BandLattice) (P : ProbeOutsideBoard D (B.t + 1))
    (hGrid : SectionGrid B P) (hBm : B.m = 1) (hBa : B.a = b)
    (ht : (CornerGluing.diagramInterior D).card = B.t) (hK : B.t + 1 ≤ K)
    (hTotal : ∑ i ∈ range (B.t + 1), B.k i = K)
    (hDspan : span D = 1 + b * K) (hCspan : span C = span V + a * K)
    {R T : Lambda}
    (hR : mixedOp (ω.period : ℚ) ((sω - tω : ℤ) : ℚ) (b * (K - 1)) (cellSchur D) =
      X 1 ^ B.t * R)
    (hTop : R.coeff (Finsupp.single b.succPNat 1) ≠ 0)
    (hT : mixedOp (η.period : ℚ) ((sη - tη : ℤ) : ℚ) (a * (K - 1)) (cellSchur C) =
      cellSchur V ^ B.t * T) : False := by
  let s := b * (K - 1)
  let r := a * (K - 1)
  have hK₂ : 2 ≤ K := by have := B.t_pos; omega
  have hs : 1 ≤ s := Nat.mul_pos (by omega) (by omega)
  have hr : 1 ≤ r := Nat.mul_pos ha (by omega)
  have hsr : s * ω.period.toNat = r * η.period.toNat := by
    dsimp only [s, r]
    rw [mul_right_comm b, mul_right_comm a, hclock]
  have hCs : span C = r + (a + span V) := by
    rw [hCspan]
    have h := Nat.mul_le_mul_left a (show 1 ≤ K by omega)
    simp only [mul_one] at h
    dsimp only [r]
    rw [Nat.mul_sub, mul_one]
    omega
  by_cases hw : ω.width < η.period.toNat
  · have hst : B.t ≤ s := by
      have h := Nat.mul_le_mul (show 1 ≤ b by omega) (show B.t ≤ K - 1 by omega)
      simpa only [one_mul] using h
    have hDs : span D - B.t = (s - B.t) + (b + 1) := by
      have h := Nat.mul_le_mul_left b (show 1 ≤ K by omega)
      simp only [mul_one] at h
      dsimp only [s] at hst ⊢
      rw [hDspan, Nat.mul_sub, mul_one] at *
      omega
    exact narrow_nonribbon_impossible hω hη hmω hmη hφω hφη hD hC hV hD₂ hC₂ hV₂
      hPar hinner hdis hw hu hnr hs hr hst ht hDs hCs hb hcop (Nat.succPNat_coe b) hR hT hTop
      (mixed_short_identity hω hη hmω hmη hφω hφη hD hC hV hPar hinner hs hr hsr hR hT)
  · have hwide := le_of_not_gt hw
    have hrows := wide_source_row_count hω hη hD hC hV hD₂ hC₂ hdis hPar hinner hwide hnd
    rw [ht] at hrows
    have hHeight : OutsideDeterminant.HeightTwo P.profile := by
      apply heightTwo_of_board_components P
      intro Z hZ
      obtain ⟨x, rfl⟩ := card_eq_one.mp (hdis Z hZ)
      exact ⟨isConnectedSkew_singleton x, by simp [span, contents]⟩
    have hp : (0 : ℚ) < (ω.period : ℚ) := by exact_mod_cast hω.period_pos
    have hρ := (mixed_covariance_paper hω hmω hφω).1
    have hlow : (0 : ℚ) < ((sω - tω : ℤ) : ℚ) := by exact_mod_cast hρ.1
    have hupper : ((sω - tω : ℤ) : ℚ) < (ω.period : ℚ) := by exact_mod_cast hρ.2
    obtain ⟨c, hc, hRow⟩ := source_row_quotient hp ⟨by linarith, hupper⟩ B P hHeight
      hGrid hBm (by rwa [hBa]) hrows
    rw [shift_eq_of_total B hTotal, hBa] at hRow
    exact wide_nonribbon_impossible hω hη hmω hmη hφω hφη hD hC hV hD₂ hC₂ hV₂
      hPar hinner hdis hwide hnd hnr hK hr ht hDspan hCs hb hcop hc hT
      (mixed_short_identity hω hη hmω hmη hφω hφη hD hC hV hPar hinner hs hr hsr hRow hT)

end SkewPeriodComparison.MixedResidueReduction

