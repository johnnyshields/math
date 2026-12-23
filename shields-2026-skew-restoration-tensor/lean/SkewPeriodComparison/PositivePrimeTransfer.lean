-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/PositivePrimeTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/PositivePrimeTransfer.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/PositivePrimeTransfer.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryPrimeTransfer

/-!
# Prime-field transfer for positive-width ordinary marks

For `lem:ordinary-transfer` and `thm:hall-tail`, the signed middle block
and the row normalizer are reduced as integral polynomials. The latter
is inverted only after its reduction is shown nonzero. Rescaling the
integral modified row unit then uses exactly the unified Hall parameter.
-/

namespace SkewPeriodComparison.PositivePrimeTransfer

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OrdinaryTransfer HallIntegralLift EmptySourceMixed HallTail OrdinaryPrimeTransfer MvPolynomial Matrix
open scoped BigOperators Matrix

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev RF := ReducedField ℓ
private abbrev PX := MvPolynomial ℕ+ (ZMod ℓ)

local instance : Field (RF ℓ) := FractionRing.field (PX ℓ)
local instance : Algebra (ZMod ℓ) (RF ℓ) := inferInstanceAs (Algebra (ZMod ℓ) (ReducedField ℓ))
local instance : Module (ZMod ℓ) (RF ℓ) := Algebra.toModule
local instance : Module (RF ℓ) (RF ℓ) := Semiring.toModule

private abbrev embP : PX ℓ →+* RF ℓ := algebraMap (PX ℓ) (RF ℓ)
private abbrev h (b : ℤ) : RF ℓ := reduction ℓ (hallGen (R := ℤ) b)

private theorem map_hallGen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℤ) :
    MvPolynomial.map f (hallGen (R := R) j) = hallGen (R := S) j := by
  rcases lt_trichotomy j 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hallGen_of_neg hb, map_zero]
  · simp [hallGen]
  · let i : ℕ+ := ⟨j.toNat, by omega⟩
    have hi : ((i : ℕ) : ℤ) = j := Int.toNat_of_nonneg hb.le
    rw [← hi, hallGen_coe, hallGen_coe, map_X]

private theorem reduce_gen (b : ℤ) : h ℓ b = embP ℓ (hallGen (R := ZMod ℓ) b) := by
  change embP ℓ (MvPolynomial.map (Int.castRingHom (ZMod ℓ)) (hallGen (R := ℤ) b)) = _
  rw [map_hallGen]

private theorem rat_hallGen (b : ℤ) : ratMap (hallGen (R := ℤ) b) = hh b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hh_of_neg hb, map_zero]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hh_pnat]
    simp [ratMap]

private theorem reduced_hall_gen {s : ℕ} (hs : 0 < s) (b : ℤ) :
    primeHall ℓ s (h ℓ b) = h ℓ (b - s) := by
  rw [← primeHall_compatible, hallDerivationR_hallGen hs]

private theorem prime_partial_embed (i : ℕ+) (f : PX ℓ) :
    primePartial ℓ i (embP ℓ f) = embP ℓ (MvPolynomial.pderiv i f) := by
  simp [primePartial]

private theorem prime_partial_reduce (i : ℕ+) (f : IntegralComplete) :
    primePartial ℓ i (reduction ℓ f) = reduction ℓ (MvPolynomial.pderiv i f) := by
  change primePartial ℓ i (embP ℓ (MvPolynomial.map _ f)) = embP ℓ (MvPolynomial.map _ _)
  rw [prime_partial_embed, MvPolynomial.pderiv_map]

private def freshPartial (p n : ℕ) (i : Fin p) : Derivation (ZMod ℓ) (RF ℓ) (RF ℓ) :=
  if hn : 0 < n then primePartial ℓ (OrdinaryTransferActions.freshIndex ⟨n, hn⟩ i) else 0

private theorem partial_gen {p n : ℕ} (i : Fin p) (hn : 0 < n) (b : ℤ) :
    freshPartial ℓ p n i (h ℓ b) = if b = ((n * p + i.val : ℕ) : ℤ) then 1 else 0 := by
  let a : ℕ+ := ⟨n, hn⟩
  let j := OrdinaryTransferActions.freshIndex a i
  have hj : (j : ℕ) = n * p + i.val := rfl
  have hj₀ : (0 : ℤ) < (j : ℕ) := by exact_mod_cast j.pos
  rw [freshPartial, dite_eq_left hn, reduce_gen, prime_partial_embed]
  change embP ℓ (MvPolynomial.pderiv j (hallGen (R := ZMod ℓ) b)) = _
  rw [← hj]
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hallGen_of_neg hb, show b ≠ ((j : ℕ) : ℤ) by omega]
  · simp [hallGen, show (0 : ℤ) ≠ ((j : ℕ) : ℤ) by omega]
  · let u : ℕ+ := ⟨b.toNat, by omega⟩
    have hu : ((u : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hu, hallGen_coe]
    by_cases he : u = j
    · rw [ite_eq_left (congrArg (fun t : ℕ+ => ((t : ℕ) : ℤ)) he), he,
        MvPolynomial.pderiv_X_self, map_one]
    · rw [ite_eq_right (fun e => he (PNat.eq (Int.natCast_inj.mp e))),
        MvPolynomial.pderiv_X_of_ne he, map_zero]

private theorem partial_low {p n : ℕ} (i : Fin p) {b : ℤ} (hb : b < p) :
    freshPartial ℓ p n i (h ℓ b) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [freshPartial]
  · rw [partial_gen ℓ i hn, ite_eq_right]
    have hm : p ≤ n * p := by
      simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ n from hn)
    have hm' : (p : ℤ) ≤ ((n * p : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast
    omega

private theorem partial_residue {p : ℕ} (n : ℕ) (i : Fin p) (m : ℕ) (j : Fin p) (hn : 0 < n) :
    freshPartial ℓ p n i (completeResidue (reduction ℓ) m j) = if m = n ∧ j = i then 1 else 0 := by
  change freshPartial ℓ p n i (h ℓ ((m * p + j.val : ℕ) : ℤ)) = _
  rw [partial_gen ℓ i hn]
  have he : (((m * p + j.val : ℕ) : ℤ) = ((n * p + i.val : ℕ) : ℤ)) ↔ m = n ∧ j = i := by
    rw [Int.natCast_inj]
    constructor
    · intro h'
      have hi : j.val = i.val := by
        have hm := congrArg (fun a : ℕ => a % p) h'
        simpa [Nat.mul_comm m p, Nat.mul_comm n p, Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] using hm
      have hm : m * p = n * p := by omega
      exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) hm, Fin.ext hi⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [he]

private def family (p s : ℕ) : Option (ℕ × Fin p) → Derivation (ZMod ℓ) (RF ℓ) (RF ℓ)
  | none => primeHall ℓ s
  | some (n, i) => freshPartial ℓ p n i

private def fixed (p s : ℕ) : Subfield (RF ℓ) :=
  fixedField (K := ZMod ℓ) (A := RF ℓ) (family ℓ p s)

/-- Common fixed coefficient field for the reduced Hall shift and the
positive-degree residue partials. -/
abbrev primeFixedField (p s : ℕ) : Subfield (ReducedField ℓ) := fixed ℓ p s

private theorem reduced_primitive {f : Lambda} (hf : IsPrimitiveIntegral f) :
    reduction ℓ (liftZ f) ≠ 0 := by
  apply (map_ne_zero_iff (embP ℓ) (IsFractionRing.injective (PX ℓ) (RF ℓ))).mpr
  exact map_zmod_ne_zero ((isPrimitiveIntegral_iff.mp hf).2.2 ℓ (Fact.out : ℓ.Prime))

private theorem normalizer_primitive {ω : MarkedInner} (hω : ω.IsLegal) :
    IsPrimitiveIntegral (normalizerRow ω) := isPrimitiveIntegral_cellSchur hω.isSkew_W

private theorem modified_integral {ω : MarkedInner} (hω : ω.IsLegal) (n : ℕ) :
    IntegralPolynomial ((emptyRowSeries ω).coeff n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empty_row_series_constant]
    exact integral_polynomial_one
  · let j : ℕ+ := ⟨n, hn⟩
    have h' := compositionMap_isPrimitiveIntegral hω
      (isPrimitiveIntegral_of_coeff (integral_polynomial_X j) (m := Finsupp.single j 1) (Or.inl (by simp)))
    rw [emptyRowSeries, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk]
    change IntegralPolynomial (compositionMap ω (hPos (j : ℕ)))
    rw [hPos_pnat]
    exact h'.1

/-- The integral row unit here represents the modified map also at positive
width. It is not the unnormalized row-power series. -/
theorem integral_modified_row_map {ω : MarkedInner} (hω : ω.IsLegal) :
    PowerSeries.map ratMap (integralRowSeries ω) = emptyRowSeries ω := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, integralRowSeries, PowerSeries.coeff_mk]
  exact map_liftZ (modified_integral hω n)

private theorem rat_hall (s : ℕ) (f : IntegralComplete) :
    ratMap (hallDerivationR (R := ℤ) s f) = pDeriv s (ratMap f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ratMap]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X f j ih =>
    have hX : ratMap (X j) = X j := by simp [ratMap]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hX, ih,
      hallDerivationR_X, rat_hallGen, pDeriv_X]

private theorem prime_hall_kills_lift {f : Lambda} (hf : IntegralPolynomial f) {s : ℕ}
    (hf' : pDeriv s f = 0) : primeHall ℓ s (reduction ℓ (liftZ f)) = 0 := by
  rw [← primeHall_compatible]
  have he : hallDerivationR (R := ℤ) s (liftZ f) = 0 := by
    apply map_intCast_injective
    change ratMap (hallDerivationR (R := ℤ) s (liftZ f)) = ratMap 0
    rw [rat_hall, show ratMap (liftZ f) = f from map_liftZ hf, hf', map_zero]
  rw [he, map_zero]

/-- A fixed integral polynomial supported below the ordinary period reduces
into the coefficient field. No map from characteristic-zero fractions is
involved. -/
theorem reduction_mem_primeFixedField {p s : ℕ} (f : IntegralComplete)
    (hlow : ∀ j ∈ f.vars, (j : ℕ) < p) (hHall : pDeriv s (ratMap f) = 0) :
    reduction ℓ f ∈ primeFixedField ℓ p s := by
  intro z
  rcases z with _ | ⟨n, i⟩
  · change primeHall ℓ s (reduction ℓ f) = 0
    rw [← primeHall_compatible]
    have he : hallDerivationR (R := ℤ) s f = 0 := by
      apply map_intCast_injective
      change ratMap (hallDerivationR (R := ℤ) s f) = ratMap 0
      rw [rat_hall, hHall, map_zero]
    rw [he, map_zero]
  · change freshPartial ℓ p n i (reduction ℓ f) = 0
    by_cases hn : 0 < n
    · rw [freshPartial, dite_eq_left hn, prime_partial_reduce]
      have hvar : OrdinaryTransferActions.freshIndex ⟨n, hn⟩ i ∉ f.vars := by
        intro he
        have he' := hlow _ he
        change n * p + i.val < p at he'
        have hnp : p ≤ n * p := by
          simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ n from hn)
        omega
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hvar, map_zero]
    · simp [freshPartial, hn]

private theorem width_lt_period {ω : MarkedInner} (hw : ω.IsLegalNonempty) :
    ω.width < ω.period.toNat := by
  have he : (ω.width : ℤ) < ω.period := hw.width_lt_period
  rw [← hw.1.period_toNat_cast] at he
  exact_mod_cast he

private theorem row_normalizer_mem {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {s : ℕ} (hws : ω.width < s) :
    reduction ℓ (liftZ (normalizerRow ω)) ∈ fixed ℓ ω.period.toNat s := by
  have hi := (normalizer_primitive hω.1).1
  intro z
  rcases z with _ | ⟨n, i⟩
  · exact prime_hall_kills_lift ℓ hi (pDeriv_cellSchur_eq_zero_of_span_lt hws)
  · change freshPartial ℓ _ n i (reduction ℓ (liftZ (normalizerRow ω))) = 0
    by_cases hn : 0 < n
    · rw [freshPartial, dite_eq_left hn, prime_partial_reduce]
      have hvar : OrdinaryTransferActions.freshIndex ⟨n, hn⟩ i ∉ (liftZ (normalizerRow ω)).vars := by
        intro he
        rw [vars_liftZ hi] at he
        have he' := mem_supported.mp (cellSchur_mem_smallGens hω.1.isSkew_W) he
        change n * ω.period.toNat + i.val ≤ ω.width at he'
        have hp := width_lt_period hω
        have hn' : ω.period.toNat ≤ n * ω.period.toNat := by
          simpa only [one_mul] using Nat.mul_le_mul_right ω.period.toNat (show 1 ≤ n from hn)
        omega
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hvar, map_zero]
    · simp [freshPartial, hn]

private def rawIntegral (ω : MarkedInner) : PowerSeries IntegralComplete :=
  PowerSeries.mk fun n => liftZ ((ordinaryRowPowerSeries ω).coeff n)

private theorem rawIntegral_pos {ω : MarkedInner} (hω : ω.IsLegal) (n : ℕ) :
    let D := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    let P := (cellProfile D).2
    (rawIntegral ω).coeff (n + 1) = CornerGluing.integralBetaDet P.xi P.zeta := by
  let D := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
  let P := (cellProfile D).2
  have hD : IsConnectedSkew D := hω.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))
  change (rawIntegral ω).coeff (n + 1) = _
  rw [rawIntegral, PowerSeries.coeff_mk, ordinaryRowPowerSeries, PowerSeries.coeff_mk,
    ite_eq_right (Nat.succ_ne_zero n), cellSchur_of_isConnectedSkew hD]
  have he : P.schur = ratMap (CornerGluing.integralBetaDet P.xi P.zeta) :=
    (CornerGluing.map_integralBetaDet P.xi P.zeta).symm
  rw [he]
  exact liftZ_map _

private theorem integralHH_eq_gen (b : ℤ) : CornerGluing.integralHH b = hallGen (R := ℤ) b := by
  apply map_intCast_injective
  change MvPolynomial.map (Int.castRingHom ℚ) (CornerGluing.integralHH b) =
    ratMap (hallGen (R := ℤ) b)
  rw [CornerGluing.map_integralHH, rat_hallGen]
  rfl

private theorem reduce_beta {m : ℕ} (x y : Fin m → ℤ) :
    reduction ℓ (CornerGluing.integralBetaDet x y) =
      (Matrix.of (fun i j => h ℓ (x i - y j))).det := by
  rw [CornerGluing.integralBetaDet, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change reduction ℓ (CornerGluing.integralHH (x i - y j)) =
    reduction ℓ (hallGen (R := ℤ) (x i - y j))
  rw [integralHH_eq_gen]

private theorem reduced_raw_coeff {ω : MarkedInner} (hω : ω.IsLegal) (n : ℕ) :
    let D := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    let P := (cellProfile D).2
    (PowerSeries.map (reduction ℓ) (rawIntegral ω)).coeff (n + 1) =
      (Matrix.of (fun i j => h ℓ (P.xi i - P.zeta j))).det := by
  rw [PowerSeries.coeff_map, rawIntegral_pos hω n]
  exact reduce_beta ℓ _ _

/-- The signed constant middle determinant before coefficient reduction. -/
def integralScale {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d)) :
    IntegralComplete :=
  (-1) ^ d * ((B.leftBulk.bulk (hallGen (R := ℤ))).map PowerSeries.constantCoeff).det

/-- Specialization of the integral middle scale commutes with its determinant. -/
theorem map_scale {p w v r d : ℕ} {A : Type*} [CommRing A]
    (B : FinalBetaCut p w v r (Fin d)) (f : IntegralComplete →+* A) :
    f (integralScale B) = (-1 : A) ^ d *
      ((B.leftBulk.bulk (fun b => f (hallGen (R := ℤ) b))).map PowerSeries.constantCoeff).det := by
  rw [integralScale, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2

private theorem lift_scale_product {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : ∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) :
    liftZ (ooChi ω) = integralScale B * liftZ (normalizerRow ω) := by
  have he : ooChi ω = ratMap (integralScale B * liftZ (normalizerRow ω)) := by
    rw [map_mul, map_scale, show ratMap (liftZ (normalizerRow ω)) = normalizerRow ω from
      map_liftZ (normalizer_primitive hω.1).1]
    simp only [rat_hallGen]
    exact (B.signed_middle_scale_mul hω ho hBr hBc hLr hLc hRr hRc hrow hcol).symm
  rw [he]
  exact liftZ_map _

private theorem raw_modified_series {ω : MarkedInner} (hω : ω.IsLegal) :
    PowerSeries.C (liftZ (normalizerRow ω)) * integralRowSeries ω =
      PowerSeries.rescale (liftZ (normalizerRow ω)) (rawIntegral ω) := by
  have hA : ratMap (liftZ (normalizerRow ω)) = normalizerRow ω :=
    map_liftZ (normalizer_primitive hω).1
  apply PowerSeries.map_injective ratMap map_intCast_injective
  rw [map_mul, PowerSeries.map_C, integral_modified_row_map hω, ← PowerSeries.rescale_map, hA]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empty_row_series_constant, rawIntegral, PowerSeries.coeff_mk,
      ordinaryRowPowerSeries, PowerSeries.coeff_mk, ite_eq_left rfl, hA, pow_zero, one_mul, mul_one]
  · let j : ℕ+ := ⟨n, hn⟩
    have hP : IntegralPolynomial ((ordinaryRowPowerSeries ω).coeff n) := by
      rw [ordinaryRowPowerSeries, PowerSeries.coeff_mk, ite_eq_right hn.ne']
      exact integral_polynomial_cell_schur
        (hω.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))).1
    rw [rawIntegral, PowerSeries.coeff_mk, show ratMap (liftZ ((ordinaryRowPowerSeries ω).coeff n)) = _
      from map_liftZ hP]
    have hF : (emptyRowSeries ω).coeff n = normalizerRow ω ^ (n - 1) *
        (ordinaryRowPowerSeries ω).coeff n := by
      rw [emptyRowSeries, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk]
      change compositionMap ω (hPos (j : ℕ)) = _
      rw [hPos_pnat, compositionMap_X, modifiedGen, rowComposite_eq]
      change normalizerRow ω ^ (n - 1) * cellSchur (ω.compose (rowCells 0 (n : ℤ))) = _
      rw [ordinaryRowPowerSeries, PowerSeries.coeff_mk, ite_eq_right hn.ne']
    rw [hF, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

private theorem eval_residue_eq (S : Subfield (RF ℓ)) {p : ℕ}
    (f : MvPolynomial (Option (Fin p)) S) :
    laurentEval S (h ℓ) f =
      aeval (residueEvaluation (residueSeries (completeResidue (reduction ℓ)))) f := by
  have he (i : Fin p) :
      HahnSeries.ofPowerSeries ℤ (RF ℓ) (residue (h ℓ) p i) =
        residueSeries (completeResidue (reduction ℓ)) i := by
    apply congrArg (HahnSeries.ofPowerSeries ℤ (RF ℓ))
    apply PowerSeries.ext
    intro n
    rw [residue, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [h, completeResidue, Nat.cast_add, Nat.cast_mul]
  unfold laurentEval
  congr 2
  funext z
  cases z with
  | none => rfl
  | some i => exact he i

private theorem det_mem {A ι : Type*} [Field A] [Fintype ι] [DecidableEq ι]
    (S : Subfield A) (M : Matrix ι ι A) (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (S.intCast_mem _) (S.prod_mem fun j _ => hM (σ j) j)

private theorem cofactor_mem {A : Type*} [Field A] {v : ℕ}
    (S : Subfield A) (L : Matrix (Fin v) (Fin (v + 1)) A)
    (hL : ∀ i j, L i j ∈ S) (j : Fin (v + 1)) : leftCofactor L j ∈ S := by
  unfold leftCofactor
  exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
    (det_mem S _ fun i k => hL i (j.succAbove k))

private theorem prime_large_low {p s : ℕ} (hs : 0 < s) (hps : p ≤ s) {b : ℤ} (hb : b < p) :
    h ℓ b ∈ fixed ℓ p s := by
  intro a
  rcases a with _ | ⟨n, i⟩
  · change primeHall ℓ s (h ℓ b) = 0
    rw [reduced_hall_gen ℓ hs]
    change reduction ℓ (hallGen (R := ℤ) (b - s)) = 0
    rw [hallGen_of_neg (by omega), map_zero]
  · exact partial_low ℓ i hb

private theorem mixed_kills_chi {ω η : MarkedInner} (hω : ω.IsLegalNonempty)
    (hm : η.IsReadoutLegal) (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D)) {k : ℕ} (hk : 0 < k) :
    pDeriv (k * η.period.toNat) (ooChi ω) = 0 := by
  have hc : η.case.IsMixed := Or.inr hd
  have hl := mixed_readout_legal hm hc
  have hq : 0 < η.period.toNat := by have := hl.period_pos; omega
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hE : pDeriv (k * η.period.toNat) (cellSchur ω.E) = 0 := by
    rw [hinner, cellSchur_translate]
    exact mixed_period_derivative_zero hm hc hD hk
  have hxi : pDeriv (k * η.period.toNat) (xi ω) = 0 := by
    rw [xi, pDeriv_commute (Nat.mul_pos hk hq) hp, hE, map_zero]
  have hσ : pDeriv (k * η.period.toNat) (ooSigma ω) = 0 := by
    unfold ooSigma
    split <;> simp
  simp only [ooChi, Derivation.leibniz, hσ, hxi, smul_zero, add_zero]

private theorem chi_integral {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary) :
    IntegralPolynomial (ooChi ω) := by
  rw [ooChi_eq hω ho]
  exact integral_polynomial_mul (isPrimitiveIntegral_neg_one_pow _).1
    (integral_polynomial_mul (integral_polynomial_mul (normalizer_primitive hω).1
      (integral_polynomial_cell_schur hω.isSkew_hatMarkFin))
      (integral_polynomial_cell_schur hω.isSkew_hatMiddleFin))

private theorem normalized_modified {ω : MarkedInner} (hω : ω.IsLegal)
    {A θ χ : RF ℓ} (hA : A = reduction ℓ (liftZ (normalizerRow ω)))
    (hχ : χ = θ * A) (hχ₀ : χ ≠ 0) (hA₀ : A ≠ 0)
    {G : PowerSeries (RF ℓ)}
    (hraw : PowerSeries.map (reduction ℓ) (rawIntegral ω) = PowerSeries.rescale θ G) :
    (↑(reducedRowUnit ω (reduction ℓ) χ⁻¹) : PowerSeries (RF ℓ)) = PowerSeries.C A⁻¹ * G := by
  let U := PowerSeries.map (reduction ℓ) (integralRowSeries ω)
  have hnorm := congrArg (PowerSeries.map (reduction ℓ)) (raw_modified_series hω)
  rw [map_mul, PowerSeries.map_C, ← PowerSeries.rescale_map, ← hA, hraw,
    PowerSeries.rescale_rescale, ← hχ] at hnorm
  change PowerSeries.C A * U = PowerSeries.rescale χ G at hnorm
  have he := congrArg (PowerSeries.rescale χ⁻¹) hnorm
  rw [map_mul, PowerSeries.rescale_rescale, mul_inv_cancel₀ hχ₀,
    PowerSeries.rescale_one, RingHom.id_apply] at he
  have hc : PowerSeries.rescale χ⁻¹ (PowerSeries.C A) = PowerSeries.C A := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h'
    · simp [h']
    · rw [mul_zero]
  rw [hc] at he
  change PowerSeries.rescale χ⁻¹ U = _
  rw [← he, ← mul_assoc, ← map_mul PowerSeries.C, inv_mul_cancel₀ hA₀, map_one, one_mul]

/-- The four polynomial residue symbols of an actual final cut. Incoming and
cross symbols include the factor `t` clearing their negative powers. -/
def PrimeCutSymbols {p w v r d : ℕ} (s : ℕ) (B : FinalBetaCut p w v r (Fin d)) : Prop :=
  let S := primeFixedField ℓ p s
  let E := residueEval S (h ℓ)
  let lam := leftCofactor (B.leftBulk.left (h ℓ))
  let ρ₀ := leftCofactor (B.right (h ℓ))ᵀ
  ∃ (m : Matrix (Fin d) (Fin d) (MvPolynomial (Option (Fin p)) S))
    (a : Matrix (Fin d) Unit (MvPolynomial (Option (Fin p)) S))
    (b : Matrix Unit (Fin d) (MvPolynomial (Option (Fin p)) S))
    (c : Matrix Unit Unit (MvPolynomial (Option (Fin p)) S)),
    m.map E = B.leftBulk.bulk (h ℓ) ∧
    a.map E = (PowerSeries.X : PowerSeries (RF ℓ)) • contractedColumn (B.leftBulk.incoming (h ℓ)) lam ∧
    b.map E = (fun _ j => ∑ i, PowerSeries.C (ρ₀ i) * B.outgoingSymbol (h ℓ) i j) ∧
    c.map E = (PowerSeries.X : PowerSeries (RF ℓ)) • contractedCross
      (fun j => ∑ i, PowerSeries.C (ρ₀ i) * B.crossSymbol (h ℓ) i j) lam

private abbrev TransferData (ω : MarkedInner) (s : ℕ) : Prop :=
  let S := fixed ℓ ω.period.toNat s
  let χ := reduction ℓ (liftZ (ooChi ω))
  χ ∈ S ∧ χ ≠ 0 ∧
    ∃ (P Q : MvPolynomial (Option (Fin ω.period.toNat)) S),
      laurentEval S (h ℓ) Q ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ (RF ℓ) (↑(reducedRowUnit ω (reduction ℓ) χ⁻¹) :
        PowerSeries (RF ℓ)) = laurentEval S (h ℓ) P / laurentEval S (h ℓ) Q

set_option maxHeartbeats 1400000 in
private theorem transfer_data_from_cut {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : ∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta)
    (hAS : reduction ℓ (liftZ (normalizerRow ω)) ∈ primeFixedField ℓ ω.period.toNat s)
    (hθS : (-1 : RF ℓ) ^ d * ((B.leftBulk.bulk (h ℓ)).map PowerSeries.constantCoeff).det ∈
      primeFixedField ℓ ω.period.toNat s)
    (hSym : PrimeCutSymbols ℓ s B) : TransferData ℓ ω s := by
  let p := ω.period.toNat
  let S := fixed ℓ p s
  let χ := reduction ℓ (liftZ (ooChi ω))
  let A := reduction ℓ (liftZ (normalizerRow ω))
  let F := PowerSeries.map (reduction ℓ) (rawIntegral ω)
  let M := (B.leftBulk.bulk (h ℓ)).map PowerSeries.constantCoeff
  let θ := (-1 : RF ℓ) ^ d * M.det
  have hz (b : ℤ) (hb : b < 0) : h ℓ b = 0 := by
    change reduction ℓ (hallGen (R := ℤ) b) = 0
    rw [hallGen_of_neg hb, map_zero]
  have hM : M.det ≠ 0 := by
    have he : h ℓ = fun b => embP ℓ (hallGen (R := ZMod ℓ) b) := funext (reduce_gen ℓ)
    change ((B.leftBulk.bulk (h ℓ)).map PowerSeries.constantCoeff).det ≠ 0
    rw [he]
    exact B.symbol_constant_ne_zero (R := ZMod ℓ) (embP ℓ)
      (IsFractionRing.injective (PX ℓ) (RF ℓ)) hBr hBc
      (B.admissible_of_ranges hω hBr hBc (hrow 1) (hcol 1))
  have hθ₀ : θ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) hM
  have hA₀ : A ≠ 0 := reduced_primitive ℓ (normalizer_primitive hω.1)
  have hχ : χ = θ * A := by
    change reduction ℓ (liftZ (ooChi ω)) = _
    rw [lift_scale_product hω ho B hBr hBc hLr hLc hRr hRc hrow hcol, map_mul, map_scale]
  have hχ₀ : χ ≠ 0 := hχ.symm ▸ mul_ne_zero hθ₀ hA₀
  obtain ⟨m, a, b, c, hm, ha, hb, hc⟩ := hSym
  let A₀ : S := ⟨A, hAS⟩
  let θS : S := ⟨θ, hθS⟩
  have hF₀ : F.coeff 0 = A₀ := by
    change (PowerSeries.map (reduction ℓ) (rawIntegral ω)).coeff 0 = A
    rw [PowerSeries.coeff_map, rawIntegral, PowerSeries.coeff_mk, ordinaryRowPowerSeries,
      PowerSeries.coeff_mk, ite_eq_left rfl]
  have hsign : (((-1 : S) ^ r : S) : RF ℓ) = (-1 : RF ℓ) ^ r := by
    change S.subtype ((-1 : S) ^ r) = _
    rw [map_pow, map_neg, map_one]
  obtain ⟨P, Q, G, hG, hPQ, hQ₀⟩ :=
    rational_twoCapBoard S (h ℓ) (B.leftBulk.left (h ℓ)) (B.right (h ℓ))
      (B.leftBulk.bulk (h ℓ)) (B.leftBulk.incoming (h ℓ)) (B.outgoingSymbol (h ℓ))
      (B.crossSymbol (h ℓ)) (B.outgoingSymbol_coeff_zero (h ℓ)) hM
      m a b c hm ha hb hc ((-1 : S) ^ r) A₀ θS
      (by rw [Fintype.card_fin]) F hF₀ (fun n => by
        let P := (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2
        change F.coeff (n + 1) = _
        rw [show F.coeff (n + 1) = (Matrix.of (fun i j => h ℓ (P.xi i - P.zeta j))).det
          from reduced_raw_coeff ℓ hω.1 n]
        rw [B.det_of_ranges (h ℓ) hz n hBr hBc hLr hLc hRr hRc
          P.xi_strictAnti P.zeta_strictAnti (hrow n) (hcol n), hsign, Fintype.card_fin])
  obtain ⟨hQ, hR⟩ := laurent_fraction S (h ℓ) P Q G hPQ (hQ₀.trans_ne hM)
  have hmod := normalized_modified ℓ hω.1 (A := A) (θ := θ) (χ := χ) rfl hχ hχ₀ hA₀ hG
  have hχS : χ ∈ S := hχ ▸ S.mul_mem hθS hAS
  refine ⟨hχS, hχ₀, MvPolynomial.C A₀⁻¹ * P, Q, hQ, ?_⟩
  have hC : laurentEval S (h ℓ)
      (MvPolynomial.C A₀⁻¹ : MvPolynomial (Option (Fin p)) S) = HahnSeries.C A⁻¹ := by
    rw [laurentEval, aeval_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C]
    rfl
  change HahnSeries.ofPowerSeries ℤ (RF ℓ) (↑(reducedRowUnit ω (reduction ℓ) χ⁻¹) :
    PowerSeries (RF ℓ)) =
      laurentEval S (h ℓ) (MvPolynomial.C A₀⁻¹ * P) / laurentEval S (h ℓ) Q
  rw [hmod, map_mul, HahnSeries.ofPowerSeries_C, hR, map_mul, hC, mul_div_assoc]

set_option maxHeartbeats 1400000 in
private theorem transfer_data {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s : ℕ} (hs : 0 < s)
    (hctx : ω.period.toNat ≤ s ∨
      ∃ (η : MarkedInner) (D : Diagram) (u : ℤ × ℤ), η.IsReadoutLegal ∧ η.case = .d ∧
        IsConnectedSkew D ∧ ω.E = translate u (η.compose D) ∧ η.period.toNat ∣ s) :
    TransferData ℓ ω s := by
  let p := ω.period.toNat
  let S := fixed ℓ p s
  let χ := reduction ℓ (liftZ (ooChi ω))
  let A := reduction ℓ (liftZ (normalizerRow ω))
  obtain ⟨v, r, d, B, hBr, hBc, hLr, hLc, hRr, hRc, hrow, hcol⟩ := exists_final_beta_cut hω ho
  let M := (B.leftBulk.bulk (h ℓ)).map PowerSeries.constantCoeff
  let θ := (-1 : RF ℓ) ^ d * M.det
  have hw := width_lt_period hω
  have hz (b : ℤ) (hb : b < 0) : h ℓ b = 0 := by
    change reduction ℓ (hallGen (R := ℤ) b) = 0
    rw [hallGen_of_neg hb, map_zero]
  have hA₀ : A ≠ 0 := reduced_primitive ℓ (normalizer_primitive hω.1)
  have hχ : χ = θ * A := by
    change reduction ℓ (liftZ (ooChi ω)) = _
    rw [lift_scale_product hω ho B hBr hBc hLr hLc hRr hRc hrow hcol, map_mul, map_scale]
  have hfixed : A ∈ S ∧ θ ∈ S ∧
      (∀ j, leftCofactor (B.leftBulk.left (h ℓ)) j ∈ S) ∧
      (∀ i, leftCofactor (B.right (h ℓ))ᵀ i ∈ S) ∧
      ∀ b ≤ (ω.width : ℤ), h ℓ b ∈ S := by
    rcases hctx with hpS | ⟨η, D, u, hm, hd, hD, hinner, hqs⟩
    · have hlow (b : ℤ) (hb : b < p) : h ℓ b ∈ S := prime_large_low ℓ hs hpS hb
      refine ⟨row_normalizer_mem ℓ hω (hw.trans_le hpS), ?_, ?_, ?_, ?_⟩
      · apply S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
        apply det_mem
        intro x y
        change PowerSeries.constantCoeff (B.leftBulk.bulk (h ℓ) x y) ∈ S
        simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, offset,
          PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add]
        exact hlow _ (by have := (B.leftBulk.bulkRows x).isLt; omega)
      · intro j
        apply cofactor_mem
        intro x y
        exact hlow _ (by have := (B.leftBulk.leftRows x).isLt; omega)
      · intro j
        apply cofactor_mem
        intro x y
        exact hlow _ (by have := (B.rightRows y).isLt; omega)
      · exact fun b hb => hlow b (by omega)
    · have hq := (mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)).period_toNat_cast
      have hwq := MixedWidth.positive_width_lt_of_mixed_d hω ho hm hd hD u hinner
      obtain ⟨k, hk⟩ := hqs
      have hk₀ : 0 < k := by
        by_contra! hh
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hk' : s = k * η.period.toNat := by rw [hk, Nat.mul_comm]
      have hqS : η.period.toNat ≤ s := by rw [hk]; exact Nat.le_mul_of_pos_right _ hk₀
      have hAS : A ∈ S := row_normalizer_mem ℓ hω (by omega)
      have hθS : θ ∈ S := by
        intro z
        rcases z with _ | ⟨n, i⟩
        · let T := fixedField (K := ZMod ℓ) (A := RF ℓ) (fun _ : Unit => primeHall ℓ s)
          have hχT : χ ∈ T := by
            intro t
            change primeHall ℓ s (reduction ℓ (liftZ (ooChi ω))) = 0
            rw [hk']
            exact prime_hall_kills_lift ℓ (chi_integral hω.1 ho)
              (mixed_kills_chi hω hm hd hD u hinner hk₀)
          have hAT : A ∈ T := fun _ => hAS none
          have hdiv : θ = χ / A := (eq_div_iff hA₀).mpr hχ.symm
          change primeHall ℓ s θ = 0
          rw [hdiv]
          exact (T.div_mem hχT hAT) ()
        · let T := fixedField (K := ZMod ℓ) (A := RF ℓ) (fun _ : Unit => freshPartial ℓ p n i)
          have hMT : M.det ∈ T := by
            apply det_mem
            intro x y t
            change freshPartial ℓ p n i (PowerSeries.constantCoeff (B.leftBulk.bulk (h ℓ) x y)) = 0
            simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, offset,
              PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add]
            exact partial_low ℓ i (by have := (B.leftBulk.bulkRows x).isLt; omega)
          exact (T.mul_mem (T.pow_mem (T.neg_mem T.one_mem) _) hMT) ()
      refine ⟨hAS, hθS, B.mixed_caps_mem_fixedField hω hm hd hD u hinner hwq (hrow 0)
        (h ℓ) hz (family ℓ p s) ?_⟩
      rintro (_ | ⟨n, i⟩)
      · refine Or.inr ⟨k, hk₀, fun b => ?_⟩
        change primeHall ℓ s (h ℓ b) = _
        rw [reduced_hall_gen ℓ hs, hk', Nat.cast_mul, hq]
      · exact Or.inl fun _ hb => partial_low ℓ i hb
  obtain ⟨hAS, hθS, hlam, hrho, hlow⟩ := hfixed
  exact transfer_data_from_cut ℓ hω ho B hBr hBc hLr hLc hRr hRc hrow hcol hAS hθS
    (B.residue_symbols S (h ℓ) hw hz hlam hrho hlow (B.retain_high_rows_of_ranges hω ho hrow))

private theorem ordinary_series_rotate {ω : MarkedInner} (hω : ω.IsLegal) :
    integralRowSeries ω.rotate = integralRowSeries ω := by
  have hA : normalizerRow ω.rotate = normalizerRow ω := by
    simp [normalizerRow, MarkedInner.rotate, MarkedInner.upper, cellSchur_rotate, cellSchur_translate]
  have hF : emptyRowSeries ω.rotate = emptyRowSeries ω := by
    apply PowerSeries.ext
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [empty_row_series_constant, empty_row_series_constant]
    · let j : ℕ+ := ⟨n, hn⟩
      have hD : IsConnectedSkew (rowCells 0 (n : ℤ)) := isConnectedSkew_rowCells (by omega)
      simp only [emptyRowSeries, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk]
      change compositionMap ω.rotate (hPos (j : ℕ)) = compositionMap ω (hPos (j : ℕ))
      rw [hPos_pnat, compositionMap_X, compositionMap_X, modifiedGen, modifiedGen,
        rowComposite_eq, rowComposite_eq, hA]
      exact congrArg (normalizerRow ω ^ (n - 1) * ·)
        (cellSchur_compose_eq_rotate_compose hω hD hD rfl).symm
  rw [integralRowSeries, integralRowSeries, hF]

private theorem chi_rotate (ω : MarkedInner) : ooChi ω.rotate = ooChi ω := by
  have hσ : ooSigma ω.rotate = ooSigma ω := by
    cases ac : ω.case <;> simp [ooSigma, rotate_case, ac, AttachCase.rotate]
  simp only [ooChi, hσ, xi, period_rotate, rotate_E, cellSchur_rotate]

private theorem unit_rotate {ω : MarkedInner} (hω : ω.IsLegal) (τ : RF ℓ) :
    reducedRowUnit ω.rotate (reduction ℓ) τ = reducedRowUnit ω (reduction ℓ) τ := by
  apply Units.ext
  change PowerSeries.rescale τ (PowerSeries.map (reduction ℓ) (integralRowSeries ω.rotate)) =
    PowerSeries.rescale τ (PowerSeries.map (reduction ℓ) (integralRowSeries ω))
  rw [ordinary_series_rotate hω]

private def assemble (ω : MarkedInner) (s : ℕ) (χ : RF ℓ)
    (hχS : χ ∈ fixed ℓ ω.period.toNat s) (hχ₀ : χ ≠ 0)
    (hCov : reduction ℓ (liftZ (ooChi ω)) ≠ 0)
    (P Q : MvPolynomial (Option (Fin ω.period.toNat)) (fixed ℓ ω.period.toNat s))
    (hQ : laurentEval (fixed ℓ ω.period.toNat s) (h ℓ) Q ≠ 0)
    (hF : HahnSeries.ofPowerSeries ℤ (RF ℓ)
        (↑(reducedRowUnit ω (reduction ℓ) χ⁻¹) : PowerSeries (RF ℓ)) =
        laurentEval (fixed ℓ ω.period.toNat s) (h ℓ) P /
          laurentEval (fixed ℓ ω.period.toNat s) (h ℓ) Q) :
    PrimeTransfer ω ℓ s :=
  { K := fixed ℓ ω.period.toNat s
    A := RF ℓ
    reduction := reduction ℓ
    hall := derivationOverFixedField (K := ZMod ℓ) (A := RF ℓ) (family ℓ ω.period.toNat s) none
    scale := χ⁻¹
    scale_ne_zero := inv_ne_zero hχ₀
    covariance_ne_zero := hCov
    scale_fixed := (fixed ℓ ω.period.toNat s).inv_mem hχS none
    hall_compatible := primeHall_compatible ℓ s
    partials := fun n i => derivationOverFixedField (K := ZMod ℓ) (A := RF ℓ)
      (family ℓ ω.period.toNat s) (some (n, i))
    partial_on_residue := partial_residue ℓ
    numerator := P
    denominator := Q
    denominator_ne_zero := by rwa [eval_residue_eq ℓ] at hQ
    presentation := by rwa [eval_residue_eq ℓ, eval_residue_eq ℓ] at hF }

/-- Assemble the actual prime transfer from fixed residue symbols and the
fixed normalizer and scale of the supplied final cut. The denominator,
nonzero scale, and signed alignment are derived from the beta ranges. -/
theorem positive_prime_transfer_of_cut_symbols {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : ∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta)
    (hAS : reduction ℓ (liftZ (normalizerRow ω)) ∈ primeFixedField ℓ ω.period.toNat s)
    (hθS : reduction ℓ (integralScale B) ∈ primeFixedField ℓ ω.period.toNat s)
    (hSym : PrimeCutSymbols ℓ s B) : Nonempty (PrimeTransfer ω ℓ s) := by
  rw [map_scale] at hθS
  obtain ⟨hχ, hχ₀, P, Q, hQ, hF⟩ :=
    transfer_data_from_cut ℓ hω ho B hBr hBc hLr hLc hRr hRc hrow hcol hAS hθS hSym
  exact ⟨assemble ℓ ω s _ hχ hχ₀ hχ₀ P Q hQ hF⟩

/-- Concrete positive-width prime transfer when the harmonic is not below
the ordinary period. All low entries are fixed directly. -/
theorem positive_prime_transfer_of_period_le {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s : ℕ} (hps : ω.period.toNat ≤ s) :
    Nonempty (PrimeTransfer ω ℓ s) := by
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  obtain ⟨hχ, hχ₀, P, Q, hQ, hF⟩ := transfer_data ℓ hω ho (hp.trans_le hps) (Or.inl hps)
  exact ⟨assemble ℓ ω s _ hχ hχ₀ hχ₀ P Q hQ hF⟩

/-- Concrete positive-width prime transfer from an actual landed mixed
chart. Both orientations of the mixed chart are admitted; rotation does
not replace the supplied ordinary row map. -/
theorem positive_prime_transfer_of_landed {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {q s : ℕ} (hland : HasMixedChartAt ω.E q)
    (hs : 0 < s) (hqs : q ∣ s) : Nonempty (PrimeTransfer ω ℓ s) := by
  obtain ⟨η, D, u, hm, hc, hD, hinner, hq⟩ := MixedWidth.exists_readout_of_landed hland
  have hl := mixed_readout_legal hm hc
  have hqd : η.period.toNat ∣ s := hq.symm ▸ hqs
  have hh :
      let S := fixed ℓ ω.period.toNat s
      let χ := reduction ℓ (liftZ (ooChi ω))
      χ ∈ S ∧ χ ≠ 0 ∧
        ∃ (P Q : MvPolynomial (Option (Fin ω.period.toNat)) S),
          laurentEval S (h ℓ) Q ≠ 0 ∧
          HahnSeries.ofPowerSeries ℤ (RF ℓ) (↑(reducedRowUnit ω (reduction ℓ) χ⁻¹) :
            PowerSeries (RF ℓ)) = laurentEval S (h ℓ) P / laurentEval S (h ℓ) Q := by
    rcases hc with hc | hd
    · have hω' : ω.rotate.IsLegalNonempty := ⟨isLegal_rotate hω.1, rotate_W_nonempty hω.2⟩
      have ho' : ω.rotate.IsOrdinary := fun h' => ho ((isMixed_rotate_iff ω).mp h')
      have hinner' : ω.rotate.E = translate (-u) (η.rotate.compose (SkewGluing.rotate D)) := by
        rw [rotate_E, hinner, rotate_translate_eq, rotate_compose hD.2.1]
      have hq' : η.rotate.period.toNat ∣ s := by simpa only [period_rotate] using hqd
      have hh := transfer_data ℓ hω' ho' hs (Or.inr
        ⟨η.rotate, SkewGluing.rotate D, -u, (isLegal_rotate hl).readoutLegal, rotate_case_d hc,
          isConnectedSkew_rotate hD, hinner', hq'⟩)
      simpa only [TransferData, period_rotate, chi_rotate, unit_rotate ℓ hω.1] using! hh
    · exact transfer_data ℓ hω ho hs (Or.inr ⟨η, D, u, hm, hd, hD, hinner, hqd⟩)
  obtain ⟨hχ, hχ₀, P, Q, hQ, hF⟩ := hh
  exact ⟨assemble ℓ ω s _ hχ hχ₀ hχ₀ P Q hQ hF⟩

end
end SkewPeriodComparison.PositivePrimeTransfer
