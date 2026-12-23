-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryPrimeTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryPrimeTransfer.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryPrimeTransfer.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryTransferActions
import SkewPeriodComparison.HallIntegralLift

/-!
# Prime-field ordinary transfer

The integral width-zero beta board is reduced before inverting its middle
symbol. The Hall shift and the fresh coordinate partials are defined on the
resulting complete-variable fraction field, not reduced from characteristic
zero rational functions.
-/

namespace SkewPeriodComparison.OrdinaryPrimeTransfer

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open OrdinaryTransfer HallIntegralLift EmptySourceMixed HallTail MvPolynomial Matrix
open scoped BigOperators Matrix

noncomputable section

section FractionActions

variable (R : Type*) [Field R]

private abbrev Poly := MvPolynomial ℕ+ R
private abbrev Frac := FractionRing (Poly R)
private abbrev Jet := TrivSqZeroExt (Frac R) (Frac R)

local instance fracField : Field (Frac R) := FractionRing.field (Poly R)
local instance fracScalar : Algebra R (Frac R) := inferInstanceAs (Algebra R (FractionRing (Poly R)))
local instance : Module R (Frac R) := Algebra.toModule
local instance : Module (Frac R) (Frac R) := Semiring.toModule

private abbrev embedP : Poly R →+* Frac R := algebraMap (Poly R) (Frac R)

private theorem embedP_C (c : R) : embedP R (C c) = algebraMap R (Frac R) c := rfl

private theorem poly_smul (f : Poly R) (x : Frac R) : f • x = embedP R f * x :=
  Algebra.smul_def f x

private def polyJet (D : Derivation R (Poly R) (Poly R)) : Poly R →+* Jet R where
  toFun f := TrivSqZeroExt.inl (embedP R f) + TrivSqZeroExt.inr (embedP R (D f))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp [poly_smul]
  map_mul' f g := by
    ext <;> simp [poly_smul, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

private theorem polyJet_fst (D : Derivation R (Poly R) (Poly R)) (f : Poly R) :
    (polyJet R D f).fst = embedP R f := by simp [polyJet]

private theorem polyJet_units (D : Derivation R (Poly R) (Poly R)) (s : nonZeroDivisors (Poly R)) :
    IsUnit (polyJet R D s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polyJet_fst, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff (embedP R) (IsFractionRing.injective (Poly R) (Frac R))).mpr
    (nonZeroDivisors.ne_zero s.property)

private def fracJet (D : Derivation R (Poly R) (Poly R)) : Frac R →+* Jet R :=
  IsLocalization.lift (polyJet_units R D)

private theorem fracJet_embed (D : Derivation R (Poly R) (Poly R)) (f : Poly R) :
    fracJet R D (embedP R f) = polyJet R D f := IsLocalization.lift_eq (polyJet_units R D) f

private theorem fracJet_fst (D : Derivation R (Poly R) (Poly R)) (x : Frac R) :
    (fracJet R D x).fst = x := by
  let J := (TrivSqZeroExt.fstHom (Frac R) (Frac R) (Frac R)).toRingHom
  have he : J.comp (fracJet R D) = RingHom.id (Frac R) := by
    refine IsFractionRing.ringHom_ext (A := Poly R) (K := Frac R) (L := Frac R)
      (f1 := J.comp (fracJet R D)) (f2 := RingHom.id (Frac R)) ?_
    intro f
    change (fracJet R D (embedP R f)).fst = embedP R f
    rw [fracJet_embed, polyJet_fst]
  exact DFunLike.congr_fun he x

private def fracDeriv (D : Derivation R (Poly R) (Poly R)) : Derivation R (Frac R) (Frac R) :=
  Derivation.mk'
    { toFun x := (fracJet R D x).snd
      map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' a x := by
        simp only [RingHom.id_apply]
        have he : fracJet R D (algebraMap R (Frac R) a) =
            TrivSqZeroExt.inl (algebraMap R (Frac R) a) := by
          rw [← embedP_C, fracJet_embed]
          simp [polyJet]
        have hs (y : Frac R) : a • y = algebraMap R (Frac R) a * y := by
          exact @Algebra.smul_def R (Frac R) _ _ (fracScalar R) a y
        rw [hs, hs]
        rw [map_mul, he, TrivSqZeroExt.snd_mul]
        simp [smul_eq_mul] }
    (fun x y => by
      change (fracJet R D (x * y)).snd = x • (fracJet R D y).snd + y • (fracJet R D x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, fracJet_fst, fracJet_fst]
      simp [smul_eq_mul, mul_comm])

@[simp]
private theorem fracDeriv_embed (D : Derivation R (Poly R) (Poly R)) (f : Poly R) :
    fracDeriv R D (embedP R f) = embedP R (D f) := by
  change (fracJet R D (embedP R f)).snd = _
  rw [fracJet_embed]
  simp [polyJet, poly_smul]

end FractionActions

section Prime

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Rational functions in the actual complete variables over the prime field. -/
abbrev ReducedField := FractionRing (MvPolynomial ℕ+ (ZMod ℓ))

local instance reducedFieldInst : Field (ReducedField ℓ) := FractionRing.field (MvPolynomial ℕ+ (ZMod ℓ))
local instance reducedScalar : Algebra (ZMod ℓ) (ReducedField ℓ) :=
  inferInstanceAs (Algebra (ZMod ℓ) (FractionRing (MvPolynomial ℕ+ (ZMod ℓ))))
local instance : Module (ZMod ℓ) (ReducedField ℓ) := Algebra.toModule
local instance : Module (ReducedField ℓ) (ReducedField ℓ) := Semiring.toModule

/-- Reduce the integer coefficients, then embed the reduced polynomial ring. -/
def reduction : IntegralComplete →+* ReducedField ℓ :=
  (embedP (ZMod ℓ)).comp (MvPolynomial.map (Int.castRingHom (ZMod ℓ)))

private theorem map_hallGen' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℤ) :
    MvPolynomial.map f (hallGen (R := R) j) = hallGen (R := S) j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [hallGen_of_neg h, hallGen_of_neg h, map_zero]
  · simp [hallGen]
  · let i : ℕ+ := ⟨j.toNat, by omega⟩
    have hi : ((i : ℕ) : ℤ) = j := Int.toNat_of_nonneg h.le
    rw [← hi, hallGen_coe, hallGen_coe, map_X]

private theorem integralHH_eq_hallGen (b : ℤ) : CornerGluing.integralHH b = hallGen (R := ℤ) b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [CornerGluing.integralHH, ite_eq_left hb, hallGen_of_neg hb]
  · simp [CornerGluing.integralHH, CornerGluing.hExp, hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, CornerGluing.integralHH_pnat, hallGen_coe]

private theorem ratMap_hallGen (b : ℤ) : ratMap (hallGen (R := ℤ) b) = hh b := by
  rw [← integralHH_eq_hallGen]
  exact CornerGluing.map_integralHH b

private theorem reduce_hallGen (b : ℤ) :
    reduction ℓ (hallGen (R := ℤ) b) = embedP (ZMod ℓ) (hallGen (R := ZMod ℓ) b) := by
  simp [reduction, map_hallGen']

/-- The genuine Hall shift acting on the reduced rational field. -/
def primeHall (s : ℕ) : Derivation (ZMod ℓ) (ReducedField ℓ) (ReducedField ℓ) :=
  fracDeriv (ZMod ℓ) (hallDerivationR (R := ZMod ℓ) s)

/-- Reduction commutes with the whole integral Hall derivation. -/
theorem primeHall_compatible (s : ℕ) (P : IntegralComplete) :
    reduction ℓ (hallDerivationR (R := ℤ) s P) = primeHall ℓ s (reduction ℓ P) := by
  change embedP (ZMod ℓ) (MvPolynomial.map _ (hallDerivationR s P)) =
    fracDeriv (ZMod ℓ) (hallDerivationR s) (embedP (ZMod ℓ) (MvPolynomial.map _ P))
  rw [fracDeriv_embed]
  apply congrArg (embedP (ZMod ℓ))
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u j hu =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_X, hu,
      hallDerivationR_X, map_hallGen']

private theorem primeHall_hh {s : ℕ} (hs : 0 < s) (b : ℤ) :
    primeHall ℓ s (reduction ℓ (hallGen (R := ℤ) b)) = reduction ℓ (hallGen (R := ℤ) (b - s)) := by
  rw [← primeHall_compatible, hallDerivationR_hallGen hs]

/-- The original complete-generator partial on the reduced rational field. -/
def primePartial (j : ℕ+) : Derivation (ZMod ℓ) (ReducedField ℓ) (ReducedField ℓ) :=
  fracDeriv (ZMod ℓ) (MvPolynomial.pderiv j)

omit [Fact ℓ.Prime] in
private theorem pderiv_hallGen (j : ℕ+) (b : ℤ) :
    MvPolynomial.pderiv j (hallGen (R := ZMod ℓ) b) = if b = ((j : ℕ) : ℤ) then 1 else 0 := by
  have hp : (0 : ℤ) < (j : ℕ) := by exact_mod_cast j.pos
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hallGen_of_neg hb, show b ≠ ((j : ℕ) : ℤ) by omega]
  · simp [hallGen, show (0 : ℤ) ≠ ((j : ℕ) : ℤ) by omega]
  · let a : ℕ+ := ⟨b.toNat, by omega⟩
    have ha : ((a : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← ha, hallGen_coe]
    have he : a = j ↔ ((a : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by
      constructor
      · exact fun e => congrArg (fun t : ℕ+ => ((t : ℕ) : ℤ)) e
      · exact fun x => PNat.eq (Int.natCast_inj.mp x)
    by_cases h : a = j
    · rw [ite_eq_left (he.mp h), h, MvPolynomial.pderiv_X_self]
    · rw [ite_eq_right (fun e => h (he.mpr e)), MvPolynomial.pderiv_X_of_ne h]

private theorem primePartial_hh (j : ℕ+) (b : ℤ) :
    primePartial ℓ j (reduction ℓ (hallGen (R := ℤ) b)) =
      if b = ((j : ℕ) : ℤ) then 1 else 0 := by
  rw [reduce_hallGen, primePartial, fracDeriv_embed, pderiv_hallGen]
  split_ifs <;> simp

private def partialAt {p : ℕ} (n : ℕ) (i : Fin p) :
    Derivation (ZMod ℓ) (ReducedField ℓ) (ReducedField ℓ) :=
  if hn : 0 < n then primePartial ℓ (OrdinaryTransferActions.freshIndex ⟨n, hn⟩ i) else 0

private theorem partialAt_residue {p : ℕ} (n : ℕ) (i : Fin p) (m : ℕ) (j : Fin p) (hn : 0 < n) :
    partialAt ℓ n i (completeResidue (reduction ℓ) m j) = if m = n ∧ j = i then 1 else 0 := by
  let a : ℕ+ := ⟨n, hn⟩
  rw [partialAt, dite_eq_left hn, completeResidue, primePartial_hh]
  change (if (((m * p + j.val : ℕ) : ℤ) = (OrdinaryTransferActions.freshIndex a i : ℕ))
    then (1 : ReducedField ℓ) else 0) = _
  have he : (((m * p + j.val : ℕ) : ℤ) = (OrdinaryTransferActions.freshIndex a i : ℕ)) ↔
      m = n ∧ j = i := by
    rw [Int.natCast_inj, OrdinaryTransferActions.freshIndex_val]
    change m * p + j.val = n * p + i.val ↔ _
    constructor
    · intro h
      have hi : j.val = i.val := by
        have hmod := congrArg (fun u : ℕ => u % p) h
        simpa [Nat.mul_comm m p, Nat.mul_comm n p, Nat.mod_eq_of_lt i.isLt,
          Nat.mod_eq_of_lt j.isLt] using hmod
      have hm : m * p = n * p := by omega
      exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) hm, Fin.ext hi⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [he]

private def family (p s : ℕ) : Option (ℕ × Fin p) →
    Derivation (ZMod ℓ) (ReducedField ℓ) (ReducedField ℓ)
  | none => primeHall ℓ s
  | some (n, i) => partialAt ℓ n i

private def fixed (p s : ℕ) : Subfield (ReducedField ℓ) :=
  fixedField (K := ZMod ℓ) (A := ReducedField ℓ) (family ℓ p s)

private def hred (b : ℤ) : ReducedField ℓ := reduction ℓ (hallGen (R := ℤ) b)

private theorem hred_neg {b : ℤ} (hb : b < 0) : hred ℓ b = 0 := by
  rw [hred, hallGen_of_neg hb, map_zero]

private theorem hred_zero : hred ℓ 0 = 1 := by simp [hred, hallGen]

private theorem partialAt_low {p : ℕ} (n : ℕ) (i : Fin p) {b : ℤ} (hb : b < p) :
    partialAt ℓ n i (hred ℓ b) = 0 := by
  by_cases hn : 0 < n
  · let a : ℕ+ := ⟨n, hn⟩
    rw [partialAt, dite_eq_left hn, hred, primePartial_hh]
    change (if b = ((OrdinaryTransferActions.freshIndex a i : ℕ) : ℤ)
      then (1 : ReducedField ℓ) else 0) = 0
    rw [OrdinaryTransferActions.freshIndex_val]
    change (if b = ((n * p + i.val : ℕ) : ℤ) then (1 : ReducedField ℓ) else 0) = 0
    apply ite_eq_right
    have hm : p ≤ n * p := by
      simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ n from hn)
    have hm' : (p : ℤ) ≤ ((n * p : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast
    omega
  · simp [partialAt, hn]

private theorem integral_positive_coeff {ω : MarkedInner} (he : ω.IsLegalEmpty) (n : ℕ) :
    let P := (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2
    (integralRowSeries ω).coeff (n + 1) = CornerGluing.integralBetaDet P.xi P.zeta := by
  let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let P := (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2
  have hD : IsConnectedSkew (rowCells 0 ((n + 1 : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by omega)
  have hF := he.1.isConnectedSkew_compose hD
  change (integralRowSeries ω).coeff (j : ℕ) = CornerGluing.integralBetaDet P.xi P.zeta
  apply map_intCast_injective
  change ratMap ((integralRowSeries ω).coeff (j : ℕ)) =
    ratMap (CornerGluing.integralBetaDet P.xi P.zeta)
  have heq := congrArg (PowerSeries.coeff (j : ℕ)) (integral_row_map he)
  rw [PowerSeries.coeff_map] at heq
  change ratMap ((integralRowSeries ω).coeff (j : ℕ)) = _ at heq
  rw [heq, empty_row_series_coeff he j, rowComposite_eq]
  change cellSchur (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))) =
    MvPolynomial.map (Int.castRingHom ℚ) (CornerGluing.integralBetaDet P.xi P.zeta)
  rw [cellSchur_of_isConnectedSkew hF, CornerGluing.map_integralBetaDet]
  rfl

private theorem integral_constant_coeff (ω : MarkedInner) : (integralRowSeries ω).coeff 0 = 1 := by
  rw [integralRowSeries, PowerSeries.coeff_mk, empty_row_series_constant]
  exact map_intCast_injective (by rw [map_liftZ integral_polynomial_one, map_one])

private theorem reduced_scale_eq {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    reduction ℓ (liftZ (ooChi ω)) =
      (-1 : ReducedField ℓ) ^ (cellProfile ω.E).1 *
        (((emptyProfileCut he).bulk (hred ℓ)).map PowerSeries.constantCoeff).det := by
  let B := emptyProfileCut he
  let M : Matrix (Fin (cellProfile ω.E).1) (Fin (cellProfile ω.E).1) IntegralComplete :=
    Matrix.of fun i j => hallGen (R := ℤ)
      (((B.bulkRows i).val : ℤ) - (B.bulkCols j).val)
  let P : IntegralComplete := (-1) ^ (cellProfile ω.E).1 * M.det
  have hM (i j : Fin (cellProfile ω.E).1) :
      ∀ b : ℤ, ratMap (hallGen (R := ℤ) b) = hallGen (R := ℚ) b := by
    intro b
    rw [← map_hallGen' (Int.castRingHom ℚ) b]
    rfl
  have hP : ooChi ω = ratMap P := by
    rw [emptyProfileCut_scale he]
    simp only [P, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
    congr 2
    apply Matrix.ext
    intro i j
    exact (hM i j _).symm
  rw [hP]
  change reduction ℓ (liftZ (MvPolynomial.map (Int.castRingHom ℚ) P)) = _
  rw [liftZ_map]
  simp only [P, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  apply Matrix.ext
  intro i j
  change hred ℓ (((B.bulkRows i).val : ℤ) - (B.bulkCols j).val) =
    PowerSeries.constantCoeff (B.bulk (hred ℓ) i j)
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, offset,
    PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add]

private theorem rescale_cancel {A : Type*} [Field A] {θ : A} (hθ : θ ≠ 0)
    {F G : PowerSeries A} (h : F = PowerSeries.rescale θ G) :
    PowerSeries.rescale θ⁻¹ F = G := by
  rw [h, PowerSeries.rescale_rescale, mul_inv_cancel₀ hθ, PowerSeries.rescale_one, RingHom.id_apply]

private theorem eval_eq (S : Subfield (ReducedField ℓ)) {p : ℕ}
    (P : MvPolynomial (Option (Fin p)) S) :
    laurentEval S (hred ℓ) P =
      aeval (residueEvaluation (residueSeries (completeResidue (reduction ℓ)))) P := by
  have he (i : Fin p) :
      HahnSeries.ofPowerSeries ℤ (ReducedField ℓ) (residue (hred ℓ) p i) =
        residueSeries (completeResidue (reduction ℓ)) i := by
    apply congrArg (HahnSeries.ofPowerSeries ℤ (ReducedField ℓ))
    apply PowerSeries.ext
    intro n
    rw [residue, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [hred, completeResidue, Nat.cast_add, Nat.cast_mul]
  unfold laurentEval
  congr 2
  funext z
  cases z with
  | none => rfl
  | some i => exact he i

private theorem fixed_coefficients_of_period_le {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {s : ℕ} (hps : ω.period.toNat ≤ s) :
    let B := emptyProfileCut he
    (-1 : ReducedField ℓ) ^ (cellProfile ω.E).1 *
      ((B.bulk (hred ℓ)).map PowerSeries.constantCoeff).det ∈ fixed ℓ ω.period.toNat s ∧
    ∀ j, leftCofactor (B.left (hred ℓ)) j ∈ fixed ℓ ω.period.toNat s := by
  have hp := period_toNat_pos_of_empty he
  let B := emptyProfileCut he
  have hcof (j : Fin ((cellProfile ω.E).1 + 1)) :
      leftCofactor (B.left (hred ℓ)) j ∈ fixed ℓ ω.period.toNat s := by
    apply B.cap_minors_mem_fixedField _ _ (fun _ => hred_neg ℓ) _ j
    rintro (_ | ⟨n, i⟩)
    · left
      intro b hb
      change primeHall ℓ s (hred ℓ b) = 0
      rw [hred, primeHall_hh ℓ (hp.trans_le hps), hallGen_of_neg (by omega), map_zero]
    · exact Or.inl fun _ hb => partialAt_low ℓ n i hb
  exact ⟨by rw [emptyProfileCut_scale_eq_leftCofactor he]; exact hcof _, hcof⟩

private abbrev HorizontalPresentation (ω : MarkedInner) (s : ℕ) : Prop :=
  let p := ω.period.toNat
  let S := fixed ℓ p s
  let θ := reduction ℓ (liftZ (ooChi ω))
  θ ∈ S ∧ θ ≠ 0 ∧
  ∃ (P Q : MvPolynomial (Option (Fin p)) S),
    laurentEval S (hred ℓ) Q ≠ 0 ∧
    HahnSeries.ofPowerSeries ℤ (ReducedField ℓ) (↑(reducedRowUnit ω (reduction ℓ) θ⁻¹) :
      PowerSeries (ReducedField ℓ)) =
      laurentEval S (hred ℓ) P / laurentEval S (hred ℓ) Q

set_option maxHeartbeats 1200000 in
private theorem horizontal_normalized {ω : MarkedInner} (he : ω.IsLegalEmpty) {s : ℕ}
    (hfixed :
      let B := emptyProfileCut he
      (-1 : ReducedField ℓ) ^ (cellProfile ω.E).1 *
        ((B.bulk (hred ℓ)).map PowerSeries.constantCoeff).det ∈ fixed ℓ ω.period.toNat s ∧
      ∀ j, leftCofactor (B.left (hred ℓ)) j ∈ fixed ℓ ω.period.toNat s) :
    HorizontalPresentation ℓ ω s := by
  let p := ω.period.toNat
  let S := fixed ℓ p s
  let B := emptyProfileCut he
  let h := hred ℓ
  let θ := reduction ℓ (liftZ (ooChi ω))
  let F := PowerSeries.map (reduction ℓ) (integralRowSeries ω)
  have hθ : θ = (-1 : ReducedField ℓ) ^ (cellProfile ω.E).1 *
      ((B.bulk h).map PowerSeries.constantCoeff).det := reduced_scale_eq ℓ he
  have hM : ((B.bulk h).map PowerSeries.constantCoeff).det ≠ 0 := by
    have hh : h = fun b => embedP (ZMod ℓ) (hallGen (R := ZMod ℓ) b) :=
      funext (reduce_hallGen ℓ)
    rw [hh]
    exact
      emptyProfileCut_symbol_constant_ne_zero (R := ZMod ℓ) he (embedP (ZMod ℓ))
        (IsFractionRing.injective (Poly (ZMod ℓ)) (ReducedField ℓ))
  have hθS : θ ∈ S := hθ ▸ hfixed.1
  have hθ₀ : θ ≠ 0 := hθ ▸ mul_ne_zero (pow_ne_zero _ (by simp)) hM
  let lam : Fin ((cellProfile ω.E).1 + 1) → S := fun j =>
    ⟨leftCofactor (B.left h) j, hfixed.2 j⟩
  let θS : S := ⟨θ, hθS⟩
  have hF₀ : F.coeff 0 = 1 := by
    change ((PowerSeries.map (reduction ℓ)) (integralRowSeries ω)).coeff 0 = 1
    rw [PowerSeries.coeff_map, integral_constant_coeff, map_one]
  have hF (n : ℕ) : F.coeff (n + 1) =
      ((-1 : ReducedField ℓ) ^ (cellProfile ω.E).1) ^ n *
      (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det := by
    change ((PowerSeries.map (reduction ℓ)) (integralRowSeries ω)).coeff (n + 1) = _
    rw [PowerSeries.coeff_map, integral_positive_coeff he]
    have heq := empty_actual_integral_beta_board he (reduction ℓ) n
    simp only [integralHH_eq_hallGen] at heq
    exact heq
  obtain ⟨P, Q, G, hg, hratio, hden⟩ :=
    B.rational_scaled_rowPower S h (hred_zero ℓ) (fun _ => hred_neg ℓ)
      (fun i _ => emptyProfileCut_incoming_row he i) 1 lam (fun _ => rfl)
      (θ := θS) (by simpa only [Fintype.card_fin] using hθ) hM F hF₀ (fun n => by
        simpa only [Subfield.coe_one, one_mul, Fintype.card_fin] using hF n)
  obtain ⟨hq, hpq⟩ := laurent_fraction S h P Q G hratio (hden.trans_ne hM)
  refine ⟨hθS, hθ₀, P, Q, hq, ?_⟩
  change HahnSeries.ofPowerSeries ℤ (ReducedField ℓ) (PowerSeries.rescale θ⁻¹ F) = _
  rw [rescale_cancel hθ₀ hg]
  exact hpq

private theorem legalEmpty_rotate {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    ω.rotate.IsLegalEmpty :=
  ⟨isLegal_rotate he.1, by simp [MarkedInner.rotate, MarkedInner.upper, he.2,
    SkewGluing.translate, SkewGluing.rotate]⟩

private theorem integralRowSeries_rotate {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    integralRowSeries ω.rotate = integralRowSeries ω := by
  have hh : emptyRowSeries ω.rotate = emptyRowSeries ω := by
    apply PowerSeries.ext
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [empty_row_series_constant, empty_row_series_constant]
    · let j : ℕ+ := ⟨n, hn⟩
      change (emptyRowSeries ω.rotate).coeff (j : ℕ) = (emptyRowSeries ω).coeff (j : ℕ)
      rw [empty_row_series_coeff (legalEmpty_rotate he) j, empty_row_series_coeff he j,
        rowComposite_eq, rowComposite_eq]
      have hD : IsConnectedSkew (rowCells 0 (n : ℤ)) := isConnectedSkew_rowCells (by omega)
      exact (cellSchur_compose_eq_rotate_compose he.1 hD hD rfl).symm
  rw [integralRowSeries, integralRowSeries, hh]

private theorem ooChi_rotate (ω : MarkedInner) : ooChi ω.rotate = ooChi ω := by
  have hσ : ooSigma ω.rotate = ooSigma ω := by
    cases h : ω.case <;> simp [ooSigma, rotate_case, h, AttachCase.rotate]
  simp only [ooChi, hσ, xi, period_rotate, rotate_E, cellSchur_rotate]

private theorem reducedUnit_rotate {ω : MarkedInner} (he : ω.IsLegalEmpty) (τ : ReducedField ℓ) :
    reducedRowUnit ω.rotate (reduction ℓ) τ = reducedRowUnit ω (reduction ℓ) τ := by
  apply Units.ext
  change PowerSeries.rescale τ (PowerSeries.map (reduction ℓ) (integralRowSeries ω.rotate)) =
    PowerSeries.rescale τ (PowerSeries.map (reduction ℓ) (integralRowSeries ω))
  rw [integralRowSeries_rotate he]

private theorem horizontal_normalized_of_landed {ω : MarkedInner}
    (he : ω.IsLegalEmpty) {q s : ℕ} (hland : HasMixedChartAt ω.E q)
    (hs : 0 < s) (hsq : q ∣ s) :
    let p := ω.period.toNat
    let S := fixed ℓ p s
    let θ := reduction ℓ (liftZ (ooChi ω))
    θ ∈ S ∧ θ ≠ 0 ∧
    ∃ (P Q : MvPolynomial (Option (Fin p)) S),
      laurentEval S (hred ℓ) Q ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ (ReducedField ℓ) (↑(reducedRowUnit ω (reduction ℓ) θ⁻¹) :
        PowerSeries (ReducedField ℓ)) =
        laurentEval S (hred ℓ) P / laurentEval S (hred ℓ) Q := by
  obtain ⟨η, D, u, hm, hc, hD, hinner, hq⟩ := MixedWidth.exists_readout_of_landed hland
  have hη := mixed_readout_legal hm hc
  rw [← hq] at hsq
  have run {μ ζ : MarkedInner} (hμ : μ.IsLegalEmpty) (hζ : ζ.IsReadoutLegal)
      (hd : ζ.case = .d) {X : Diagram} (hX : IsConnectedSkew X)
      (v : ℤ × ℤ) (hinner' : μ.E = translate v (ζ.compose X))
      (hqs : ζ.period.toNat ∣ s) : HorizontalPresentation ℓ μ s := by
    obtain ⟨k, hks⟩ := hqs
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hks
      omega
    apply horizontal_normalized ℓ hμ
    apply empty_mixed_symbol_fixed_coefficients hμ hζ hd hX v hinner' (hred ℓ)
      (fun _ => hred_neg ℓ) (family ℓ μ.period.toNat s)
    rintro (_ | ⟨n, i⟩)
    · refine Or.inr ⟨k, hk, fun b => ?_⟩
      change primeHall ℓ s (hred ℓ b) = _
      unfold hred
      rw [primeHall_hh ℓ hs, hks, Nat.mul_comm k]
    · exact Or.inl (fun _ hb => partialAt_low ℓ n i hb)
  rcases hc with hc | hd
  · have hinner' : ω.rotate.E = translate (-u) (η.rotate.compose (SkewGluing.rotate D)) := by
      rw [rotate_E, hinner, rotate_translate_eq, rotate_compose hD.2.1]
    have hh := run (legalEmpty_rotate he)
      (isLegal_rotate hη).readoutLegal (rotate_case_d hc) (isConnectedSkew_rotate hD)
      (-u) hinner' (by simpa only [period_rotate] using hsq)
    simpa only [HorizontalPresentation, period_rotate, ooChi_rotate, reducedUnit_rotate ℓ he] using! hh
  · exact run he hm hd hD u hinner hsq

set_option maxHeartbeats 1200000 in
private def assemblePrimeTransfer (ω : MarkedInner) (s : ℕ) (θ : ReducedField ℓ)
    (hθ : θ ∈ fixed ℓ ω.period.toNat s) (hθ₀ : θ ≠ 0)
    (hCov : reduction ℓ (liftZ (ooChi ω)) ≠ 0)
    (P Q : MvPolynomial (Option (Fin ω.period.toNat)) (fixed ℓ ω.period.toNat s))
    (hQ : laurentEval (fixed ℓ ω.period.toNat s) (hred ℓ) Q ≠ 0)
    (hF : HahnSeries.ofPowerSeries ℤ (ReducedField ℓ)
        (↑(reducedRowUnit ω (reduction ℓ) θ⁻¹) : PowerSeries (ReducedField ℓ)) =
        laurentEval (fixed ℓ ω.period.toNat s) (hred ℓ) P /
          laurentEval (fixed ℓ ω.period.toNat s) (hred ℓ) Q) :
    PrimeTransfer ω ℓ s :=
  { K := fixed ℓ ω.period.toNat s
    A := ReducedField ℓ
    reduction := reduction ℓ
    hall := derivationOverFixedField (K := ZMod ℓ) (A := ReducedField ℓ)
      (family ℓ ω.period.toNat s) none
    scale := θ⁻¹
    scale_ne_zero := inv_ne_zero hθ₀
    covariance_ne_zero := hCov
    scale_fixed := (fixed ℓ ω.period.toNat s).inv_mem hθ none
    hall_compatible := primeHall_compatible ℓ s
    partials := fun n i => derivationOverFixedField (K := ZMod ℓ) (A := ReducedField ℓ)
      (family ℓ ω.period.toNat s) (some (n, i))
    partial_on_residue := partialAt_residue ℓ
    numerator := P
    denominator := Q
    denominator_ne_zero := by rwa [eval_eq ℓ] at hQ
    presentation := by rwa [eval_eq ℓ, eval_eq ℓ] at hF }

/-- Concrete producer for the horizontal width-zero consumer. The scale,
denominator and differentiated residue coordinates are all constructed in the
reduced fraction field. -/
theorem horizontal_prime_transfer {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {q s : ℕ} (hland : HasMixedChartAt ω.E q) (hs : 0 < s) (hsq : q ∣ s) :
    Nonempty (PrimeTransfer ω ℓ s) := by
  obtain ⟨hθ, hθ₀, P, Q, hQ, hF⟩ := horizontal_normalized_of_landed ℓ he hland hs hsq
  exact ⟨assemblePrimeTransfer ℓ ω s _ hθ hθ₀ hθ₀ P Q hQ hF⟩

/-- The actual horizontal empty transfer supplies the `HallIntegralLift`
consumer for every requisite prime and mixed harmonic. -/
theorem horizontal_empty_transfer_hall_tail {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (ho : ω.IsOrdinary) (q : ℕ) : EmptyTransferHallTail ω q := by
  apply empty_transfer_hall_tail he ho
  intro hland ell e s k hprime he' hs hqs hclock hk
  let _ : Fact ell.Prime := ⟨hprime⟩
  exact horizontal_prime_transfer ell he hland hs hqs

private theorem integral_vertical_series {E : Diagram} (hE : IsConnectedSkew E) :
    integralRowSeries (emptyMarkV E) =
      (↑(Units.map (PowerSeries.rescale (-1 : IntegralComplete)).toMonoidHom
        (integralRowUnit (emptyMarkH E)))⁻¹ : PowerSeries IntegralComplete) := by
  let I := Units.map (PowerSeries.rescale (-1 : IntegralComplete)).toMonoidHom
    (integralRowUnit (emptyMarkH E))
  let J := Units.map (PowerSeries.map ratMap).toMonoidHom I
  have hJ : (↑J : PowerSeries Lambda) = PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkH E)) := by
    change PowerSeries.map ratMap (PowerSeries.rescale (-1) (integralRowSeries (emptyMarkH E))) = _
    rw [← PowerSeries.rescale_map, map_neg, map_one, integral_row_map ⟨emptyMarkH_isLegal hE, rfl⟩]
  have h := empty_vertical_series_product hE
  rw [← hJ] at h
  have hV : emptyRowSeries (emptyMarkV E) = (↑J⁻¹ : PowerSeries Lambda) := by
    calc
      _ = (↑J⁻¹ : PowerSeries Lambda) * ((↑J : PowerSeries Lambda) *
          emptyRowSeries (emptyMarkV E)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h, mul_one]
  change integralRowSeries (emptyMarkV E) = (↑I⁻¹ : PowerSeries IntegralComplete)
  apply PowerSeries.ext
  intro n
  rw [integralRowSeries, PowerSeries.coeff_mk, hV]
  change liftZ ((PowerSeries.map ratMap (↑I⁻¹ : PowerSeries IntegralComplete)).coeff n) = _
  rw [PowerSeries.coeff_map]
  exact liftZ_map _

private theorem integral_column_product {E : Diagram} (hE : IsConnectedSkew E) :
    PowerSeries.rescale (-1 : IntegralComplete) (integralRowSeries (emptyMarkH E)) *
      integralRowSeries (emptyMarkV E) = 1 := by
  rw [integral_vertical_series hE]
  exact (Units.map (PowerSeries.rescale (-1 : IntegralComplete)).toMonoidHom
    (integralRowUnit (emptyMarkH E))).val_inv

private theorem ooChi_vertical (E : Diagram) :
    ooChi (emptyMarkV E) = -ooChi (emptyMarkH E) := by
  have hx : xi (emptyMarkV E) = xi (emptyMarkH E) := by
    change pDeriv (emptyMarkV E).period.toNat (cellSchur E) =
      pDeriv (emptyMarkH E).period.toNat (cellSchur E)
    rw [SkewMarkedFactor.empty_period_eq]
  have hv : ooSigma (emptyMarkV E) = -1 := rfl
  have hh : ooSigma (emptyMarkH E) = 1 := rfl
  simp only [ooChi, hv, hh, hx, neg_one_mul, one_mul]

private theorem liftZ_neg (f : Lambda) : liftZ (-f) = -liftZ f := by
  ext d
  simp [coeff_liftZ]

private theorem vertical_reduced_unit {E : Diagram} (hE : IsConnectedSkew E) (θ : ReducedField ℓ) :
    reducedRowUnit (emptyMarkV E) (reduction ℓ) (-θ)⁻¹ =
      (reducedRowUnit (emptyMarkH E) (reduction ℓ) θ⁻¹)⁻¹ := by
  let H := reducedRowUnit (emptyMarkH E) (reduction ℓ) θ⁻¹
  let V := reducedRowUnit (emptyMarkV E) (reduction ℓ) (-θ)⁻¹
  let g := (PowerSeries.rescale ((-θ)⁻¹)).comp (PowerSeries.map (reduction ℓ))
  have hh := congrArg g (integral_column_product hE)
  rw [map_mul, map_one] at hh
  have he : g (PowerSeries.rescale (-1 : IntegralComplete) (integralRowSeries (emptyMarkH E))) =
      (↑H : PowerSeries (ReducedField ℓ)) := by
    change PowerSeries.rescale (-θ)⁻¹
        (PowerSeries.map (reduction ℓ) (PowerSeries.rescale (-1) (integralRowSeries (emptyMarkH E)))) =
      PowerSeries.rescale θ⁻¹ (PowerSeries.map (reduction ℓ) (integralRowSeries (emptyMarkH E)))
    rw [← PowerSeries.rescale_map, map_neg, map_one, PowerSeries.rescale_rescale]
    simp
  rw [he] at hh
  change (↑H : PowerSeries (ReducedField ℓ)) * (↑V : PowerSeries (ReducedField ℓ)) = 1 at hh
  apply Units.ext
  change (↑V : PowerSeries (ReducedField ℓ)) = (↑H⁻¹ : PowerSeries (ReducedField ℓ))
  calc
    _ = (↑H⁻¹ : PowerSeries (ReducedField ℓ)) * ((↑H : PowerSeries (ReducedField ℓ)) *
        (↑V : PowerSeries (ReducedField ℓ))) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [hh, mul_one]

set_option maxHeartbeats 1200000 in
private theorem vertical_normalized {E : Diagram} (hE : IsConnectedSkew E)
    {s : ℕ} (hHorizontal : HorizontalPresentation ℓ (emptyMarkH E) s) :
    let ω := emptyMarkV E
    let p := ω.period.toNat
    let S := fixed ℓ p s
    let θ := reduction ℓ (liftZ (ooChi ω))
    θ ∈ S ∧ θ ≠ 0 ∧
    ∃ (P Q : MvPolynomial (Option (Fin p)) S),
      laurentEval S (hred ℓ) Q ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ (ReducedField ℓ) (↑(reducedRowUnit ω (reduction ℓ) θ⁻¹) :
        PowerSeries (ReducedField ℓ)) =
        laurentEval S (hred ℓ) P / laurentEval S (hred ℓ) Q := by
  dsimp only
  simp only [ooChi_vertical, liftZ_neg, map_neg]
  let θ := reduction ℓ (liftZ (ooChi (emptyMarkH E)))
  let p := (emptyMarkV E).period.toNat
  let S := fixed ℓ p s
  have hor (r : ℕ) (hr : r = (emptyMarkH E).period.toNat) :
      let T := fixed ℓ r s
      θ ∈ T ∧ θ ≠ 0 ∧
      ∃ (P Q : MvPolynomial (Option (Fin r)) T),
        laurentEval T (hred ℓ) Q ≠ 0 ∧
        HahnSeries.ofPowerSeries ℤ (ReducedField ℓ)
          (↑(reducedRowUnit (emptyMarkH E) (reduction ℓ) θ⁻¹) : PowerSeries (ReducedField ℓ)) =
          laurentEval T (hred ℓ) P / laurentEval T (hred ℓ) Q := by
    subst r
    exact hHorizontal
  obtain ⟨hθ, hθ₀, P, Q, _, hF⟩ := hor p (congrArg Int.toNat (SkewMarkedFactor.empty_period_eq E))
  obtain ⟨hP, hInv⟩ := laurent_fraction_inverse S (hred ℓ) P Q
    (reducedRowUnit (emptyMarkH E) (reduction ℓ) θ⁻¹) hF
  refine ⟨S.neg_mem hθ, neg_ne_zero.mpr hθ₀, Q, P, hP, ?_⟩
  rw [vertical_reduced_unit ℓ hE]
  exact hInv

/-- Concrete transfer for the supplied vertical empty reading. The signed
normalization and swapped Laurent denominator come from the integral
reciprocal, not from horizontal-only gluing legality. -/
theorem vertical_prime_transfer {E : Diagram} (hE : IsConnectedSkew E)
    {q s : ℕ} (hland : HasMixedChartAt E q) (hs : 0 < s) (hsq : q ∣ s) :
    Nonempty (PrimeTransfer (emptyMarkV E) ℓ s) := by
  have he : (emptyMarkH E).IsLegalEmpty := ⟨emptyMarkH_isLegal hE, rfl⟩
  obtain ⟨hθ, hθ₀, P, Q, hQ, hF⟩ := vertical_normalized ℓ hE
    (horizontal_normalized_of_landed ℓ he hland hs hsq)
  exact ⟨assemblePrimeTransfer ℓ (emptyMarkV E) s _ hθ hθ₀ hθ₀ P Q hQ hF⟩

/-- The prime transfer follows the actual supplied empty reading. In particular,
the vertical branch never asks for `IsLegalEmpty`. -/
theorem empty_readout_prime_transfer {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (hW : ω.W = ∅) {q s : ℕ} (hland : HasMixedChartAt ω.E q) (hs : 0 < s) (hsq : q ∣ s) :
    Nonempty (PrimeTransfer ω ℓ s) := by
  rcases hω with he | ⟨hE, hv⟩
  · exact horizontal_prime_transfer ℓ ⟨he, hW⟩ hland hs hsq
  · exact hv.symm ▸ vertical_prime_transfer ℓ hE hland hs hsq

/-- A harmonic at least the ordinary period fixes the entire low field.
This prime transfer applies to both empty readings without a landed chart. -/
theorem empty_readout_prime_transfer_of_period_le {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (hW : ω.W = ∅) {s : ℕ} (hps : ω.period.toNat ≤ s) :
    Nonempty (PrimeTransfer ω ℓ s) := by
  rcases hω with hl | ⟨hE, hv⟩
  · let he : ω.IsLegalEmpty := ⟨hl, hW⟩
    obtain ⟨hθ, hθ₀, P, Q, hQ, hF⟩ := horizontal_normalized ℓ he
      (fixed_coefficients_of_period_le ℓ he hps)
    exact ⟨assemblePrimeTransfer ℓ ω s _ hθ hθ₀ hθ₀ P Q hQ hF⟩
  · rw [hv, SkewMarkedFactor.empty_period_eq] at hps
    let he : (emptyMarkH ω.E).IsLegalEmpty := ⟨emptyMarkH_isLegal hE, rfl⟩
    obtain ⟨hθ, hθ₀, P, Q, hQ, hF⟩ := vertical_normalized ℓ hE
      (horizontal_normalized ℓ he (fixed_coefficients_of_period_le ℓ he hps))
    exact hv.symm ▸ ⟨assemblePrimeTransfer ℓ (emptyMarkV ω.E) s _ hθ hθ₀ hθ₀ P Q hQ hF⟩

end Prime

end
end SkewPeriodComparison.OrdinaryPrimeTransfer
