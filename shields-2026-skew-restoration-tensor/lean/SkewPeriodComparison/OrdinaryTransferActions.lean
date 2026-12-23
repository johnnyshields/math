-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryTransferActions.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryTransferActions.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryTransferActions.lean (dependency closure of the cell admission)
import SkewPeriodComparison.MixedWidth

/-!
# Derivations on the ordinary transfer field

The Hall shifts and fresh partials in `lem:ordinary-transfer` act in the
fraction field of the actual complete-function ring. The Hall lift uses the
square-zero jet and its localization; the fresh directions are the original
generator partials. Their common fixed field is the coefficient field used by
the landed mixed transfer.
-/

namespace SkewPeriodComparison.OrdinaryTransferActions

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor
open OrdinaryTransfer MixedWidth

noncomputable section

/-- The complete-function fraction field of the ordinary transfer. -/
abbrev TransferField := FractionRing Lambda

local instance transferFieldInst : Field TransferField := FractionRing.field Lambda
local instance transferCompleteAlgebra : Algebra Lambda TransferField :=
  inferInstanceAs (Algebra Lambda (FractionRing Lambda))
local instance transferRatAlgebra : Algebra ℚ TransferField :=
  inferInstanceAs (Algebra ℚ (FractionRing Lambda))
local instance : Module ℚ TransferField := Algebra.toModule
local instance : Module TransferField TransferField := Semiring.toModule
local instance : IsFractionRing Lambda TransferField :=
  inferInstanceAs (IsFractionRing Lambda (FractionRing Lambda))

/-- The canonical embedding of complete polynomials into the transfer field. -/
abbrev completeMap : Lambda →+* TransferField := algebraMap Lambda TransferField

private def completeFst : TrivSqZeroExt TransferField TransferField →+* TransferField :=
  (TrivSqZeroExt.fstHom TransferField TransferField TransferField).toRingHom

private theorem complete_smul_mul (f : Lambda) (x : TransferField) :
    f • x = completeMap f * x := Algebra.smul_def f x

private def polynomialJet (D : Derivation ℚ Lambda Lambda) :
    Lambda →+* TrivSqZeroExt TransferField TransferField where
  toFun f := TrivSqZeroExt.inl (completeMap f) + TrivSqZeroExt.inr (completeMap (D f))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp [complete_smul_mul]
  map_mul' f g := by
    ext <;> simp [complete_smul_mul, Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]

private theorem polynomialJet_units (D : Derivation ℚ Lambda Lambda) (s : nonZeroDivisors Lambda) :
    IsUnit (polynomialJet D s) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  have hfst : (polynomialJet D (s : Lambda)).fst = completeMap (s : Lambda) := by
    simp [polynomialJet]
  rw [hfst]
  exact isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff completeMap (IsFractionRing.injective Lambda TransferField)).mpr
      (nonZeroDivisors.ne_zero s.property))

private def rationalJet (D : Derivation ℚ Lambda Lambda) :
    TransferField →+* TrivSqZeroExt TransferField TransferField :=
  IsLocalization.lift (polynomialJet_units D)

private theorem rationalJet_completeMap (D : Derivation ℚ Lambda Lambda) (f : Lambda) :
    rationalJet D (completeMap f) = polynomialJet D f :=
  IsLocalization.lift_eq (polynomialJet_units D) f

private theorem rationalJet_fst (D : Derivation ℚ Lambda Lambda) (x : TransferField) :
    (rationalJet D x).fst = x := by
  have h : completeFst.comp (rationalJet D) =
      RingHom.id TransferField := by
    refine IsFractionRing.ringHom_ext (A := Lambda) (K := TransferField) (L := TransferField)
      (f1 := completeFst.comp (rationalJet D)) (f2 := RingHom.id TransferField) ?_
    intro f
    change (rationalJet D (completeMap f)).fst = completeMap f
    rw [rationalJet_completeMap]
    simp [polynomialJet]
  exact RingHom.congr_fun h x

/-- Extend a rational-linear derivation of complete polynomials to the actual
fraction field, including inverses. -/
def fractionDerivation (D : Derivation ℚ Lambda Lambda) :
    Derivation ℚ TransferField TransferField :=
  Derivation.mk'
    { toFun x := (rationalJet D x).snd
      map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' a x := by
        simp only [RingHom.id_apply]
        have he : rationalJet D (algebraMap ℚ TransferField a) =
            TrivSqZeroExt.inl (algebraMap ℚ TransferField a) := by
          rw [← completeMap.map_rat_algebraMap a, rationalJet_completeMap]
          simp [polynomialJet]
        change (rationalJet D (algebraMap ℚ TransferField a * x)).snd =
          algebraMap ℚ TransferField a * (rationalJet D x).snd
        rw [map_mul, he, TrivSqZeroExt.snd_mul]
        simp [smul_eq_mul] }
    (fun f g => by
      change (rationalJet D (f * g)).snd = f • (rationalJet D g).snd + g • (rationalJet D f).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, rationalJet_fst, rationalJet_fst]
      simp [smul_eq_mul, mul_comm])

@[simp]
theorem fractionDerivation_completeMap (D : Derivation ℚ Lambda Lambda) (f : Lambda) :
    fractionDerivation D (completeMap f) = completeMap (D f) := by
  change (rationalJet D (completeMap f)).snd = _
  rw [rationalJet_completeMap]
  simp [polynomialJet, complete_smul_mul]

/-- The actual Hall shift on the transfer field. -/
def hallAction (s : ℕ) : Derivation ℚ TransferField TransferField :=
  fractionDerivation (pDeriv s)

@[simp]
theorem hallAction_completeMap (s : ℕ) (f : Lambda) :
    hallAction s (completeMap f) = completeMap (pDeriv s f) :=
  fractionDerivation_completeMap _ _

theorem hallAction_hh {s : ℕ} (hs : 0 < s) (b : ℤ) :
    hallAction s (completeMap (hh b)) = completeMap (hh (b - s)) := by
  rw [hallAction_completeMap, pDeriv_hh hs]

/-- The positive index of the fresh generator in one residue channel. -/
def freshIndex {p : ℕ} (n : ℕ+) (i : Fin p) : ℕ+ :=
  ⟨(n : ℕ) * p + i.val, Nat.add_pos_left (Nat.mul_pos n.pos (Nat.zero_lt_of_lt i.isLt)) _⟩

theorem freshIndex_val {p : ℕ} (n : ℕ+) (i : Fin p) :
    (freshIndex n i : ℕ) = (n : ℕ) * p + i.val := rfl

/-- The original partial derivative in one positive-degree residue coefficient. -/
def freshAction {p : ℕ} (n : ℕ+) (i : Fin p) : Derivation ℚ TransferField TransferField :=
  fractionDerivation (MvPolynomial.pderiv (freshIndex n i))

theorem freshAction_hh {p : ℕ} (n : ℕ+) (i : Fin p) (b : ℤ) :
    freshAction n i (completeMap (hh b)) =
      if b = (((n : ℕ) * p + i.val : ℕ) : ℤ) then 1 else 0 := by
  change fractionDerivation (MvPolynomial.pderiv (freshIndex n i)) (completeMap (hh b)) = _
  rw [fractionDerivation_completeMap, SkewGluing.pderiv_hh]
  change completeMap (if b = (((n : ℕ) * p + i.val : ℕ) : ℤ) then 1 else 0) = _
  split_ifs <;> simp

/-- The complete coefficient in row `m` of residue `i`. -/
def residueEntry {p : ℕ} (m : ℕ) (i : Fin p) : TransferField :=
  completeMap (hh ((m : ℤ) * p + i.val))

theorem freshAction_residueEntry {p : ℕ} (n : ℕ+) (i : Fin p) (m : ℕ) (j : Fin p) :
    freshAction n i (residueEntry m j) = if m = (n : ℕ) ∧ j = i then 1 else 0 := by
  rw [residueEntry, freshAction_hh]
  have hp : 0 < p := Nat.zero_lt_of_lt i.isLt
  have he : (m : ℤ) * p + j.val = (((n : ℕ) * p + i.val : ℕ) : ℤ) ↔
      m = (n : ℕ) ∧ j = i := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Int.natCast_inj]
    constructor
    · intro h
      have hi' : j.val = i.val := by
        have hmod := congrArg (fun a : ℕ => a % p) h
        simpa [Nat.mul_comm m p, Nat.mul_comm (n : ℕ) p, Nat.mod_eq_of_lt j.isLt,
          Nat.mod_eq_of_lt i.isLt] using hmod
      have hm : m * p = (n : ℕ) * p := by omega
      exact ⟨Nat.eq_of_mul_eq_mul_right hp hm, Fin.ext hi'⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [he]

/-- Index the positive mixed harmonics and all the positive-degree complete
residue partials without a special case for a zero harmonic or degree. -/
abbrev ActionIndex (p : ℕ) := ℕ+ ⊕ (ℕ+ × Fin p)

/-- The actual field directions used in the fixed-coefficient presentation. -/
def actions (p q : ℕ) : ActionIndex p → Derivation ℚ TransferField TransferField
  | .inl k => hallAction ((k : ℕ) * q)
  | .inr (n, i) => freshAction n i

theorem actions_compatible (p q : ℕ) (a : ActionIndex p) :
    (∀ b < (p : ℤ), actions p q a (completeMap (hh b)) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ P : Lambda,
        actions p q a (completeMap P) = completeMap (pDeriv (k * q) P) := by
  rcases a with k | ⟨n, i⟩
  · exact Or.inr ⟨k, k.pos, hallAction_completeMap _⟩
  · left
    intro b hb
    change freshAction n i (completeMap (hh b)) = 0
    rw [freshAction_hh, Nat.cast_add, Nat.cast_mul, ite_eq_right]
    have hmul : p ≤ (n : ℕ) * p := by
      simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ (n : ℕ) from n.pos)
    have hmul' : (p : ℤ) ≤ (n : ℕ) * (p : ℤ) := by exact_mod_cast hmul
    omega

/-- The coefficient field fixed by all actual mixed harmonics and fresh
complete-variable directions. -/
def actionFixedField (p q : ℕ) : Subfield TransferField :=
  fixedField (K := ℚ) (A := TransferField) (actions p q)

/-- Regard an ambient field direction as a derivation over the effective
coefficient field of the ordinary transfer. -/
def actionOverFixedField (p q : ℕ) (a : ActionIndex p) :
    Derivation (actionFixedField p q) TransferField TransferField :=
  derivationOverFixedField (K := ℚ) (A := TransferField) (actions p q) a

@[simp]
theorem actionOverFixedField_apply (p q : ℕ) (a : ActionIndex p) (x : TransferField) :
    actionOverFixedField p q a x = actions p q a x := rfl

/-- The positive-width rational transfer at the actual Hall scale, with the
ambient action family constructed rather than assumed. -/
theorem positive_mixed_transfer {ω : MarkedInner} {q : ℕ}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    (hland : EmptySourceMixed.HasMixedChartAt ω.E q) :
    let S := actionFixedField ω.period.toNat q
    let h := fun b : ℤ => completeMap (hh b)
    let θ := completeMap (ooChi ω) / completeMap (normalizerRow ω)
    θ ∈ S ∧ θ ≠ 0 ∧
    ∃ (num den : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : PowerSeries TransferField),
      PowerSeries.map completeMap (ordinaryRowPowerSeries ω) = PowerSeries.rescale θ G ∧
      PowerSeries.constantCoeff (residueEval S h den) ≠ 0 ∧ laurentEval S h den ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ TransferField G = laurentEval S h num / laurentEval S h den :=
  ordinary_positive_mixed_rational_transfer_of_landed hω ho hland
    (K := ℚ) (σ := ActionIndex ω.period.toNat)
    (actions ω.period.toNat q) (actions_compatible ω.period.toNat q)

end
end SkewPeriodComparison.OrdinaryTransferActions
