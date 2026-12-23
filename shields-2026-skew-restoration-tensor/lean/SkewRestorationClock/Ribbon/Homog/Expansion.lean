/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/Expansion.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.Basic
import SkewRestorationClock.Ribbon.BoardPole
import SkewRestorationClock.Operators.PoleRegular

/-!
# The expansion at `ν = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold`: "At span zero replace the positive letters by `h_i/ν`").

`LamN ≃ Λ[ν]` (`splitN`: split off the letter `h_0 = ν`).  `expandN : LamN → ℚ-Laurent series`
sends `ν` to the pole coordinate `T` and the letter `h_n`, `n ≥ 1`, to the constant `letter h_n` of the
ordered field `KK`; it is injective (`expandN_injective`) and extends to `LamNField`
(`exists_expandN_field`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing SkewRestorationClock.Ribbon HahnSeries

/-- `ℕ ≃ Option ℕ+`: `0 ↦ none`, `n ≥ 1 ↦ some n`. -/
def natOption : ℕ ≃ Option ℕ+ where
  toFun n := if h : 0 < n then some ⟨n, h⟩ else none
  invFun o := o.elim 0 (fun k => (k : ℕ))
  left_inv n := by
    by_cases h : 0 < n
    · simp only [h, dif_pos]; rfl
    · simp [h]; omega
  right_inv o := by
    cases o with
    | none => simp
    | some k =>
      show (if h : 0 < (k : ℕ) then some (⟨k, h⟩ : ℕ+) else none) = some k
      rw [dif_pos k.pos]; rfl

/-- `LamN ≃ Λ[T]`: the letter `h_0 = ν` becomes the polynomial variable. -/
noncomputable def splitN : LamN ≃ₐ[ℚ] Polynomial Lambda :=
  (MvPolynomial.renameEquiv ℚ natOption).trans (MvPolynomial.optionEquivLeft ℚ ℕ+)

theorem splitN_X_zero : splitN (X 0) = Polynomial.X := by
  simp [splitN, natOption]

theorem splitN_X_pos (n : ℕ) (hn : 0 < n) : splitN (X n) = Polynomial.C (X ⟨n, hn⟩) := by
  simp only [splitN, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    natOption, Equiv.coe_fn_mk, hn, dif_pos]
  exact MvPolynomial.optionEquivLeft_X_some ℚ ℕ+ ⟨n, hn⟩

/-- The expansion at `ν = 0`: `ν ↦ T`, `h_n ↦ letter h_n`. -/
noncomputable def expandN : LamN →+* LaurentSeries KK :=
  laurentOfPoly.comp ((Polynomial.mapRingHom (toLexHom.comp letterHom)).comp
    splitN.toRingEquiv.toRingHom)

theorem expandN_injective : Function.Injective expandN :=
  laurentOfPoly_injective.comp ((Polynomial.map_injective (toLexHom.comp letterHom)
    (toLexHom_injective.comp letterHom_injective)).comp splitN.injective)

theorem expandN_nu : expandN nu = HahnSeries.single (1 : ℤ) (1 : KK) := by
  simp [expandN, nu, splitN_X_zero, laurentOfPoly_X]

theorem expandN_X_pos (n : ℕ) (hn : 0 < n) :
    expandN (X n) = HahnSeries.C (letter (X ⟨n, hn⟩)) := by
  simp [expandN, splitN_X_pos n hn, laurentOfPoly_C, letter]

end SkewRestorationClock.Ribbon.Homog

namespace SkewRestorationClock.Ribbon.Homog

/-- The expansion extends to every fraction field of `LamN`. -/
theorem exists_expandN_field {F : Type*} [Field F] [Algebra LamN F] [IsFractionRing LamN F] :
    ∃ ι : F →+* LaurentSeries KK, ∀ p : LamN, ι (algebraMap LamN F p) = expandN p := by
  refine ⟨IsFractionRing.lift (A := LamN) (K := F) (L := LaurentSeries KK) (g := expandN)
    expandN_injective, ?_⟩
  intro p
  exact IsFractionRing.lift_algebraMap expandN_injective p

end SkewRestorationClock.Ribbon.Homog

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing SkewRestorationClock.Ribbon HahnSeries

/-- The value at `ν = 0`: `LamN → Λ`. -/
noncomputable def zeroN : LamN →+* Lambda :=
  Polynomial.constantCoeff.comp splitN.toRingEquiv.toRingHom

/-- **The expansion at `ν = 0` is a power series in `T`.** -/
theorem expandN_regular (P : LamN) : SkewRestorationClock.Operators.Regular (expandN P) :=
  ⟨(Polynomial.map (toLexHom.comp letterHom) (splitN P) : Polynomial KK), rfl⟩

/-- **Its constant coefficient is the value of `P` at `ν = 0`.** -/
theorem expandN_coeff_zero (P : LamN) : (expandN P).coeff 0 = letter (zeroN P) := by
  have : expandN P = HahnSeries.ofPowerSeries ℤ KK
      ((Polynomial.map (toLexHom.comp letterHom) (splitN P) : Polynomial KK) :
        PowerSeries KK) := rfl
  rw [this, ofPowerSeries_coeff_zero, Polynomial.coeff_coe]
  simp [zeroN, letter, Polynomial.constantCoeff_apply]

/-- `ν ∣ P` iff `P` vanishes at `ν = 0`. -/
theorem nu_dvd_iff (P : LamN) : nu ∣ P ↔ zeroN P = 0 := by
  have h := map_dvd_iff splitN.toRingEquiv (a := nu) (b := P)
  have e : splitN.toRingEquiv nu = Polynomial.X := splitN_X_zero
  rw [e] at h
  rw [← h, Polynomial.X_dvd_iff]
  simp [zeroN, Polynomial.constantCoeff_apply]

end SkewRestorationClock.Ribbon.Homog
