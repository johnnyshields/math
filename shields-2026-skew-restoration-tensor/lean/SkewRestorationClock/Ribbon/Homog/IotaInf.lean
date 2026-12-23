/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/IotaInf.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.Nonvanish

/-!
# The expansion at infinity along the positive letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold`: "At span zero replace the positive letters by `h_i/ν`").

`iotaInf : Λ →+* ℚ-Laurent series in T` sends `h_n` (`n ≥ 1`) to `letter h_n · T⁻¹`.  It is
injective (composing with `T ↦ 1` on the polynomial model recovers `letter`), hence extends to
`LambdaField` (`iotaInfField`).  Multiplying by `T`, the entry `hh j` becomes the `ν`-expansion
of the homogenized letter: `T · iotaInf (hh j) = expandN (hhN j)` (`T_mul_iotaInf_hh`), so a linear system
over `Λ` with entries `h_{i - c}` becomes the system `(A + T D) w = f` with regular entries.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open MvPolynomial SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators HahnSeries

/-- The model `h_n ↦ letter h_n · S` in the polynomial ring `KK[S]`. -/
noncomputable def psiPoly : Lambda →+* Polynomial KK :=
  MvPolynomial.eval₂Hom ((Polynomial.C : KK →+* Polynomial KK).comp (algebraMap ℚ KK))
    fun n => Polynomial.C (letter (X n)) * Polynomial.X

theorem eval_one_psiPoly (p : Lambda) : (psiPoly p).eval 1 = letter p := by
  have h : (Polynomial.evalRingHom (1 : KK)).comp psiPoly = toLexHom.comp letterHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · have := eq_ratCast ((toLexHom.comp letterHom).comp MvPolynomial.C) r
      simp only [RingHom.comp_apply, psiPoly, MvPolynomial.eval₂Hom_C] at this ⊢
      simpa using this.symm
    · simp only [RingHom.comp_apply, psiPoly, MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom]
      simp [letter]
  have := congrArg (fun f => f p) h
  simpa [letter] using this

theorem psiPoly_injective : Function.Injective psiPoly := by
  intro p q h
  have := congrArg (fun f : Polynomial KK => f.eval 1) h
  simp only [eval_one_psiPoly] at this
  exact (letterHom_injective (toLexHom_injective this))

/-- `S ↦ T⁻¹`. -/
noncomputable def invPoly : Polynomial KK →+* LaurentSeries KK :=
  Polynomial.eval₂RingHom (HahnSeries.C : KK →+* LaurentSeries KK) (HahnSeries.single (-1 : ℤ) 1)

theorem invPoly_monomial (n : ℕ) (a : KK) :
    invPoly (Polynomial.monomial n a) = HahnSeries.single (-(n : ℤ)) a := by
  rw [invPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, HahnSeries.single_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

theorem coeff_invPoly (f : Polynomial KK) (j : ℕ) : (invPoly f).coeff (-(j : ℤ)) = f.coeff j := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    rw [invPoly_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp
    · have : ¬ (-(j : ℤ) = -(n : ℤ)) := fun hh => h (by omega)
      simp [this, h]

theorem invPoly_injective : Function.Injective invPoly := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine Polynomial.ext fun j => ?_
  rw [← coeff_invPoly, hf]
  simp

/-- The expansion at infinity along the positive letters: `h_n ↦ letter h_n · T⁻¹`. -/
noncomputable def iotaInf : Lambda →+* LaurentSeries KK := invPoly.comp psiPoly

theorem iotaInf_injective : Function.Injective iotaInf :=
  invPoly_injective.comp psiPoly_injective

theorem iotaInf_X (n : ℕ+) :
    iotaInf (MvPolynomial.X n) =
      HahnSeries.C (letter (MvPolynomial.X n)) * HahnSeries.single (-1 : ℤ) (1 : KK) := by
  simp [iotaInf, psiPoly, invPoly]

/-- The extension of `iotaInf` to `LambdaField`. -/
noncomputable def iotaInfField : LambdaField →+* LaurentSeries KK :=
  IsFractionRing.lift (A := Lambda) (K := LambdaField) (L := LaurentSeries KK) (g := iotaInf)
    iotaInf_injective

theorem iotaInfField_algebraMap (p : Lambda) :
    iotaInfField (algebraMap Lambda LambdaField p) = iotaInf p :=
  IsFractionRing.lift_algebraMap iotaInf_injective p

/-- **Scaling by `T`.**  `T · ι_∞(h_j) = expandN (h_j)` for every integer `j` (`h_0 = ν`, `h_j = 0`
for `j < 0`). -/
theorem T_mul_iotaInf_hh (j : ℤ) :
    HahnSeries.single (1 : ℤ) (1 : KK) * iotaInf (hh j) = expandN (hhN j) := by
  by_cases hj : j < 0
  · simp [hhN, hj, hh]
  · rcases (not_lt.mp hj).eq_or_lt with h0 | hpos
    · subst h0
      rw [hhN_zero, expandN_nu]
      simp [hh, hPos]
    · have hn : 0 < j.toNat := by omega
      set n : ℕ+ := ⟨j.toNat, hn⟩ with hndef
      rw [hhN_of_nonneg hpos.le, expandN_X_pos _ hn]
      have : hh j = MvPolynomial.X n := by
        simp only [hh, hj, ite_false, hPos, hn, dite_eq_left]
        rfl
      rw [this, iotaInf_X n, ← mul_assoc, mul_comm (HahnSeries.single (1 : ℤ) (1 : KK)),
        mul_assoc, HahnSeries.single_mul_single]
      simp [hndef]

end SkewRestorationClock.Ribbon.Homog
