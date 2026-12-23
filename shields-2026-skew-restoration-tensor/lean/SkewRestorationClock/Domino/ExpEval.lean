/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ExpEval.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.HeatInversion
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Evaluation of rational functions of the letters at `h_n = 1/n!`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "At `𝓗 = exp z` ...".

`evalExp : Λ → ℚ` is the specialization `h_n ↦ 1/n!` (the heat becomes `exp z`).  An element of the
field of fractions *evaluates* at `exp z` to `r` (`Evaluates`) when it is the image of an element of
the localization of `Λ` at the kernel of `evalExp` that `evalExp` sends to `r`.  `Evaluates`
holds for the letters themselves (`evaluates_algebraMap`) and for the coefficients of the heat
(`evaluates_jtSeries_coeff`); it determines `r` (`Evaluates.unique`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- The specialization `h_n ↦ 1/n!`. -/
noncomputable def evalExp : Lambda →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun k : ℕ+ => ((Nat.factorial (k : ℕ) : ℚ))⁻¹

theorem evalExp_hPos (n : ℕ) : evalExp (hPos n) = ((Nat.factorial n : ℚ))⁻¹ := by
  by_cases hn : 0 < n
  · rw [hPos, dif_pos hn]
    unfold evalExp
    exact MvPolynomial.aeval_X _ (⟨n, hn⟩ : ℕ+)
  · have : n = 0 := by omega
    subst this
    simp [hPos]

/-- The prime ideal of the specialization. -/
noncomputable def expPrime : Ideal Lambda := RingHom.ker (evalExp : Lambda →+* ℚ)

instance expPrime_isPrime : (expPrime).IsPrime := RingHom.ker_isPrime _

/-- The localization of `Λ` at the specialization. -/
abbrev ExpLoc : Type := Localization.AtPrime expPrime

/-- The specialization on the localization. -/
noncomputable def evalExpLoc : ExpLoc →+* ℚ :=
  IsLocalization.lift (M := expPrime.primeCompl) (g := (evalExp : Lambda →+* ℚ)) (fun y => by
    have : y.1 ∉ expPrime := y.2
    exact isUnit_iff_ne_zero.mpr (fun h => this (by simpa [expPrime, RingHom.mem_ker] using h)))

/-- The localization as a subring of the field of fractions. -/
noncomputable def expLocToField : ExpLoc →+* LambdaField :=
  IsLocalization.lift (M := expPrime.primeCompl) (g := algebraMap Lambda LambdaField) (fun y => by
    have : y.1 ∉ expPrime := y.2
    have hne : y.1 ≠ 0 := fun h => this (h ▸ expPrime.zero_mem)
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr hne))

/-- `x` evaluates to `r` at `exp z`. -/
def Evaluates (x : LambdaField) (r : ℚ) : Prop :=
  ∃ y : ExpLoc, expLocToField y = x ∧ evalExpLoc y = r

theorem evaluates_algebraMap (a : Lambda) :
    Evaluates (algebraMap Lambda LambdaField a) (evalExp a) :=
  ⟨algebraMap Lambda ExpLoc a, by simp [expLocToField], by simp [evalExpLoc]⟩

theorem evaluates_jtSeries_coeff (n : ℕ) :
    Evaluates (coeff n jtSeries) ((Nat.factorial n : ℚ))⁻¹ := by
  have : coeff n jtSeries = algebraMap Lambda LambdaField (hPos n) := by
    simp [jtSeries, hh]
  rw [this, ← evalExp_hPos]
  exact evaluates_algebraMap _

theorem expLocToField_injective : Function.Injective expLocToField := by
  unfold expLocToField
  rw [IsLocalization.lift_injective_iff]
  intro a b
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, hcab⟩ := (IsLocalization.eq_iff_exists expPrime.primeCompl ExpLoc).mp h
    have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ expPrime.zero_mem)
    have : a = b := mul_left_cancel₀ hc0 hcab
    rw [this]
  · intro h
    have : a = b := (IsFractionRing.injective Lambda LambdaField) h
    rw [this]

theorem Evaluates.unique {x : LambdaField} {r r' : ℚ} (h : Evaluates x r) (h' : Evaluates x r') :
    r = r' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  have : y = y' := expLocToField_injective (hy.trans hy'.symm)
  rw [this]

end SkewRestorationClock.Domino
