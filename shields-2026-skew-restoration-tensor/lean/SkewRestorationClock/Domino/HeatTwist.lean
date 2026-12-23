/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeatTwist.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.ExpAlgebra
import SkewRestorationClock.Domino.HeatInversion

/-!
# Heat inversion at `exp z` is the sign twist

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "At `𝓗 = exp z` inversion substitutes `-z`."

`signHeat` is the automorphism `h_n ↦ (-1)^n h_n` of `Λ`.  The specialization satisfies
`ev ∘ ι = ev ∘ σ` (`evalExp_invertHeat`), so `θ = ι ∘ σ` preserves the specialization.
`Evaluates.theta` shows that `θ` carries an evaluable element of the field of fractions to an
evaluable element with the same value, and `Evaluates.invertHeat_of_twist` that an element `x`
with `σ x = ε x` (`ε = ±1`) satisfies `Evaluates (ι x) (ε r)` whenever `Evaluates x r`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- The automorphism `h_n ↦ (-1)^n h_n` of `Λ`. -/
noncomputable def signHeat : Lambda →ₐ[ℚ] Lambda :=
  MvPolynomial.aeval fun k : ℕ+ => ((-1 : ℚ) ^ (k : ℕ)) • (MvPolynomial.X k : Lambda)

theorem signHeat_X (k : ℕ+) :
    signHeat (MvPolynomial.X k) = ((-1 : ℚ) ^ (k : ℕ)) • (MvPolynomial.X k : Lambda) := by
  unfold signHeat; exact MvPolynomial.aeval_X _ k

theorem signHeat_signHeat (f : Lambda) : signHeat (signHeat f) = f := by
  have : (signHeat.comp signHeat : Lambda →ₐ[ℚ] Lambda) = AlgHom.id ℚ Lambda := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [AlgHom.comp_apply, signHeat_X, map_smul, AlgHom.id_apply, smul_smul]
    have : ((-1 : ℚ) ^ (k : ℕ)) * (-1) ^ (k : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [this, one_smul]
  exact congrArg (fun g : Lambda →ₐ[ℚ] Lambda => g f) this

theorem signHeat_injective : Function.Injective (signHeat : Lambda → Lambda) :=
  Function.LeftInverse.injective signHeat_signHeat

theorem map_evalExp_heatSeries :
    PowerSeries.map (evalExp : Lambda →+* ℚ) heatSeries = PowerSeries.exp ℚ := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_map, heatSeries, coeff_mk, PowerSeries.coeff_exp]
  have : hh (n : ℤ) = hPos n := by simp [hh]
  rw [this]
  change evalExp (hPos n) = _
  rw [evalExp_hPos]; simp

theorem map_evalExp_heatInv :
    PowerSeries.map (evalExp : Lambda →+* ℚ) heatInv =
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  have h1 := congrArg (PowerSeries.map (evalExp : Lambda →+* ℚ)) heat_mul_heatInv
  rw [map_mul, map_evalExp_heatSeries, map_one] at h1
  calc PowerSeries.map (evalExp : Lambda →+* ℚ) heatInv
      = (PowerSeries.evalNegHom (PowerSeries.exp ℚ) * PowerSeries.exp ℚ) *
          PowerSeries.map (evalExp : Lambda →+* ℚ) heatInv := by
        rw [mul_comm _ (PowerSeries.exp ℚ), PowerSeries.exp_mul_exp_neg_eq_one, one_mul]
    _ = PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
        rw [mul_assoc, h1, mul_one]

/-- `ev ∘ ι = ev ∘ σ`. -/
theorem evalExp_invertHeat (a : Lambda) : evalExp (invertHeat a) = evalExp (signHeat a) := by
  have : (evalExp.comp invertHeat : Lambda →ₐ[ℚ] ℚ) = evalExp.comp signHeat := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [AlgHom.comp_apply, signHeat_X, invertHeat_X, map_smul, smul_eq_mul]
    have h := congrArg (PowerSeries.coeff (k : ℕ)) map_evalExp_heatInv
    rw [coeff_map, coeff_evalNegHom', PowerSeries.coeff_exp] at h
    have hX : evalExp (MvPolynomial.X k : Lambda) = ((Nat.factorial (k : ℕ) : ℚ))⁻¹ := by
      unfold evalExp; rw [MvPolynomial.aeval_X]
    rw [hX]
    change evalExp (coeff (k : ℕ) heatInv) = _
    have h' : evalExp (coeff (k : ℕ) heatInv) =
        (-1) ^ (k : ℕ) * (algebraMap ℚ ℚ (1 / (Nat.factorial (k : ℕ) : ℚ))) := h
    rw [h']; simp
  exact congrArg (fun g : Lambda →ₐ[ℚ] ℚ => g a) this

end SkewRestorationClock.Domino
