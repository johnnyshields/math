/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CycInv.lean (dependency closure of the cell admission)
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import SkewRestorationClock.Operators.Diagram

/-!
# Opposite characters over the rational letter field

`lem:two-input`: "Opposite characters have equal orders by conjugation over the rational letter
field."  The cyclotomic polynomial of every order stays irreducible over `LambdaField`: its
reduction at the origin (all letters sent to zero) is the cyclotomic polynomial over `ℚ`, which is
irreducible, so the monic lift over the polynomial ring is irreducible (it is a monic polynomial
mapping to an irreducible one), and Gauss's lemma carries irreducibility to the fraction field.
Hence the Galois group of the cyclotomic extension is the full group of units and some
automorphism over `LambdaField` inverts the primitive root.

* `cyclotomic_irreducible_lambdaField`;
* `exists_inverting_aut`: an automorphism of `CyclotomicField n LambdaField` over `LambdaField`
  with `σ ζ = ζ⁻¹`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators Polynomial SkewGluing

theorem cyclotomic_irreducible_lambdaField {n : ℕ} (hn : 0 < n) :
    Irreducible (cyclotomic n LambdaField) := by
  have hA : Irreducible (cyclotomic n Lambda) := by
    refine Polynomial.Monic.irreducible_of_irreducible_map
      (MvPolynomial.constantCoeff (R := ℚ) (σ := ℕ+)) _ (cyclotomic.monic n Lambda) ?_
    rw [map_cyclotomic]
    exact cyclotomic.irreducible_rat hn
  have := ((cyclotomic.monic n Lambda).irreducible_iff_irreducible_map_fraction_map
    (K := LambdaField)).1 hA
  rwa [map_cyclotomic] at this

/-- **An automorphism inverting the primitive root.** -/
theorem exists_inverting_aut {n : ℕ} [NeZero n] :
    ∃ σ : CyclotomicField n LambdaField ≃ₐ[LambdaField] CyclotomicField n LambdaField,
      σ (IsCyclotomicExtension.zeta n LambdaField (CyclotomicField n LambdaField)) =
        (IsCyclotomicExtension.zeta n LambdaField (CyclotomicField n LambdaField))⁻¹ := by
  have hirr := cyclotomic_irreducible_lambdaField (NeZero.pos n)
  set ζ := IsCyclotomicExtension.zeta n LambdaField (CyclotomicField n LambdaField) with hζ
  have hprim : IsPrimitiveRoot ζ n :=
    IsCyclotomicExtension.zeta_spec n LambdaField (CyclotomicField n LambdaField)
  set e := IsCyclotomicExtension.autEquivPow (CyclotomicField n LambdaField) hirr with he
  refine ⟨e.symm (-1), ?_⟩
  have h1 := hprim.autToPow_spec LambdaField (e.symm (-1))
  have h2 : (hprim.autToPow LambdaField (e.symm (-1)) : ZMod n) = -1 := by
    have h := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) (e.apply_symm_apply (-1))
    have h' : (hprim.autToPow LambdaField (e.symm (-1)) : ZMod n) = ((-1 : (ZMod n)ˣ) : ZMod n) := h
    rw [h']; simp
  rw [h2] at h1
  rw [← h1]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ]
  rw [hprim.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

end SkewRestorationClock.Compensation
