/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/FormallyReal.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Diagram
import SkewRestorationClock.Ribbon.Expansion

/-!
# `Frac Λ` is formally real

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`: "a sum of squares over a formally real field"): the fraction field of `Λ` embeds in
the lexicographically ordered Hahn series field `KK` through `letterHom`, so a sum of squares
vanishing in `Frac Λ` vanishes termwise.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon

/-- A ring with an injective ring map into a formally real ring is formally real. -/
theorem isFormallyReal_of_injective {R S : Type*} [CommRing R] [CommRing S] [IsFormallyReal S]
    (f : R →+* S) (hf : Function.Injective f) : IsFormallyReal R := by
  apply IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
  intro s a hs h
  have key : ∀ t : R, IsSumSq t → IsSumSq (f t) := by
    intro t ht
    induction ht with
    | zero => simp
    | sq_add x _ ih => simpa using IsSumSq.sq_add (f x) ih
  have hsq : IsSumSq (f s) := key s hs
  have h' : f a * f a + f s = 0 := by simpa using congrArg f h
  have h2 : f a * f a = 0 := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (f a)) hsq h'
  exact hf (by simpa using IsReduced.eq_zero (f a) ⟨2, by rw [sq]; exact h2⟩)

/-- The fraction field `K` of `Λ` is formally real. -/
instance : IsFormallyReal LambdaField := by
  have hinj : Function.Injective (toLexHom.comp letterHom) :=
    toLexHom_injective.comp letterHom_injective
  exact isFormallyReal_of_injective (IsFractionRing.lift (K := LambdaField) hinj)
    (IsFractionRing.lift (K := LambdaField) hinj).injective

end SkewRestorationClock.Operators
