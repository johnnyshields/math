/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Mixed.lean (neutral strip)
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mixed identity from the common sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:mixed`).

Let `R` be a commutative ring (the ring `𝒜`, or its quotient modulo `t²`) and `P, Q, Q', P'` four
additive endomorphisms of `R` (the four neutral period projections: source, mate, turned mate,
turned source).  For an endomorphism `X` and `f ∈ R` put

`motion X f = [M_{X f}, X] + X M_f (1 - X)`

(`eq:period-motion`, second formula).  If the projections have the common sum
`P + P' = Q + Q'` (`eq:period-sum`) and the motions have the common sum, which is the derivative of
`eq:period-sum` taken with `eq:period-motion`, then with `D = P - Q`, `B = P - Q'`

`(D x)(B y) + (D y)(B x) = D(x B y + y B x) + B(x D y + y D x)`  (`eq:mixed`).

The terms linear in `P` cancel; what remains is the polarization of the quadratic part.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {R : Type*} [CommRing R]

/-- Multiplication by `f`. -/
def mulOp (f : R) : R →+ R := AddMonoidHom.mulLeft f

/-- **The motion operator** `[M_{X f}, X] + X M_f (1 - X)` of `eq:period-motion`. -/
def motion (X : R →+ R) (f : R) : R →+ R :=
  (mulOp (X f)).comp X - X.comp (mulOp (X f)) + X.comp ((mulOp f).comp (AddMonoidHom.id R - X))

theorem mulOp_apply (g z : R) : mulOp g z = g * z := rfl

theorem motion_apply (X : R →+ R) (f y : R) :
    motion X f y = X f * X y - X (X f * y) + X (f * (y - X y)) := by
  simp only [motion, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply, mulOp_apply]

/-- **`eq:mixed`.**  Four additive endomorphisms with `P + P' = Q + Q'` and common motion sum
satisfy the mixed identity for `D = P - Q`, `B = P - Q'`. -/
theorem mixed_identity (P Q Q' P' : R →+ R) (hsum : ∀ z, P z + P' z = Q z + Q' z)
    (hmot : ∀ f y, motion P f y + motion P' f y = motion Q f y + motion Q' f y) (x y : R) :
    (P x - Q x) * (P y - Q' y) + (P y - Q y) * (P x - Q' x) =
      (P - Q) (x * (P y - Q' y) + y * (P x - Q' x)) +
        (P - Q') (x * (P y - Q y) + y * (P x - Q x)) := by
  have hP' : ∀ z, P' z = Q z + Q' z - P z := fun z => by linear_combination hsum z
  have h := hmot x y
  simp only [motion_apply, hP', map_sub, map_add, mul_sub, sub_mul, mul_add, add_mul] at h
  simp only [AddMonoidHom.sub_apply, map_sub, map_add, mul_sub, sub_mul]
  ring_nf at h ⊢
  linear_combination h

end SkewRestorationClock.Domino
