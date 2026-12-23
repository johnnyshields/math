/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/UnitWalkOdd.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.OddCase
import SkewRestorationClock.Cyclic.Transfer

/-!
# the unit-walk lemma for odd `m`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`).

For odd `m`, a generating union of gcd classes of `ℤ/mℤ` without units joins `1` to `-1`
(`unitWalk_one_neg_one_of_odd`), hence each unit to its negative (`unitWalk_of_odd`).

Sorry-free.
-/

namespace SkewRestorationClock

theorem unitWalk_one_neg_one_of_odd {m : ℕ} [NeZero m] (hm : ¬ 2 ∣ m) {S : Set (ZMod m)}
    (hS : IsGcdClassUnion S) (hgen : AddSubgroup.closure S = ⊤)
    (hnu : ∀ s ∈ S, ¬ IsUnit s) : Relation.ReflTransGen (WalkStep S) 1 (-1) := by
  refine unitWalk_of_pi ?_ hS hgen hnu
  intro S' h1 h2 h3
  refine piWalk_odd (pCoord m) h1 h2 ?_ ?_ h3
  · intro p h
    exact hm (by
      have : (2 : ℕ) ∣ m := h ▸ Nat.dvd_of_mem_primeFactors p.2
      exact this)
  · intro i j hi hj
    exact Subtype.ext (hi.trans hj.symm)

/-- **The unit-walk lemma, odd `m`.** -/
theorem unitWalk_of_odd {m : ℕ} [NeZero m] (hm : ¬ 2 ∣ m) {S : Set (ZMod m)}
    (hS : IsGcdClassUnion S) (hgen : AddSubgroup.closure S = ⊤)
    (hnu : ∀ s ∈ S, ¬ IsUnit s) {u : ZMod m} (hu : IsUnit u) :
    Relation.ReflTransGen (WalkStep S) u (-u) :=
  unitWalk_of_one_to_neg_one hS.uInv (unitWalk_one_neg_one_of_odd hm hS hgen hnu) hu

end SkewRestorationClock
