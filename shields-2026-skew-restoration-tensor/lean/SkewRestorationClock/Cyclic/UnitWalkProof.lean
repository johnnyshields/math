/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/UnitWalkProof.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.UnitWalkOdd
import SkewRestorationClock.Cyclic.EvenCase

/-!
# Proof of the unit-walk lemma

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`).

Let `S` be a generating union of gcd classes in `ℤ/mℤ` containing no units.  In its complement,
with steps in `S`, each unit is joined to its negative.  `unitWalkStatement` proves
`UnitWalkStatement`.

The proof passes to the product of the prime-power coordinates (`Transfer`).  The units joined to
`1` form a subgroup of the product of the coordinate unit groups (`PiModel`).  For odd coordinates
it contains the units supported at each coordinate of characteristic at least `5`, the units of
residue `1` at the coordinate of characteristic `3`, and a unit of residue `-1` there, by one-step
unit moves (`OddCase`).  At the coordinate of characteristic `2` the corresponding units are reached
by walks through vertices equal to `2` there and units elsewhere, of two steps, or at the coordinate
of characteristic `3` of four steps, unless the class of `2` lies in `S` (`EvenCase`).

Sorry-free.
-/

namespace SkewRestorationClock

theorem unitWalk_one_neg_one {m : ℕ} [NeZero m] {S : Set (ZMod m)} (hS : IsGcdClassUnion S)
    (hgen : AddSubgroup.closure S = ⊤) (hnu : ∀ s ∈ S, ¬ IsUnit s) :
    Relation.ReflTransGen (WalkStep S) 1 (-1) := by
  by_cases h2 : 2 ∣ m
  · refine unitWalk_of_pi ?_ hS hgen hnu
    intro S' h1 h2' h3
    have hmem : (2 : ℕ) ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, NeZero.ne m⟩
    refine piWalk_even (pCoord m) h1 h2' (⟨2, hmem⟩ : m.primeFactors) rfl ?_ ?_ h3
    · intro k hk h
      exact hk (Subtype.ext h)
    · intro i j hi hj
      exact Subtype.ext (hi.trans hj.symm)
  · exact unitWalk_one_neg_one_of_odd h2 hS hgen hnu

/-- **The unit-walk lemma.**  Let `S` be a generating union of gcd classes in `ℤ/mℤ` containing no
units.  In its complement, with steps in `S`, each unit is joined to its negative. -/
theorem unitWalkStatement : UnitWalkStatement := by
  intro m _ S hS hgen hnu u hu
  exact unitWalk_of_one_to_neg_one hS.uInv (unitWalk_one_neg_one hS hgen hnu) hu

end SkewRestorationClock
