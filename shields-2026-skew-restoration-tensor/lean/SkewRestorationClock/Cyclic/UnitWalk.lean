/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/UnitWalk.lean (spanning ribbon head inclusions)
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Ring

/-!
# A walk on residue classes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`).

Let `S` be a generating union of gcd classes in `ℤ/mℤ` containing no units.  In its complement,
with steps in `S`, each unit is joined to its negative.

* `gcdClass`, `IsGcdClassUnion`: the gcd class of `x ∈ ZMod m` is `gcd(x, m)`; a gcd class
  union is a set closed under passing to an element of the same class.
* `UInv S`: `S` is stable under multiplication by units (a union of unit orbits in a commutative
  ring); `IsGcdClassUnion.uInv` shows a union of gcd classes is one.
* `WalkStep S`: a step of the walk, from `a ∉ S` to `b = a + s ∉ S` with `s ∈ S`.
* `UnitWalkStatement`: the statement of the unit-walk lemma; it is proved as `unitWalkStatement` in
  `SkewRestorationClock.Cyclic.UnitWalkProof`.
* `gcdClass_mul_unit`, `IsGcdClassUnion.mul_unit_mem_iff`: a gcd class union is stable under
  multiplication by units (the gcd classes are the orbits of the unit group).
* `walk_mul_unit`: multiplication by a unit carries walks to walks.
* `unitWalk_of_one_to_neg_one`: it suffices to join `1` to `-1`.
* `exists_walk_one_neg_one_of_two`: if the gcd class of `2` is in `S`, the single step `-2` joins
  `1` to `-1`.

Sorry-free.
-/

namespace SkewRestorationClock

/-- The gcd class of a residue: `gcd(x, m)`, with `x` read as its least representative. -/
def gcdClass (m : ℕ) (x : ZMod m) : ℕ := Nat.gcd x.val m

/-- A union of gcd classes of `ℤ/mℤ`: with an element it contains every element of the same gcd
class. -/
def IsGcdClassUnion {m : ℕ} (S : Set (ZMod m)) : Prop :=
  ∀ x y : ZMod m, gcdClass m x = gcdClass m y → x ∈ S → y ∈ S

/-- `S` is stable under multiplication by units: a union of unit orbits. -/
def UInv {R : Type*} [CommRing R] (S : Set R) : Prop :=
  ∀ w : R, IsUnit w → ∀ x ∈ S, w * x ∈ S

/-- One step of the unit walk: from `a` outside `S` to `b = a + s` outside `S`, with
`s ∈ S`. -/
def WalkStep {R : Type*} [CommRing R] (S : Set R) (a b : R) : Prop :=
  a ∉ S ∧ b ∉ S ∧ ∃ s ∈ S, b = a + s

/-- **The unit-walk lemma.**  Let `S` be a generating union of gcd classes in `ℤ/mℤ` containing no
units.  In its complement, with steps in `S`, each unit is joined to its negative. -/
def UnitWalkStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (S : Set (ZMod m)), IsGcdClassUnion S → AddSubgroup.closure S = ⊤ →
    (∀ s ∈ S, ¬ IsUnit s) → ∀ u : ZMod m, IsUnit u →
      Relation.ReflTransGen (WalkStep S) u (-u)

/-! ### The unit group acts on the gcd classes -/

theorem gcdClass_mul_unit {m : ℕ} [NeZero m] (w x : ZMod m) (hw : IsUnit w) :
    gcdClass m (w * x) = gcdClass m x := by
  have hcop : Nat.Coprime w.val m := by
    have : IsUnit ((w.val : ℕ) : ZMod m) := by rwa [ZMod.natCast_zmod_val]
    exact (ZMod.isUnit_iff_coprime _ _).mp this
  unfold gcdClass
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.gcd_mul_left_cancel _ hcop

theorem IsGcdClassUnion.mul_unit_mem {m : ℕ} [NeZero m] {S : Set (ZMod m)}
    (hS : IsGcdClassUnion S) {w : ZMod m} (hw : IsUnit w) {x : ZMod m} (hx : x ∈ S) :
    w * x ∈ S :=
  hS x (w * x) (gcdClass_mul_unit w x hw).symm hx

/-- A union of gcd classes is stable under multiplication by units. -/
theorem IsGcdClassUnion.uInv {m : ℕ} [NeZero m] {S : Set (ZMod m)} (hS : IsGcdClassUnion S) :
    UInv S :=
  fun _ hw _ hx => hS.mul_unit_mem hw hx

section Generic

variable {R : Type*} [CommRing R] {S : Set R}

theorem UInv.mul_unit_mem_iff (hS : UInv S) {w : R} (hw : IsUnit w) {x : R} :
    w * x ∈ S ↔ x ∈ S := by
  refine ⟨fun h => ?_, hS w hw x⟩
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  have hw'u : IsUnit w' := isUnit_iff_exists_inv.mpr ⟨w, by rw [mul_comm]; exact hw'⟩
  have := hS w' hw'u _ h
  rwa [← mul_assoc, mul_comm w' w, hw', one_mul] at this

/-- Multiplication by a unit carries a walk to a walk. -/
theorem walk_mul_unit (hS : UInv S) {w : R} (hw : IsUnit w) {a b : R}
    (h : Relation.ReflTransGen (WalkStep S) a b) :
    Relation.ReflTransGen (WalkStep S) (w * a) (w * b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, s, hs, rfl⟩ := hbc
    refine ih.tail ⟨?_, ?_, w * s, hS w hw s hs, by ring⟩
    · rwa [hS.mul_unit_mem_iff hw]
    · rwa [hS.mul_unit_mem_iff hw]

/-- It suffices to join `1` to `-1`: the gcd classes are the orbits of the unit group, so
multiplication by `u` carries a walk from `1` to `-1` to a walk from `u` to `-u`. -/
theorem unitWalk_of_one_to_neg_one (hS : UInv S)
    (h : Relation.ReflTransGen (WalkStep S) 1 (-1)) {u : R} (hu : IsUnit u) :
    Relation.ReflTransGen (WalkStep S) u (-u) := by
  have := walk_mul_unit hS hu h
  simpa using this

/-- If `-2 ∈ S` and no unit lies in `S`, the step `-2` joins `1` to `-1`.  (For the gcd classes of
`ℤ/mℤ`, `m` even, this is the case where the class of `2` lies in `S`.) -/
theorem exists_walk_one_neg_one_of_two (hnu : ∀ s ∈ S, ¬ IsUnit s) (h2 : (-2 : R) ∈ S) :
    Relation.ReflTransGen (WalkStep S) 1 (-1) := by
  refine Relation.ReflTransGen.single ⟨fun h => hnu 1 h isUnit_one, fun h => hnu (-1) h ?_,
    -2, h2, by ring⟩
  exact isUnit_one.neg

end Generic

/-! ### The smallest instance: `m = 6`, `S = {2, 3, 4}` -/

/-- The gcd classes of `2`, `4` (gcd `2`) and `3` (gcd `3`) in `ℤ/6ℤ`. -/
def sixClasses : Set (ZMod 6) := {x | x = 2 ∨ x = 3 ∨ x = 4}

theorem sixClasses_isGcdClassUnion : IsGcdClassUnion sixClasses := by
  intro x y
  simp only [sixClasses, Set.mem_ofPred_eq]
  revert x y
  decide

theorem sixClasses_closure : AddSubgroup.closure sixClasses = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  have h2 : (2 : ZMod 6) ∈ AddSubgroup.closure sixClasses :=
    AddSubgroup.subset_closure (Or.inl rfl)
  have h3 : (3 : ZMod 6) ∈ AddSubgroup.closure sixClasses :=
    AddSubgroup.subset_closure (Or.inr (Or.inl rfl))
  have h1 : (1 : ZMod 6) ∈ AddSubgroup.closure sixClasses := by
    have := sub_mem h3 h2
    have e : (3 : ZMod 6) - 2 = 1 := by decide
    rwa [e] at this
  have := AddSubgroup.nsmul_mem _ h1 (x.val)
  simpa using this

theorem sixClasses_no_units : ∀ s ∈ sixClasses, ¬ IsUnit s := by
  intro s hs
  have key : ∀ n : ℕ, ¬ n.Coprime 6 → ¬ IsUnit ((n : ℕ) : ZMod 6) := fun n hn h =>
    hn ((ZMod.isUnit_iff_coprime n 6).mp h)
  rcases hs with rfl | rfl | rfl
  · exact key 2 (by decide)
  · exact key 3 (by decide)
  · exact key 4 (by decide)

/-- The hypotheses of the unit-walk lemma are inhabited, and the unit `1` is joined to `-1` by one
step. -/
theorem unitWalk_six :
    IsGcdClassUnion sixClasses ∧ AddSubgroup.closure sixClasses = ⊤ ∧
      (∀ s ∈ sixClasses, ¬ IsUnit s) ∧ Relation.ReflTransGen (WalkStep sixClasses) 1 (-1) := by
  refine ⟨sixClasses_isGcdClassUnion, sixClasses_closure, sixClasses_no_units, ?_⟩
  refine Relation.ReflTransGen.single ⟨?_, ?_, 4, Or.inr (Or.inr rfl), by decide⟩
  · simp only [sixClasses, Set.mem_ofPred_eq]; decide
  · simp only [sixClasses, Set.mem_ofPred_eq]; decide

end SkewRestorationClock
