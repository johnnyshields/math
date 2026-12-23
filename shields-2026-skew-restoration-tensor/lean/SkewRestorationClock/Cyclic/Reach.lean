/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/Reach.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.UnitWalk

/-!
# The units reachable from `1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`): the group-theoretic frame of the proof.

Let `S` be a subset of a commutative ring that is stable under multiplication by units and contains
no unit.  The walk graph is symmetric and invariant under multiplication by units, so the units
joined to `1` form a subgroup `reachSubgroup` of the unit group.  It contains every unit `w` with
`w - 1 ∈ S` (`mem_reachSubgroup_of`), and the unit-walk lemma is the statement `-1 ∈ reachSubgroup`
(`unitWalk_of_neg_one_mem`).

Sorry-free.
-/

namespace SkewRestorationClock

variable {R : Type*} [CommRing R] {S : Set R}

theorem UInv.neg_mem (hS : UInv S) {s : R} (hs : s ∈ S) : -s ∈ S := by
  have := hS (-1) isUnit_one.neg s hs
  simpa using this

theorem WalkStep.symm (hS : UInv S) {a b : R} (h : WalkStep S a b) : WalkStep S b a := by
  obtain ⟨ha, hb, s, hs, rfl⟩ := h
  exact ⟨hb, ha, -s, hS.neg_mem hs, by ring⟩

theorem reflTransGen_walkStep_symm (hS : UInv S) {a b : R}
    (h : Relation.ReflTransGen (WalkStep S) a b) : Relation.ReflTransGen (WalkStep S) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (WalkStep.symm hS hbc) ih

/-- The units joined to `1` by a walk in the complement of `S`: a subgroup of the unit group. -/
def reachSubgroup (hS : UInv S) : Subgroup Rˣ where
  carrier := {u | Relation.ReflTransGen (WalkStep S) 1 (u : R)}
  one_mem' := Relation.ReflTransGen.refl
  mul_mem' := by
    intro a b ha hb
    have h1 := walk_mul_unit hS a.isUnit hb
    simp only [mul_one] at h1
    exact ha.trans h1
  inv_mem' := by
    intro a ha
    have h1 := walk_mul_unit hS (a⁻¹).isUnit ha
    simp only [mul_one, Units.inv_mul] at h1
    exact reflTransGen_walkStep_symm hS h1

theorem mem_reachSubgroup_iff (hS : UInv S) {u : Rˣ} :
    u ∈ reachSubgroup hS ↔ Relation.ReflTransGen (WalkStep S) 1 (u : R) := Iff.rfl

/-- A unit `w` with `w - 1 ∈ S` is joined to `1` by one step. -/
theorem mem_reachSubgroup_of (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) {w : Rˣ}
    (hw : (w : R) - 1 ∈ S) : w ∈ reachSubgroup hS :=
  Relation.ReflTransGen.single ⟨fun h => hnu 1 h isUnit_one, fun h => hnu _ h w.isUnit,
    (w : R) - 1, hw, by ring⟩

/-- the unit-walk lemma follows from `-1 ∈ reachSubgroup`. -/
theorem unitWalk_of_neg_one_mem (hS : UInv S) (h : (-1 : Rˣ) ∈ reachSubgroup hS) {u : R}
    (hu : IsUnit u) : Relation.ReflTransGen (WalkStep S) u (-u) :=
  unitWalk_of_one_to_neg_one hS (by simpa [mem_reachSubgroup_iff] using h) hu

end SkewRestorationClock
