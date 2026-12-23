/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cyclic.UnitWalkProof
import SkewRestorationClock.Cyclic.Generation

/-!
# Instances of the unit-walk lemma

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`).

`classesSet m D` is the union of the gcd classes `d ∈ D` of `ℤ/mℤ`.  If `D` consists of divisors of
`m`, has gcd `1` and does not contain `1`, it satisfies the hypotheses of the unit-walk lemma
(`unitWalk_classes`).  The statement is instantiated at `m = 105`, `D = {15, 35, 21}` (the case in
which no walk of two steps joins `1` to `-1`), at the even moduli `m = 30`, `D = {5, 6}`, `m = 12`,
`D = {3, 4}`, and `m = 72`, `D = {8, 9}`, where both `2` and `3` occur to powers above one.

Sorry-free.
-/

namespace SkewRestorationClock

/-- The union of the gcd classes `d ∈ D` of `ℤ/mℤ`. -/
def classesSet (m : ℕ) (D : Finset ℕ) : Set (ZMod m) := {x | gcdClass m x ∈ D}

theorem classesSet_isGcdClassUnion (m : ℕ) (D : Finset ℕ) : IsGcdClassUnion (classesSet m D) := by
  intro x y h hx
  simp only [classesSet, Set.mem_ofPred_eq] at hx ⊢
  rwa [← h]

theorem classesSet_no_units (m : ℕ) [NeZero m] (D : Finset ℕ) (h1 : 1 ∉ D) :
    ∀ s ∈ classesSet m D, ¬ IsUnit s := by
  intro s hs hu
  simp only [classesSet, Set.mem_ofPred_eq] at hs
  have hcop : Nat.Coprime s.val m := by
    have : IsUnit ((s.val : ℕ) : ZMod m) := by rwa [ZMod.natCast_zmod_val]
    exact (ZMod.isUnit_iff_coprime _ _).mp this
  have : gcdClass m s = 1 := hcop
  rw [this] at hs
  exact h1 hs

theorem classesSet_closure (m : ℕ) [NeZero m] (D : Finset ℕ) (hdvd : ∀ d ∈ D, d ∣ m)
    (hg : D.gcd id = 1) : AddSubgroup.closure (classesSet m D) = ⊤ := by
  have hsub : ((↑) : ℕ → ZMod m) '' (D : Set ℕ) ⊆ classesSet m D := by
    rintro _ ⟨d, hd, rfl⟩
    simp only [classesSet, Set.mem_ofPred_eq, gcdClass]
    have : ((d : ℕ) : ZMod m).val = d % m := ZMod.val_natCast m d
    rw [this]
    have : Nat.gcd (d % m) m = Nat.gcd d m := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    rw [this, Nat.gcd_eq_left (hdvd d hd)]
    exact hd
  have hle := AddSubgroup.closure_mono hsub
  rw [closure_natCast_image, hg] at hle
  have h1 : (1 : ZMod m) ∈ AddSubgroup.closure (classesSet m D) :=
    hle (by simpa using AddSubgroup.mem_zmultiples ((1 : ℕ) : ZMod m))
  rw [eq_top_iff]
  intro x _
  have := AddSubgroup.nsmul_mem _ h1 x.val
  simpa using this

/-- **The hypotheses of the unit-walk lemma for a union of gcd classes.** -/
theorem unitWalk_classes (m : ℕ) [NeZero m] (D : Finset ℕ) (hdvd : ∀ d ∈ D, d ∣ m)
    (hg : D.gcd id = 1) (h1 : 1 ∉ D) {u : ZMod m} (hu : IsUnit u) :
    Relation.ReflTransGen (WalkStep (classesSet m D)) u (-u) :=
  unitWalkStatement m (classesSet m D) (classesSet_isGcdClassUnion m D)
    (classesSet_closure m D hdvd hg) (classesSet_no_units m D h1) u hu

/-- `m = 105`, `S` the gcd classes `15, 35, 21`: no walk of two steps joins `1` to `-1`. -/
example : Relation.ReflTransGen (WalkStep (classesSet 105 {15, 35, 21})) 1 (-1) := by
  simpa using unitWalk_classes 105 {15, 35, 21} (by decide) (by decide) (by decide)
    (isUnit_one (M := ZMod 105))

/-- `m = 30`, `S` the gcd classes `5, 6`: the odd class `5` is the only one that is a unit at `3`,
and the walk has four odd steps. -/
example : Relation.ReflTransGen (WalkStep (classesSet 30 {5, 6})) 1 (-1) := by
  simpa using unitWalk_classes 30 {5, 6} (by decide) (by decide) (by decide)
    (isUnit_one (M := ZMod 30))

/-- `m = 12`, `S` the gcd classes `3, 4`. -/
example : Relation.ReflTransGen (WalkStep (classesSet 12 {3, 4})) 1 (-1) := by
  simpa using unitWalk_classes 12 {3, 4} (by decide) (by decide) (by decide)
    (isUnit_one (M := ZMod 12))

/-- `m = 72`, `S` the gcd classes `8, 9`: both `2` and `3` occur to powers above one. -/
example : Relation.ReflTransGen (WalkStep (classesSet 72 {8, 9})) 1 (-1) := by
  simpa using unitWalk_classes 72 {8, 9} (by decide) (by decide) (by decide)
    (isUnit_one (M := ZMod 72))

end SkewRestorationClock
