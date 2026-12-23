/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/PiModel.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.Reach
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# the unit-walk lemma in the product of the prime-power coordinates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`).

By the Chinese remainder theorem `ℤ/mℤ` is a product of the rings `ℤ/p^kℤ`; a set stable under
units is a union of products of valuation classes.  This file sets up the product model.

* `Coord A`: a commutative ring with a residue map to `ZMod p` that detects units; `zmodCoord`
  is `ℤ/p^kℤ`.
* `piReach hS`: the units of the product joined to `1`, a subgroup of the product of the unit
  groups.
* `mulSingle_mem_piReach_of_gauge`: from one unit `g` with `g - 1 ∈ S`, multiplication of the
  `i`-th coordinate by `σ` stays in the reachable subgroup whenever `σ g_i - 1` is a unit
  (the unit orbit of `g - 1` contains the new `g' - 1`).
* `coord_units_eq_top`, `coord_units_residue_one`: a subgroup of the unit group of a coordinate
  that contains every unit with residue other than `θ` is everything when `p ≥ 5`, and contains
  the residue-one units when `p = 3`.

Sorry-free.
-/

namespace SkewRestorationClock

/-- A coordinate ring: a commutative ring with a ring map to `ZMod p` (`p` prime) that is onto and
detects units. -/
structure Coord (A : Type*) [CommRing A] where
  /-- The residue characteristic. -/
  p : ℕ
  prime : p.Prime
  /-- The residue map. -/
  ρ : A →+* ZMod p
  isUnit_iff : ∀ x, IsUnit x ↔ ρ x ≠ 0
  surj : Function.Surjective ρ

namespace Coord

variable {A : Type*} [CommRing A] (c : Coord A)

instance : Fact c.p.Prime := ⟨c.prime⟩

theorem ρ_eq_zero_iff {x : A} : c.ρ x = 0 ↔ ¬ IsUnit x := by
  rw [c.isUnit_iff]; simp

/-- Every nonzero residue is the residue of a unit. -/
theorem exists_unit_lift {r : ZMod c.p} (hr : r ≠ 0) : ∃ σ : Aˣ, c.ρ σ = r := by
  obtain ⟨x, hx⟩ := c.surj r
  have hu : IsUnit x := (c.isUnit_iff x).mpr (by rw [hx]; exact hr)
  exact ⟨hu.unit, by simpa using hx⟩

theorem ρ_unit_ne_zero (σ : Aˣ) : c.ρ σ ≠ 0 := (c.isUnit_iff _).mp σ.isUnit

/-- `2` is a unit in a coordinate of odd residue characteristic. -/
theorem isUnit_two (h : c.p ≠ 2) : IsUnit (2 : A) := by
  rw [c.isUnit_iff]
  intro h0
  rw [map_ofNat] at h0
  have : ((2 : ℕ) : ZMod c.p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq c.prime Nat.prime_two).mp this
  exact h this

end Coord

/-- The coordinate ring `ℤ/p^kℤ`. -/
def zmodCoord (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : Coord (ZMod (p ^ k)) where
  p := p
  prime := hp
  ρ := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  isUnit_iff := by
    intro x
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hx : x = ((x.val : ℕ) : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
    rw [hx, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, map_natCast, Ne,
      ZMod.natCast_eq_zero_iff]
  surj := ZMod.castHom_surjective _

/-! ### Generation of the unit group of a coordinate -/

section Generation

variable {A : Type*} [CommRing A] (c : Coord A)

/-- A residue other than `0`, `a`, `b` exists once the residue field has at least `5` elements. -/
theorem exists_residue_avoiding (hp : 5 ≤ c.p) (a b : ZMod c.p) :
    ∃ r : ZMod c.p, r ≠ 0 ∧ r ≠ a ∧ r ≠ b := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (ZMod c.p)) ⊆ {0, a, b} := by
    intro r _
    by_cases h0 : r = 0
    · simp [h0]
    by_cases h1 : r = a
    · simp [h1]
    · simp [h r h0 h1]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, ZMod.card] at hcard
  have := Finset.card_le_three (a := (0 : ZMod c.p)) (b := a) (c := b)
  omega

/-- For `p ≥ 5`: a subgroup of the unit group containing every unit whose residue is not `θ` is
the whole unit group. -/
theorem coord_units_eq_top (hp : 5 ≤ c.p) (K : Subgroup Aˣ) (θ : ZMod c.p)
    (h : ∀ σ : Aˣ, c.ρ σ ≠ θ → σ ∈ K) : K = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨w, hw⟩ := u.isUnit.map c.ρ
  obtain ⟨r, hr0, hrθ, hru⟩ := exists_residue_avoiding c hp θ (θ * ((w⁻¹ : (ZMod c.p)ˣ) : ZMod c.p))
  obtain ⟨τ, hτ⟩ := c.exists_unit_lift hr0
  have h1 : τ ∈ K := h τ (by rw [hτ]; exact hrθ)
  have h2 : τ * u ∈ K := by
    refine h _ ?_
    intro heq
    rw [Units.val_mul, map_mul, hτ, ← hw] at heq
    apply hru
    rw [← heq]
    simp
  have := K.mul_mem h2 (K.inv_mem h1)
  simpa [mul_comm, mul_assoc] using this

/-- For `p = 3`: a subgroup of the unit group containing every unit whose residue is not `-1`
contains the units of residue `1`. -/
theorem coord_units_residue_one (hp : c.p = 3) (K : Subgroup Aˣ)
    (h : ∀ σ : Aˣ, c.ρ σ ≠ -1 → σ ∈ K) (σ : Aˣ) (hσ : c.ρ σ = 1) : σ ∈ K :=
  h σ (by
    rw [hσ]
    intro h1
    have h2 : (1 : ZMod c.p) + 1 = 0 := by
      nth_rewrite 2 [h1]
      ring
    have h3 : ((2 : ℕ) : ZMod c.p) = 0 := by
      rw [show ((2 : ℕ) : ZMod c.p) = 1 + 1 by norm_num]
      exact h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := (Nat.prime_dvd_prime_iff_eq c.prime Nat.prime_two).mp h3
    omega)

end Generation

/-! ### The reachable subgroup of a product -/

section Model

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  {S : Set (∀ i, A i)}

/-- The coordinates of a product of units, as an element of the product ring. -/
def piVal (g : ∀ i, (A i)ˣ) : ∀ i, A i := fun i => (g i : A i)

/-- The units of the product joined to `1` by a walk in the complement of `S`, as a subgroup of the
product of the unit groups. -/
def piReach (hS : UInv S) : Subgroup (∀ i, (A i)ˣ) :=
  (reachSubgroup hS).comap
    (MulEquiv.piUnits.symm : (∀ i, (A i)ˣ) ≃* (∀ i, A i)ˣ).toMonoidHom

omit [DecidableEq ι] in
theorem mem_piReach_iff (hS : UInv S) {g : ∀ i, (A i)ˣ} :
    g ∈ piReach hS ↔ Relation.ReflTransGen (WalkStep S) 1 (piVal g) := Iff.rfl

omit [DecidableEq ι] in
/-- A unit `g` with `g - 1 ∈ S` is in the reachable subgroup. -/
theorem mem_piReach_of_sub (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) {g : ∀ i, (A i)ˣ}
    (h : piVal g - 1 ∈ S) : g ∈ piReach hS :=
  mem_reachSubgroup_of hS hnu (w := MulEquiv.piUnits.symm g) h

/-- **The gauge step.**  If `g` is a unit with `g - 1 ∈ S`, then multiplying the `i`-th coordinate
of `g` by a unit `σ` stays in the reachable subgroup whenever `g_i - 1` and `σ g_i - 1` are units:
the new `g' - 1` is a unit multiple of `g - 1`.  Hence the unit supported at `i` with value `σ` is
reachable. -/
theorem mulSingle_mem_piReach_of_gauge (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s)
    {g : ∀ i, (A i)ˣ} (hg : piVal g - 1 ∈ S) (i : ι) (hi : IsUnit ((g i : A i) - 1))
    (σ : (A i)ˣ) (hσ : IsUnit ((σ : A i) * g i - 1)) :
    (Pi.mulSingle i σ : ∀ j, (A j)ˣ) ∈ piReach hS := by
  have hgm : g ∈ piReach hS := mem_piReach_of_sub hS hnu hg
  have hinv : ((hi.unit⁻¹ : (A i)ˣ) : A i) * ((g i : A i) - 1) = 1 := by
    have := hi.unit.inv_mul
    simp only [IsUnit.unit_spec] at this
    exact this
  set ω : ∀ j, A j := Function.update 1 i (((σ : A i) * g i - 1) * ((hi.unit⁻¹ : (A i)ˣ) : A i))
    with hω
  have hωu : IsUnit ω := by
    rw [Pi.isUnit_iff]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [hω, Function.update_self]
      exact hσ.mul (Units.isUnit _)
    · rw [hω, Function.update_of_ne hj]
      exact isUnit_one
  have hg'sub : piVal (g * Pi.mulSingle i σ) - 1 = ω * (piVal g - 1) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [piVal, Pi.sub_apply, Pi.mul_apply, Units.val_mul, Pi.mulSingle_eq_same,
        Pi.one_apply, hω, Function.update_self]
      calc (g j : A j) * σ - 1 = ((σ : A j) * g j - 1) * 1 := by ring
        _ = ((σ : A j) * g j - 1) * (((hi.unit⁻¹ : (A j)ˣ) : A j) * ((g j : A j) - 1)) := by
          rw [hinv]
        _ = _ := by ring
    · simp only [piVal, Pi.sub_apply, Pi.mul_apply, Units.val_mul,
        Pi.mulSingle_eq_of_ne hj, hω, Function.update_of_ne hj, Pi.one_apply]
      simp
  have hmem : piVal (g * Pi.mulSingle i σ) - 1 ∈ S := by
    rw [hg'sub]
    exact hS ω hωu _ hg
  have hg' := mem_piReach_of_sub hS hnu hmem
  have := (piReach hS).mul_mem hg' ((piReach hS).inv_mem hgm)
  have e : g * Pi.mulSingle i σ * g⁻¹ = Pi.mulSingle i σ := by
    rw [mul_comm g, mul_assoc, mul_inv_cancel, mul_one]
  rwa [e] at this

omit [DecidableEq ι] in
/-- **The unit step.**  Let `s ∈ S` be such that every coordinate where `s` is a unit has odd
residue characteristic.  Multiplying `s` by a unit that normalizes its unit coordinates to `1`
gives an element of `S`; adding `1` gives a unit `g` (the coordinate is `2` where `s` is a unit,
and `1 +` a nonunit elsewhere), with `g - 1 ∈ S`. -/
theorem exists_unit_step (c : ∀ i, Coord (A i)) (hS : UInv S) {s : ∀ i, A i} (hs : s ∈ S)
    (hodd : ∀ i, IsUnit (s i) → (c i).p ≠ 2) :
    ∃ g : ∀ i, (A i)ˣ, piVal g - 1 ∈ S ∧ ∀ i, IsUnit (s i) → (g i : A i) = 2 := by
  classical
  let u : ∀ i, A i := fun i =>
    if h : IsUnit (s i) then ((h.unit⁻¹ : (A i)ˣ) : A i) else 1
  have hu : IsUnit u := by
    rw [Pi.isUnit_iff]
    intro i
    by_cases h : IsUnit (s i)
    · simp only [u, h, ↓reduceDIte]; exact Units.isUnit _
    · simp only [u, h, ↓reduceDIte]; exact isUnit_one
  have hus : ∀ i, IsUnit (s i) → u i * s i = 1 := by
    intro i h
    have := h.unit.inv_mul
    simp only [u, h, ↓reduceDIte]
    simpa [IsUnit.unit_spec] using this
  have hus' : ∀ i, ¬ IsUnit (s i) → u i * s i = s i := by
    intro i h
    simp [u, h]
  have hc : ∀ i, IsUnit (1 + u i * s i) := by
    intro i
    by_cases h : IsUnit (s i)
    · rw [hus i h, one_add_one_eq_two]
      exact (c i).isUnit_two (hodd i h)
    · rw [hus' i h, (c i).isUnit_iff, map_add, map_one, (c i).ρ_eq_zero_iff.mpr h, add_zero]
      exact one_ne_zero
  refine ⟨fun i => (hc i).unit, ?_, ?_⟩
  · have : piVal (fun i => (hc i).unit) - 1 = u * s := by
      funext i
      simp [piVal, IsUnit.unit_spec]
    rw [this]
    exact hS u hu s hs
  · intro i h
    simp [IsUnit.unit_spec, hus i h, one_add_one_eq_two]

end Model

end SkewRestorationClock
