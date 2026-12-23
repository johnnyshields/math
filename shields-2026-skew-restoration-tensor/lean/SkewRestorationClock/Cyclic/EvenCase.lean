/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/EvenCase.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.OddCase

/-!
# the unit-walk lemma, a coordinate of residue characteristic `2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`), the case in which one coordinate `i₂` has residue characteristic
`2`.

Write `w₂` for the element with `2` at `i₂` and `1` elsewhere.  If `w₂ ∈ S` the unit orbit of `w₂`
contains `-2`, and one step joins `1` to `-1`.  Otherwise every element `x` with `x_{i₂} = 2` and
units elsewhere lies outside `S`; walks of two steps through such a vertex (odd steps at `i₂`)
reach every unit at the coordinate `i₂`, and at the other coordinates the units whose residue is
not `2`.  At the coordinate of characteristic `3` a walk of two steps through a vertex of this kind,
or of four steps through vertices that are units at `i₂` and nonunits at the `3`-coordinate,
supplies a reachable unit of residue `2`.

Sorry-free.
-/

namespace SkewRestorationClock

section Even

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  (c : ∀ i, Coord (A i)) {S : Set (∀ i, A i)}

omit [DecidableEq ι] in
/-- An element of the unit orbit of `s`, with prescribed values: at the unit coordinates of `s` the
value `β`, at the others `γ` times `s`. -/
theorem exists_orbit_elem (hS : UInv S) {s : ∀ i, A i} (hs : s ∈ S) (β γ : ∀ i, A i)
    (hβ : ∀ i, IsUnit (s i) → IsUnit (β i)) (hγ : ∀ i, ¬ IsUnit (s i) → IsUnit (γ i)) :
    ∃ b ∈ S, ∀ i, (IsUnit (s i) → b i = β i) ∧ (¬ IsUnit (s i) → b i = γ i * s i) := by
  classical
  let u : ∀ i, A i := fun i =>
    if h : IsUnit (s i) then β i * ((h.unit⁻¹ : (A i)ˣ) : A i) else γ i
  have hu : IsUnit u := by
    rw [Pi.isUnit_iff]
    intro i
    by_cases h : IsUnit (s i)
    · simp only [u, h, ↓reduceDIte]
      exact (hβ i h).mul (Units.isUnit _)
    · simp only [u, h, ↓reduceDIte]
      exact hγ i h
  refine ⟨u * s, hS u hu s hs, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hinv := h.unit.inv_mul
    simp only [IsUnit.unit_spec] at hinv
    simp only [Pi.mul_apply, u, h, ↓reduceDIte]
    calc β i * ((h.unit⁻¹ : (A i)ˣ) : A i) * s i
        = β i * (((h.unit⁻¹ : (A i)ˣ) : A i) * s i) := by ring
      _ = β i := by rw [hinv, mul_one]
  · simp [Pi.mul_apply, u, h]

omit [DecidableEq ι] in
/-- **A walk of two steps.**  If `a, b ∈ S`, the vertex `1 + a` is outside `S`, and `1 + a + b` is a
unit, then the unit `1 + a + b` is joined to `1`. -/
theorem twoStep_mem_piReach (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) {a b : ∀ i, A i}
    (ha : a ∈ S) (hb : b ∈ S) (hx : 1 + a ∉ S) (hy : ∀ i, IsUnit (1 + a i + b i)) :
    (fun i => (hy i).unit : ∀ i, (A i)ˣ) ∈ piReach hS := by
  have hyu : IsUnit (1 + a + b) := Pi.isUnit_iff.mpr hy
  rw [mem_piReach_iff]
  have e : piVal (fun i => (hy i).unit : ∀ i, (A i)ˣ) = 1 + a + b := by
    funext i
    simp [piVal, IsUnit.unit_spec]
  rw [e]
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single
    ⟨fun h => hnu 1 h isUnit_one, hx, a, ha, rfl⟩) ⟨hx, fun h => hnu _ h hyu, b, hb, rfl⟩

/-- The element with `2` at `i₂` and `1` elsewhere. -/
def w2 (i₂ : ι) : ∀ i, A i := Function.update 1 i₂ 2

/-- A vertex with `2` at `i₂` and units elsewhere is in the unit orbit of `w₂`, hence outside `S`
when `w₂` is. -/
theorem notMem_of_wtype (hS : UInv S) (i₂ : ι) (hw2 : w2 i₂ ∉ S) {x : ∀ i, A i}
    (hx2 : x i₂ = 2) (hxu : ∀ k, k ≠ i₂ → IsUnit (x k)) : x ∉ S := by
  intro hxS
  let u : ∀ i, A i := Function.update x i₂ 1
  have hu : IsUnit u := by
    rw [Pi.isUnit_iff]
    intro k
    by_cases hk : k = i₂
    · subst hk; simp [u]
    · simp only [u, Function.update_of_ne hk]; exact hxu k hk
  have e : x = u * w2 i₂ := by
    funext k
    by_cases hk : k = i₂
    · subst hk; simp [u, w2, hx2]
    · simp [u, w2, Function.update_of_ne hk]
  rw [e] at hxS
  exact hw2 ((hS.mul_unit_mem_iff hu).mp hxS)

theorem isUnit_one_add_of_nonunit {B : Type*} [CommRing B] (cB : Coord B) {x : B}
    (hx : ¬ IsUnit x) : IsUnit (1 + x) := by
  rw [cB.isUnit_iff, map_add, map_one, cB.ρ_eq_zero_iff.mpr hx, add_zero]
  exact one_ne_zero

/-- **The first step through a vertex of type `w₂`.**  For an odd `s₀ ∈ S` (a unit at `i₂`), the
unit-orbit element `a` that is `1` at the unit coordinates of `s₀` and `s₀` elsewhere gives a vertex
`1 + a ∉ S`, equal to `2` at `i₂` and a unit elsewhere. -/
theorem first_step (hS : UInv S) (i₂ : ι) (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S)
    {s₀ : ∀ i, A i} (hs₀ : s₀ ∈ S) (hodd : IsUnit (s₀ i₂)) :
    ∃ a ∈ S, 1 + a ∉ S ∧ (∀ k, IsUnit (s₀ k) → a k = 1) ∧ (∀ k, ¬ IsUnit (s₀ k) → a k = s₀ k) ∧
      (∀ k, k ≠ i₂ → IsUnit (1 + a k)) := by
  obtain ⟨a, haS, ha⟩ := exists_orbit_elem hS hs₀ 1 1 (fun _ _ => isUnit_one)
    (fun _ _ => isUnit_one)
  have h1 : ∀ k, IsUnit (s₀ k) → a k = 1 := fun k h => by simpa using (ha k).1 h
  have h2 : ∀ k, ¬ IsUnit (s₀ k) → a k = s₀ k := fun k h => by simpa using (ha k).2 h
  have hu : ∀ k, k ≠ i₂ → IsUnit (1 + a k) := by
    intro k hk
    by_cases h : IsUnit (s₀ k)
    · rw [h1 k h, one_add_one_eq_two]
      exact (c k).isUnit_two (hne k hk)
    · rw [h2 k h]
      exact isUnit_one_add_of_nonunit (c k) h
  refine ⟨a, haS, ?_, h1, h2, hu⟩
  refine notMem_of_wtype hS i₂ hw2 ?_ (fun k hk => by simpa using hu k hk)
  simp [h1 i₂ hodd, one_add_one_eq_two]

/-- **Two odd steps reach `σ` at a unit coordinate.**  Let `s₀ ∈ S` be odd (a unit at `i₂`) with
`w₂ ∉ S`, `s₀` a unit at `j`, and `σ` a unit at `j` with `σ - 2` a unit.  Then the unit supported
at `j` with value `σ` is joined to `1` by a walk of two steps. -/
theorem mem_coordReach_of_odd_step (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S) {s₀ : ∀ i, A i} (hs₀ : s₀ ∈ S)
    (hodd : IsUnit (s₀ i₂)) (j : ι) (hj : IsUnit (s₀ j)) (σ : (A j)ˣ)
    (hσ : IsUnit ((σ : A j) - 2)) : σ ∈ coordReach hS j := by
  obtain ⟨a, haS, hx, ha1, ha2, -⟩ := first_step c hS i₂ hne hw2 hs₀ hodd
  let β : ∀ k, A k := Function.update (fun k : ι => (-1 : A k)) j ((σ : A j) - 2)
  let γ : ∀ k, A k := fun k => -1
  have hβ : ∀ k, IsUnit (s₀ k) → IsUnit (β k) := by
    intro k _
    by_cases hk : k = j
    · subst hk; simpa [β] using hσ
    · simp only [β, Function.update_of_ne hk]; exact isUnit_one.neg
  obtain ⟨b, hbS, hb⟩ := exists_orbit_elem hS hs₀ β γ hβ (fun k _ => isUnit_one.neg)
  have hyk : ∀ k, 1 + a k + b k = (((Pi.mulSingle j σ : ∀ l, (A l)ˣ) k : (A k)ˣ) : A k) := by
    intro k
    by_cases hk : k = j
    · subst hk
      have h1 := ha1 k hj
      have h2 := (hb k).1 hj
      simp only [β, Function.update_self] at h2
      rw [h1, h2]
      simp only [Pi.mulSingle_eq_same]
      ring
    · rw [Pi.mulSingle_eq_of_ne hk, Units.val_one]
      by_cases hu : IsUnit (s₀ k)
      · rw [ha1 k hu, (hb k).1 hu]
        simp only [β, Function.update_of_ne hk]
        ring
      · rw [ha2 k hu, (hb k).2 hu]
        simp only [γ]
        ring
  have hy : ∀ k, IsUnit (1 + a k + b k) := fun k => by rw [hyk k]; exact Units.isUnit _
  have hmem := twoStep_mem_piReach hS hnu haS hbS hx hy
  have e : (fun i => (hy i).unit : ∀ i, (A i)ˣ) = Pi.mulSingle j σ := by
    funext k
    apply Units.ext
    simp only [IsUnit.unit_spec]
    exact hyk k
  rw [e] at hmem
  exact hmem

omit [DecidableEq ι] in
theorem two_eq_zero_of_p_two {B : Type*} [CommRing B] (cB : Coord B) (h : cB.p = 2) :
    (2 : ZMod cB.p) = 0 := by
  have : ((2 : ℕ) : ZMod cB.p) = 0 := by rw [ZMod.natCast_eq_zero_iff, h]
  exact_mod_cast this

omit [DecidableEq ι] in
theorem two_eq_neg_one_of_p_three {B : Type*} [CommRing B] (cB : Coord B) (h : cB.p = 3) :
    (2 : ZMod cB.p) = -1 := by
  have h3 : ((3 : ℕ) : ZMod cB.p) = 0 := by rw [ZMod.natCast_eq_zero_iff, h]
  have h3' : (3 : ZMod cB.p) = 0 := by exact_mod_cast h3
  linear_combination h3'

/-- **The coordinate `i₂`.**  Every unit at `i₂` is reachable. -/
theorem coordReach_two_eq_top (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hi2 : (c i₂).p = 2) (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S)
    (hgen : ∃ s ∈ S, IsUnit (s i₂)) : coordReach hS i₂ = ⊤ := by
  obtain ⟨s₀, hs₀, hodd⟩ := hgen
  rw [eq_top_iff]
  intro t _
  refine mem_coordReach_of_odd_step c hS hnu i₂ hne hw2 hs₀ hodd i₂ hodd t ?_
  rw [(c i₂).isUnit_iff, map_sub, map_ofNat, two_eq_zero_of_p_two (c i₂) hi2, sub_zero]
  exact (c i₂).ρ_unit_ne_zero t

/-- **Coordinates of characteristic at least `5`.**  Every unit is reachable. -/
theorem coordReach_eq_top_even (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S) (j : ι)
    (hp : 5 ≤ (c j).p) (hgen : ∃ s ∈ S, IsUnit (s j)) : coordReach hS j = ⊤ := by
  obtain ⟨s₀, hs₀, hj⟩ := hgen
  by_cases hodd : IsUnit (s₀ i₂)
  · refine coord_units_eq_top (c j) hp _ 2 ?_
    intro σ hσ
    refine mem_coordReach_of_odd_step c hS hnu i₂ hne hw2 hs₀ hodd j hj σ ?_
    rw [(c j).isUnit_iff, map_sub, map_ofNat]
    exact sub_ne_zero.mpr hσ
  · obtain ⟨g, hg, hgi⟩ := exists_unit_step c hS hs₀ (fun k hk => by
      refine hne k (fun h => hodd (h ▸ hk)))
    exact coordReach_eq_top_of_five c hS hnu hg j (hgi j hj) hp

/-- **The coordinate of characteristic `3`.**  The units of residue `1` are reachable. -/
theorem mem_coordReach_residue_one_even (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S) (j : ι)
    (hp : (c j).p = 3) (hgen : ∃ s ∈ S, IsUnit (s j)) (σ : (A j)ˣ) (hσ : (c j).ρ σ = 1) :
    σ ∈ coordReach hS j := by
  obtain ⟨s₀, hs₀, hj⟩ := hgen
  by_cases hodd : IsUnit (s₀ i₂)
  · refine coord_units_residue_one (c j) hp (coordReach hS j) ?_ σ hσ
    intro τ hτ
    refine mem_coordReach_of_odd_step c hS hnu i₂ hne hw2 hs₀ hodd j hj τ ?_
    rw [(c j).isUnit_iff, map_sub, map_ofNat, two_eq_neg_one_of_p_three (c j) hp]
    exact sub_ne_zero.mpr hτ
  · obtain ⟨g, hg, hgi⟩ := exists_unit_step c hS hs₀ (fun k hk => by
      refine hne k (fun h => hodd (h ▸ hk)))
    exact mem_coordReach_residue_one c hS hnu hg j (hgi j hj) hp σ hσ

theorem isUnit_add_of_nonunit {B : Type*} [CommRing B] (cB : Coord B) {x z : B} (hx : IsUnit x)
    (hz : ¬ IsUnit z) : IsUnit (x + z) := by
  rw [cB.isUnit_iff, map_add, cB.ρ_eq_zero_iff.mpr hz, add_zero]
  exact (cB.isUnit_iff x).mp hx

/-- **A reachable unit of residue `2`, case (a).**  If some even element of `S` is a unit at `j`, a
unit step reaches a unit with value `2` at `j`. -/
theorem exists_reachable_two_even (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (j : ι) {s₀ : ∀ i, A i} (hs₀ : s₀ ∈ S)
    (hj : IsUnit (s₀ j)) (hev : ¬ IsUnit (s₀ i₂)) :
    ∃ y : ∀ k, (A k)ˣ, y ∈ piReach hS ∧ (c j).ρ (y j) = 2 := by
  obtain ⟨g, hg, hgi⟩ := exists_unit_step c hS hs₀ (fun k hk => by
    refine hne k (fun h => hev (h ▸ hk)))
  exact ⟨g, mem_piReach_of_sub hS hnu hg, by rw [hgi j hj, map_ofNat]⟩

/-- **A reachable unit of residue `2`, case (b1).**  Suppose `i₂ ≠ j`, `w₂ ∉ S`, and some odd
`s ∈ S` is a nonunit at `j`, while an odd `s* ∈ S` is a unit at `j`.  A walk of two steps through a
vertex of type `w₂` reaches a unit with residue `2` at `j`. -/
theorem exists_reachable_two_odd_nonunit (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hi2 : (c i₂).p = 2) (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S) (j : ι)
    {s : ∀ i, A i} (hs : s ∈ S) (hsodd : IsUnit (s i₂)) (hsj : ¬ IsUnit (s j))
    {s' : ∀ i, A i} (hs' : s' ∈ S) (hs'odd : IsUnit (s' i₂)) (hs'j : IsUnit (s' j)) :
    ∃ y : ∀ k, (A k)ˣ, y ∈ piReach hS ∧ (c j).ρ (y j) = 2 := by
  have hji : j ≠ i₂ := fun h => hsj (h ▸ hsodd)
  obtain ⟨a, haS, hx, ha1, ha2, hxu⟩ := first_step c hS i₂ hne hw2 hs hsodd
  let β : ∀ k, A k := Function.update (fun k => 1 + a k) i₂ 1
  obtain ⟨b, hbS, hb⟩ := exists_orbit_elem hS hs' β (fun _ => 1) (by
    intro k _
    by_cases hk : k = i₂
    · subst hk; simp [β]
    · simp only [β, Function.update_of_ne hk]; exact hxu k hk) (fun _ _ => isUnit_one)
  have hy : ∀ k, IsUnit (1 + a k + b k) := by
    intro k
    by_cases hu : IsUnit (s' k)
    · rw [(hb k).1 hu]
      by_cases hk : k = i₂
      · subst hk
        simp only [β, Function.update_self]
        rw [ha1 k hsodd, (c k).isUnit_iff]
        have h3 : (1 + 1 + 1 : ZMod (c k).p) = 1 := by
          have := two_eq_zero_of_p_two (c k) hi2
          linear_combination this
        simp only [map_add, map_one]
        rw [h3]
        exact one_ne_zero
      · simp only [β, Function.update_of_ne hk]
        have : 1 + a k + (1 + a k) = 2 * (1 + a k) := by ring
        rw [this]
        exact ((c k).isUnit_two (hne k hk)).mul (hxu k hk)
    · rw [(hb k).2 hu, one_mul]
      have hk : k ≠ i₂ := fun h => hu (h ▸ hs'odd)
      exact isUnit_add_of_nonunit (c k) (hxu k hk) hu
  have hmem := twoStep_mem_piReach hS hnu haS hbS hx hy
  refine ⟨_, hmem, ?_⟩
  simp only [IsUnit.unit_spec]
  rw [(hb j).1 hs'j]
  simp only [β, Function.update_of_ne hji]
  have e : 1 + a j + (1 + a j) = 2 * (1 + a j) := by ring
  rw [e, map_mul, map_ofNat, map_add, map_one, ha2 j hsj, (c j).ρ_eq_zero_iff.mpr hsj]
  ring

omit [DecidableEq ι] in
theorem isUnit_intCast_of_sign {B : Type*} [CommRing B] {e : ℤ} (he : e = 1 ∨ e = -1) :
    IsUnit ((e : ℤ) : B) := by
  rcases he with rfl | rfl <;> simp

/-- An element of the unit orbit of `s₀` with signs: `e₂` at `i₂`, `e₃` at `j` and `e₀` at the
other unit coordinates of `s₀`, `e₀ s₀` at the nonunit coordinates. -/
theorem exists_orbit_signs (hS : UInv S) {s₀ : ∀ i, A i} (hs₀ : s₀ ∈ S) (i₂ j : ι) (hji : j ≠ i₂)
    {e₀ e₂ e₃ : ℤ} (h0 : e₀ = 1 ∨ e₀ = -1) (h2 : e₂ = 1 ∨ e₂ = -1) (h3 : e₃ = 1 ∨ e₃ = -1) :
    ∃ b ∈ S, (IsUnit (s₀ i₂) → b i₂ = e₂) ∧ (IsUnit (s₀ j) → b j = e₃) ∧
      (∀ k, k ≠ i₂ → k ≠ j → IsUnit (s₀ k) → b k = e₀) ∧
      (∀ k, ¬ IsUnit (s₀ k) → b k = e₀ * s₀ k) := by
  let β : ∀ k, A k :=
    Function.update (Function.update (fun k => ((e₀ : ℤ) : A k)) i₂ ((e₂ : ℤ) : A i₂)) j
      ((e₃ : ℤ) : A j)
  obtain ⟨b, hbS, hb⟩ := exists_orbit_elem hS hs₀ β (fun k => ((e₀ : ℤ) : A k)) (by
    intro k _
    by_cases hkj : k = j
    · subst hkj; simpa [β] using isUnit_intCast_of_sign h3
    by_cases hk2 : k = i₂
    · subst hk2; simpa [β, Function.update_of_ne hkj] using isUnit_intCast_of_sign h2
    · simpa [β, Function.update_of_ne hkj, Function.update_of_ne hk2] using
        isUnit_intCast_of_sign h0) (fun k _ => isUnit_intCast_of_sign h0)
  refine ⟨b, hbS, fun h => ?_, fun h => ?_, fun k hk2 hkj h => ?_, fun k h => (hb k).2 h⟩
  · rw [(hb i₂).1 h]; simp [β, Function.update_of_ne hji.symm]
  · rw [(hb j).1 h]; simp [β]
  · rw [(hb k).1 h]; simp [β, Function.update_of_ne hkj, Function.update_of_ne hk2]

omit [DecidableEq ι] in
/-- **A walk of four steps.** -/
theorem fourStep_mem_piReach (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s)
    {a₁ a₂ a₃ a₄ : ∀ i, A i} (h₁ : a₁ ∈ S) (h₂ : a₂ ∈ S) (h₃ : a₃ ∈ S) (h₄ : a₄ ∈ S)
    (hx₁ : 1 + a₁ ∉ S) (hx₂ : 1 + a₁ + a₂ ∉ S) (hx₃ : 1 + a₁ + a₂ + a₃ ∉ S)
    (hy : ∀ i, IsUnit (1 + a₁ i + a₂ i + a₃ i + a₄ i)) :
    (fun i => (hy i).unit : ∀ i, (A i)ˣ) ∈ piReach hS := by
  have hyu : IsUnit (1 + a₁ + a₂ + a₃ + a₄) := Pi.isUnit_iff.mpr hy
  rw [mem_piReach_iff]
  have e : piVal (fun i => (hy i).unit : ∀ i, (A i)ˣ) = 1 + a₁ + a₂ + a₃ + a₄ := by
    funext i
    simp [piVal, IsUnit.unit_spec]
  rw [e]
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single ⟨fun h => hnu 1 h isUnit_one, hx₁, a₁, h₁, rfl⟩)
    ⟨hx₁, hx₂, a₂, h₂, rfl⟩) ⟨hx₂, hx₃, a₃, h₃, rfl⟩) ⟨hx₃, fun h => hnu _ h hyu, a₄, h₄, rfl⟩

/-- **A reachable unit of residue `2`, case (b2).**  Suppose every odd element of `S` is a unit at
the coordinate `j` of characteristic `3`, `w₂ ∉ S`, and `s₀ ∈ S` is odd.  A walk of four steps
reaches a unit with residue `2` at `j`; the intermediate vertices are of type `w₂`, a unit at `i₂`
and a nonunit at `j`, and of type `w₂` again. -/
theorem exists_reachable_two_four (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hi2 : (c i₂).p = 2) (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2) (hw2 : w2 i₂ ∉ S) (j : ι)
    (hj3 : (c j).p = 3) (hb1 : ∀ s ∈ S, IsUnit (s i₂) → IsUnit (s j)) {s₀ : ∀ i, A i}
    (hs₀ : s₀ ∈ S) (hodd : IsUnit (s₀ i₂)) :
    ∃ y : ∀ k, (A k)ˣ, y ∈ piReach hS ∧ (c j).ρ (y j) = 2 := by
  have hji : j ≠ i₂ := by
    intro h
    have := hj3
    rw [h] at this
    omega
  have hj : IsUnit (s₀ j) := hb1 s₀ hs₀ hodd
  have h2z := two_eq_zero_of_p_two (c i₂) hi2
  have h3z : (3 : ZMod (c j).p) = 0 := by
    have : ((3 : ℕ) : ZMod (c j).p) = 0 := by rw [ZMod.natCast_eq_zero_iff, hj3]
    exact_mod_cast this
  have hjne : (c j).p ≠ 2 := hne j hji
  obtain ⟨a₁, h₁, h₁i, h₁j, h₁u, h₁n⟩ := exists_orbit_signs hS hs₀ i₂ j hji
    (e₀ := 1) (e₂ := 1) (e₃ := 1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨a₂, h₂, h₂i, h₂j, h₂u, h₂n⟩ := exists_orbit_signs hS hs₀ i₂ j hji
    (e₀ := -1) (e₂ := 1) (e₃ := 1) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨a₃, h₃, h₃i, h₃j, h₃u, h₃n⟩ := exists_orbit_signs hS hs₀ i₂ j hji
    (e₀ := 1) (e₂ := -1) (e₃ := 1) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  obtain ⟨a₄, h₄, h₄i, h₄j, h₄u, h₄n⟩ := exists_orbit_signs hS hs₀ i₂ j hji
    (e₀ := -1) (e₂ := -1) (e₃ := 1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have F2 : a₁ i₂ = 1 ∧ a₂ i₂ = 1 ∧ a₃ i₂ = -1 ∧ a₄ i₂ = -1 :=
    ⟨by simpa using h₁i hodd, by simpa using h₂i hodd, by simpa using h₃i hodd,
      by simpa using h₄i hodd⟩
  have Fj : a₁ j = 1 ∧ a₂ j = 1 ∧ a₃ j = 1 ∧ a₄ j = 1 :=
    ⟨by simpa using h₁j hj, by simpa using h₂j hj, by simpa using h₃j hj, by simpa using h₄j hj⟩
  have Fu : ∀ k, k ≠ i₂ → k ≠ j → IsUnit (s₀ k) →
      a₁ k = 1 ∧ a₂ k = -1 ∧ a₃ k = 1 ∧ a₄ k = -1 := fun k h2 hj' hu =>
    ⟨by simpa using h₁u k h2 hj' hu, by simpa using h₂u k h2 hj' hu,
      by simpa using h₃u k h2 hj' hu, by simpa using h₄u k h2 hj' hu⟩
  have Fn : ∀ k, ¬ IsUnit (s₀ k) →
      a₁ k = s₀ k ∧ a₂ k = -s₀ k ∧ a₃ k = s₀ k ∧ a₄ k = -s₀ k := fun k hu =>
    ⟨by simpa using h₁n k hu, by simpa using h₂n k hu, by simpa using h₃n k hu,
      by simpa using h₄n k hu⟩
  have h2uj : (2 : ZMod (c j).p) ≠ 0 := by
    have := ((c j).isUnit_iff 2).mp ((c j).isUnit_two hjne)
    rwa [map_ofNat] at this
  -- values at `j` of the partial sums
  have hx1j : (1 : A j) + a₁ j = 2 := by rw [Fj.1, one_add_one_eq_two]
  have hx3j : (c j).ρ (1 + a₁ j + a₂ j + a₃ j) = 1 := by
    rw [Fj.1, Fj.2.1, Fj.2.2.1]
    simp only [map_add, map_one]
    linear_combination h3z
  have hx2j : (c j).ρ (1 + a₁ j + a₂ j) = 0 := by
    rw [Fj.1, Fj.2.1]
    simp only [map_add, map_one]
    linear_combination h3z
  have hyj : (c j).ρ (1 + a₁ j + a₂ j + a₃ j + a₄ j) = 2 := by
    rw [Fj.1, Fj.2.1, Fj.2.2.1, Fj.2.2.2]
    simp only [map_add, map_one]
    linear_combination h3z
  have hx2i : (c i₂).ρ (1 + a₁ i₂ + a₂ i₂) = 1 := by
    rw [F2.1, F2.2.1]
    simp only [map_add, map_one]
    linear_combination h2z
  have hx₁ : 1 + a₁ ∉ S := by
    refine notMem_of_wtype hS i₂ hw2 (by simp [F2.1, one_add_one_eq_two]) ?_
    intro k hk
    simp only [Pi.add_apply, Pi.one_apply]
    by_cases hkj : k = j
    · subst hkj; rw [hx1j]; exact (c k).isUnit_two hjne
    by_cases hu : IsUnit (s₀ k)
    · rw [(Fu k hk hkj hu).1, one_add_one_eq_two]; exact (c k).isUnit_two (hne k hk)
    · rw [(Fn k hu).1]; exact isUnit_one_add_of_nonunit (c k) hu
  have hx₃ : 1 + a₁ + a₂ + a₃ ∉ S := by
    refine notMem_of_wtype hS i₂ hw2 ?_ ?_
    · simp only [Pi.add_apply, Pi.one_apply, F2.1, F2.2.1, F2.2.2.1]
      ring
    · intro k hk
      simp only [Pi.add_apply, Pi.one_apply]
      by_cases hkj : k = j
      · subst hkj
        rw [(c k).isUnit_iff]
        simpa only [Pi.add_apply, Pi.one_apply] using (by rw [hx3j]; exact one_ne_zero)
      by_cases hu : IsUnit (s₀ k)
      · rw [(Fu k hk hkj hu).1, (Fu k hk hkj hu).2.1, (Fu k hk hkj hu).2.2.1]
        have : (1 : A k) + 1 + -1 + 1 = 2 := by ring
        rw [this]; exact (c k).isUnit_two (hne k hk)
      · rw [(Fn k hu).1, (Fn k hu).2.1, (Fn k hu).2.2.1]
        have : (1 : A k) + s₀ k + -s₀ k + s₀ k = 1 + s₀ k := by ring
        rw [this]; exact isUnit_one_add_of_nonunit (c k) hu
  have hx₂ : 1 + a₁ + a₂ ∉ S := by
    intro hm
    have hi := hb1 _ hm
    have hiu : IsUnit ((1 + a₁ + a₂) i₂) := by
      simp only [Pi.add_apply, Pi.one_apply]
      rw [(c i₂).isUnit_iff, hx2i]
      exact one_ne_zero
    have hju := hi hiu
    simp only [Pi.add_apply, Pi.one_apply] at hju
    rw [(c j).isUnit_iff, hx2j] at hju
    exact hju rfl
  have hy : ∀ k, IsUnit (1 + a₁ k + a₂ k + a₃ k + a₄ k) := by
    intro k
    by_cases hk : k = i₂
    · subst hk
      rw [F2.1, F2.2.1, F2.2.2.1, F2.2.2.2]
      have : (1 : A k) + 1 + 1 + -1 + -1 = 1 := by ring
      rw [this]; exact isUnit_one
    by_cases hkj : k = j
    · subst hkj
      rw [(c k).isUnit_iff, hyj]
      exact h2uj
    by_cases hu : IsUnit (s₀ k)
    · rw [(Fu k hk hkj hu).1, (Fu k hk hkj hu).2.1, (Fu k hk hkj hu).2.2.1,
        (Fu k hk hkj hu).2.2.2]
      have : (1 : A k) + 1 + -1 + 1 + -1 = 1 := by ring
      rw [this]; exact isUnit_one
    · rw [(Fn k hu).1, (Fn k hu).2.1, (Fn k hu).2.2.1, (Fn k hu).2.2.2]
      have : (1 : A k) + s₀ k + -s₀ k + s₀ k + -s₀ k = 1 := by ring
      rw [this]; exact isUnit_one
  refine ⟨_, fourStep_mem_piReach hS hnu h₁ h₂ h₃ h₄ hx₁ hx₂ hx₃ hy, ?_⟩
  simp only [IsUnit.unit_spec]
  exact hyj

/-- **The unit-walk lemma, one coordinate of residue characteristic `2`.**  A unit-stable set `S`
without units in a product of coordinate rings, exactly one of residue characteristic `2` and at
most one of characteristic `3`, with a member that is a unit at each coordinate, joins `1` to
`-1`. -/
theorem piWalk_even [Fintype ι] (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (i₂ : ι)
    (hi2 : (c i₂).p = 2) (hne : ∀ k, k ≠ i₂ → (c k).p ≠ 2)
    (hinj : ∀ i j, (c i).p = 3 → (c j).p = 3 → i = j)
    (hgen : ∀ i, ∃ s ∈ S, IsUnit (s i)) : Relation.ReflTransGen (WalkStep S) 1 (-1) := by
  by_cases hw2 : w2 i₂ ∈ S
  · -- the class of `2` lies in `S`: one step `-2`
    have hu : IsUnit (Function.update (fun k => (-2 : A k)) i₂ (-1) : ∀ k, A k) := by
      rw [Pi.isUnit_iff]
      intro k
      by_cases hk : k = i₂
      · subst hk; simp
      · simp only [Function.update_of_ne hk]
        exact ((c k).isUnit_two (hne k hk)).neg
    have e : (-2 : ∀ k, A k) = Function.update (fun k => (-2 : A k)) i₂ (-1) * w2 i₂ := by
      funext k
      by_cases hk : k = i₂
      · subst hk; simp [w2]
      · simp [w2, Function.update_of_ne hk]
    exact exists_walk_one_neg_one_of_two hnu (by rw [e]; exact hS _ hu _ hw2)
  · have htop2 : coordReach hS i₂ = ⊤ :=
      coordReach_two_eq_top c hS hnu i₂ hi2 hne hw2 (hgen i₂)
    have htop : ∀ k, k ≠ i₂ → (c k).p ≠ 3 → coordReach hS k = ⊤ := fun k hk h3 =>
      coordReach_eq_top_even c hS hnu i₂ hne hw2 k
        (five_le_of_prime_ne (c k).prime (hne k hk) h3) (hgen k)
    suffices h : (-1 : ∀ i, (A i)ˣ) ∈ piReach hS by
      have := (mem_piReach_iff hS).mp h
      have e : piVal (-1 : ∀ i, (A i)ˣ) = -1 := by funext i; simp [piVal]
      rwa [e] at this
    by_cases h3 : ∃ j, (c j).p = 3
    · obtain ⟨j, hj⟩ := h3
      have hji : j ≠ i₂ := by
        intro h
        have := hj
        rw [h] at this
        omega
      have htop' : ∀ k, k ≠ j → coordReach hS k = ⊤ := by
        intro k hk
        by_cases hk2 : k = i₂
        · subst hk2; exact htop2
        · exact htop k hk2 (fun h => hk (hinj k j h hj))
      have hres : ∀ σ : (A j)ˣ, (c j).ρ σ = 1 → σ ∈ coordReach hS j := fun σ hσ =>
        mem_coordReach_residue_one_even c hS hnu i₂ hne hw2 j hj (hgen j) σ hσ
      have hy : ∃ y : ∀ k, (A k)ˣ, y ∈ piReach hS ∧ (c j).ρ (y j) = 2 := by
        by_cases ha : ∃ s ∈ S, IsUnit (s j) ∧ ¬ IsUnit (s i₂)
        · obtain ⟨s, hs, hsj, hsi⟩ := ha
          exact exists_reachable_two_even c hS hnu i₂ hne j hs hsj hsi
        · push Not at ha
          by_cases hb : ∃ s ∈ S, IsUnit (s i₂) ∧ ¬ IsUnit (s j)
          · obtain ⟨s, hs, hsi, hsj⟩ := hb
            obtain ⟨s', hs', hs'j⟩ := hgen j
            exact exists_reachable_two_odd_nonunit c hS hnu i₂ hi2 hne hw2 j hs hsi hsj hs'
              (ha s' hs' hs'j) hs'j
          · push Not at hb
            obtain ⟨s₀, hs₀, hodd⟩ := hgen i₂
            exact exists_reachable_two_four c hS hnu i₂ hi2 hne hw2 j hj hb hs₀ hodd
      obtain ⟨y, hyS, hy2⟩ := hy
      exact neg_one_mem_piReach_of_three c hS j htop' hj hres y hyS hy2
    · push Not at h3
      refine neg_one_mem_piReach_of_top hS fun k => ?_
      by_cases hk : k = i₂
      · subst hk; exact htop2
      · exact htop k hk (h3 k)

end Even

end SkewRestorationClock
