/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cyclic/OddCase.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cyclic.PiModel
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# the unit-walk lemma, odd coordinates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`sec:shifts`), the case in which no coordinate has residue characteristic `2`.

Let `S` be a subset of a product of coordinate rings `A_i`, stable under units, without units, and
with a member that is a unit at `i`, for each `i`.  Then `1` is joined to `-1`
(`piWalk_odd`).  The units reachable from `1` contain, for each coordinate of residue
characteristic at least `5`, every unit supported there; and for the coordinate of characteristic
`3`, the units supported there of residue `1`, together with a unit of residue `-1`.

Sorry-free.
-/

namespace SkewRestorationClock

section Odd

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  (c : ∀ i, Coord (A i)) {S : Set (∀ i, A i)}

/-- The units of the `i`-th coordinate whose single-support element is reachable from `1`. -/
def coordReach (hS : UInv S) (i : ι) : Subgroup (A i)ˣ :=
  (piReach hS).comap (MonoidHom.mulSingle (fun j => (A j)ˣ) i)

theorem mem_coordReach_iff (hS : UInv S) {i : ι} {σ : (A i)ˣ} :
    σ ∈ coordReach hS i ↔ (Pi.mulSingle i σ : ∀ j, (A j)ˣ) ∈ piReach hS := Iff.rfl

theorem Coord.exists_two_mul_eq_one {B : Type*} [CommRing B] (cB : Coord B) (h : cB.p ≠ 2) :
    ∃ θ : ZMod cB.p, 2 * θ = 1 := by
  obtain ⟨w, hw⟩ := (cB.isUnit_two h).map cB.ρ
  refine ⟨((w⁻¹ : (ZMod cB.p)ˣ) : ZMod cB.p), ?_⟩
  have : ((w : ZMod cB.p)) = 2 := by rw [hw, map_ofNat]
  rw [← this]
  exact w.mul_inv

/-- **The coordinate step.**  If `g` is a unit with `g - 1 ∈ S` and `g_i = 2`, with `i` of odd
residue characteristic, then every unit `σ` at `i` with `2 ρ(σ) ≠ 1` is in `coordReach hS i`. -/
theorem mem_coordReach_of_unit_step (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s)
    {g : ∀ j, (A j)ˣ} (hg : piVal g - 1 ∈ S) (i : ι) (hgi : (g i : A i) = 2)
    (σ : (A i)ˣ) (hσ : (c i).ρ σ * 2 ≠ 1) : σ ∈ coordReach hS i := by
  refine mulSingle_mem_piReach_of_gauge hS hnu hg i ?_ σ ?_
  · rw [hgi]; norm_num
  · rw [hgi, (c i).isUnit_iff, map_sub, map_mul, map_one, map_ofNat]
    exact sub_ne_zero.mpr hσ

/-- At a coordinate of residue characteristic at least `5`, every unit is reachable. -/
theorem coordReach_eq_top_of_five (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s)
    {g : ∀ j, (A j)ˣ} (hg : piVal g - 1 ∈ S) (i : ι) (hgi : (g i : A i) = 2)
    (hp : 5 ≤ (c i).p) : coordReach hS i = ⊤ := by
  have h2 : (c i).p ≠ 2 := by omega
  obtain ⟨θ, hθ⟩ := (c i).exists_two_mul_eq_one h2
  refine coord_units_eq_top (c i) hp _ θ ?_
  intro σ hσ
  refine mem_coordReach_of_unit_step c hS hnu hg i hgi σ ?_
  intro h
  apply hσ
  calc (c i).ρ σ = (c i).ρ σ * (2 * θ) := by rw [hθ, mul_one]
    _ = ((c i).ρ σ * 2) * θ := by ring
    _ = θ := by rw [h, one_mul]

/-- At a coordinate of residue characteristic `3`, the units of residue `1` are reachable. -/
theorem mem_coordReach_residue_one (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s)
    {g : ∀ j, (A j)ˣ} (hg : piVal g - 1 ∈ S) (i : ι) (hgi : (g i : A i) = 2)
    (hp : (c i).p = 3) (σ : (A i)ˣ) (hσ : (c i).ρ σ = 1) : σ ∈ coordReach hS i := by
  refine coord_units_residue_one (c i) hp (coordReach hS i) ?_ σ hσ
  intro τ hτ
  refine mem_coordReach_of_unit_step c hS hnu hg i hgi τ ?_
  intro h
  apply hτ
  have h3 : (3 : ZMod (c i).p) = 0 := by
    have : ((3 : ℕ) : ZMod (c i).p) = 0 := by rw [ZMod.natCast_eq_zero_iff, hp]
    exact_mod_cast this
  have h2 : (c i).ρ τ = 2 := by
    calc (c i).ρ τ = (c i).ρ τ * 4 - (c i).ρ τ * 3 := by ring
      _ = (c i).ρ τ * 4 := by rw [h3]; ring
      _ = ((c i).ρ τ * 2) * 2 := by ring
      _ = 2 := by rw [h]; ring
  rw [h2]
  linear_combination h3

theorem five_le_of_prime_ne {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  by_contra h
  have := hp.two_le
  interval_cases p
  · exact h2 rfl
  · exact h3 rfl
  · exact absurd hp (by decide)

/-- If every coordinate has full reachable unit group, `-1` is reachable. -/
theorem neg_one_mem_piReach_of_top [Fintype ι] (hS : UInv S)
    (htop : ∀ k, coordReach hS k = ⊤) : (-1 : ∀ i, (A i)ˣ) ∈ piReach hS := by
  have hprod : (-1 : ∀ i, (A i)ˣ) = ∏ i, Pi.mulSingle i (-1 : (A i)ˣ) :=
    (Finset.univ_prod_mulSingle (fun i => (-1 : (A i)ˣ))).symm
  rw [hprod]
  refine Subgroup.prod_mem _ fun j _ => ?_
  have : (-1 : (A j)ˣ) ∈ coordReach hS j := by rw [htop j]; trivial
  exact this

/-- **Assembly at the coordinate of characteristic `3`.**  Suppose every coordinate other than `j`
has full reachable unit group, the coordinate `j` has residue characteristic `3` and its units of
residue `1` are reachable, and some reachable unit `y` has residue `2` at `j`.  Then `-1` is
reachable. -/
theorem neg_one_mem_piReach_of_three [Fintype ι] (hS : UInv S) (j : ι)
    (htop : ∀ k, k ≠ j → coordReach hS k = ⊤) (hj : (c j).p = 3)
    (hres : ∀ σ : (A j)ˣ, (c j).ρ σ = 1 → σ ∈ coordReach hS j)
    (y : ∀ k, (A k)ˣ) (hy : y ∈ piReach hS) (hy2 : (c j).ρ (y j) = 2) :
    (-1 : ∀ i, (A i)ˣ) ∈ piReach hS := by
  have hprod : (-1 : ∀ i, (A i)ˣ) = ∏ i, Pi.mulSingle i (-1 : (A i)ˣ) :=
    (Finset.univ_prod_mulSingle (fun i => (-1 : (A i)ˣ))).symm
  rw [hprod]
  refine Subgroup.prod_mem _ fun k _ => ?_
  by_cases hk : k = j
  · subst hk
    have hyprod : y = ∏ l, Pi.mulSingle l (y l) := (Finset.univ_prod_mulSingle y).symm
    have hrest : ∏ l ∈ Finset.univ.erase k, Pi.mulSingle l (y l) ∈ piReach hS := by
      refine Subgroup.prod_mem _ fun l hl => ?_
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl
      have : y l ∈ coordReach hS l := by rw [htop l hlk]; trivial
      exact this
    have hone : Pi.mulSingle k (y k) ∈ piReach hS := by
      have hsplit : Pi.mulSingle k (y k) * ∏ l ∈ Finset.univ.erase k, Pi.mulSingle l (y l) = y := by
        rw [Finset.mul_prod_erase _ (fun l => (Pi.mulSingle l (y l) : ∀ m, (A m)ˣ))
          (Finset.mem_univ k)]
        exact Finset.univ_prod_mulSingle y
      have e : Pi.mulSingle k (y k) = y * (∏ l ∈ Finset.univ.erase k, Pi.mulSingle l (y l))⁻¹ :=
        eq_mul_inv_iff_mul_eq.mpr hsplit
      rw [e]
      exact (piReach hS).mul_mem hy ((piReach hS).inv_mem hrest)
    have hσ0 : y k ∈ coordReach hS k := hone
    set σ0 := y k with hσ0def
    have h3 : (3 : ZMod (c k).p) = 0 := by
      have : ((3 : ℕ) : ZMod (c k).p) = 0 := by rw [ZMod.natCast_eq_zero_iff, hj]
      exact_mod_cast this
    have hτ : (-(σ0⁻¹) : (A k)ˣ) ∈ coordReach hS k := by
      refine hres _ ?_
      have hy' : (c k).ρ σ0 * (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k) = 1 := by
        rw [← map_mul]
        simpa using congrArg (c k).ρ (σ0.mul_inv)
      rw [hy2] at hy'
      have hy3 : (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k) = 2 := by
        calc (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k)
            = (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k) * 4 - (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k) * 3 := by ring
          _ = (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k) * 4 := by rw [h3]; ring
          _ = (2 * (c k).ρ ((σ0⁻¹ : (A k)ˣ) : A k)) * 2 := by ring
          _ = 2 := by rw [hy']; ring
      rw [Units.val_neg, map_neg, hy3]
      linear_combination -h3
    have hm := (coordReach hS k).mul_mem hσ0 hτ
    have e : σ0 * -(σ0⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel]
    rw [e] at hm
    exact hm
  · have : (-1 : (A k)ˣ) ∈ coordReach hS k := by rw [htop k hk]; trivial
    exact this

/-- **The unit-walk lemma, odd coordinates.**  A unit-stable set `S` without units in a product of
coordinate rings of odd residue characteristic, at most one of them `3`, with a member that is a
unit at each coordinate, joins `1` to `-1`. -/
theorem piWalk_odd [Fintype ι] (hS : UInv S) (hnu : ∀ s ∈ S, ¬ IsUnit s) (hodd : ∀ i, (c i).p ≠ 2)
    (hinj : ∀ i j, (c i).p = 3 → (c j).p = 3 → i = j)
    (hgen : ∀ i, ∃ s ∈ S, IsUnit (s i)) : Relation.ReflTransGen (WalkStep S) 1 (-1) := by
  have hstep : ∀ i, ∃ g : ∀ j, (A j)ˣ, piVal g - 1 ∈ S ∧ (g i : A i) = 2 := by
    intro i
    obtain ⟨s, hs, hi⟩ := hgen i
    obtain ⟨g, hg, hgi⟩ := exists_unit_step c hS hs (fun j _ => hodd j)
    exact ⟨g, hg, hgi i hi⟩
  have htop : ∀ j, (c j).p ≠ 3 → coordReach hS j = ⊤ := by
    intro j hj
    obtain ⟨g, hg, hgj⟩ := hstep j
    exact coordReach_eq_top_of_five c hS hnu hg j hgj
      (five_le_of_prime_ne (c j).prime (hodd j) hj)
  suffices h : (-1 : ∀ i, (A i)ˣ) ∈ piReach hS by
    have := (mem_piReach_iff hS).mp h
    have e : piVal (-1 : ∀ i, (A i)ˣ) = -1 := by funext i; simp [piVal]
    rwa [e] at this
  by_cases h3 : ∃ j, (c j).p = 3
  · obtain ⟨j, hj⟩ := h3
    obtain ⟨g, hg, hgj⟩ := hstep j
    refine neg_one_mem_piReach_of_three c hS j ?_ hj ?_ g (mem_piReach_of_sub hS hnu hg) ?_
    · intro k hk
      exact htop k (fun h => hk (hinj k j h hj))
    · intro σ hσ
      exact mem_coordReach_residue_one c hS hnu hg j hgj hj σ hσ
    · rw [hgj, map_ofNat]
  · push Not at h3
    exact neg_one_mem_piReach_of_top hS fun k => htop k (h3 k)

end Odd

end SkewRestorationClock
