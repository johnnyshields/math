-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/SeamBandComponent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/SeamBandComponent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/SeamBandComponent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.SeamBandShape
import SkewRibbonPeriod.Reduction.BandComponents

/-!
# The band component is the whole interior window

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`): "Each such band is consequently one connected actual proper component `B_i` of
span `u`".

When the interior of `S` on the contents of an internal band is an edge-connected diagram, the
unique band component is that diagram.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **A connected interior window is the band component.** -/
theorem bandComponent_eq_window {S : Diagram} {g u L j : ℕ} (hH : HasPHeights S g u)
    (hL : span S / g = L) (hug : u < g) (hu : 0 < u) (hj1 : 1 ≤ j) (hjL : j < L)
    {X : Diagram} (hX : IsEdgeConnected X)
    (hXd : ∀ z, z ∈ X ↔ z ∈ interior S ∧ minContent S + ((j * g : ℕ) : ℤ) ≤ content z ∧
      content z ≤ minContent S + ((j * g : ℕ) : ℤ) + u - 1)
    {C : Diagram} (hC : bandComponents S g u j = {C}) : C = X := by
  obtain ⟨-, -, hN, -, hsing⟩ := hH
  rw [hL] at hN hsing
  have hCm : C ∈ bandComponents S g u j := by rw [hC]; exact mem_singleton_self _
  ext z
  constructor
  · intro hz
    obtain ⟨hCm', -, hCw⟩ := mem_filter.mp hCm
    have := hCw z hz
    exact (hXd z).mpr ⟨component_subset hCm' hz, by omega, by omega⟩
  · intro hz
    obtain ⟨x, hx⟩ := hX.1
    have hxd := (hXd x).mp hx
    set c := minContent S + ((j * g : ℕ) : ℤ) with hcdef
    classical
    obtain ⟨C0, hC0m, hxC0⟩ : ∃ C0 ∈ edgeComponents (interior S), x ∈ C0 :=
      ⟨_, mem_edgeComponents.mpr ⟨x, hxd.1, rfl⟩,
        Finset.mem_filter.mpr ⟨hxd.1, Relation.ReflTransGen.refl⟩⟩
    have hCc := isEdgeConnected_component hC0m
    have hsg1 := (hsing (j - 1) (by omega)).2
    have hsg2 := (hsing j hjL).1
    rw [isSingletonAt_iff_height] at hsg1 hsg2
    have e1 : (((((j - 1) + 1) * g - 1 : ℕ)) : ℤ) = ((j * g : ℕ) : ℤ) - 1 := by
      have : 1 ≤ j * g := Nat.mul_pos (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega]; push_cast [Nat.cast_sub this]; ring
    have e2 : (((u + j * g : ℕ)) : ℤ) = ((j * g : ℕ) : ℤ) + u := by push_cast; ring
    rw [e1] at hsg1
    rw [e2] at hsg2
    have hav : ∀ y ∈ C0, content y ≠ c - 1 ∧ content y ≠ c + u := by
      intro y hy
      have := height_ge_two_of_interior (component_subset hC0m hy)
      constructor
      · intro he; rw [he, hcdef, show minContent S + ((j * g : ℕ) : ℤ) - 1 =
          minContent S + (((j * g : ℕ) : ℤ) - 1) by ring] at this; omega
      · intro he; rw [he, hcdef, add_assoc] at this; omega
    have hu0 : (0 : ℤ) < u := by exact_mod_cast hu
    have hbt := component_contents_between hCc hxC0 (lo := c - 1) (hi := c + u)
      (by omega) (by omega) hav
    have hC0b : C0 ∈ bandComponents S g u j :=
      Finset.mem_filter.mpr ⟨hC0m, ⟨x, hxC0⟩, fun y hy => by have := hbt y hy; constructor <;> omega⟩
    rw [hC, mem_singleton] at hC0b
    subst hC0b
    obtain ⟨x0, hx0, rfl⟩ := mem_edgeComponents.mp hC0m
    have hxx : DiagReach (interior S) x0 x := (Finset.mem_filter.mp hxC0).2
    refine Finset.mem_filter.mpr ⟨((hXd z).mp hz).1, hxx.trans ?_⟩
    have hsub : X ⊆ interior S := fun y hy => ((hXd y).mp hy).1
    exact DiagReach.mono hsub (hX.2 x hx z hz)

end SkewRibbonPeriod
