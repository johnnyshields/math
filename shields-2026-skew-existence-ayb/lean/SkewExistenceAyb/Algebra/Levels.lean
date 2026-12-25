/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Level sets preserved by injective maps and by translations

Two finite-group facts used repeatedly in the finite-difference arguments of the paper: an
injection of a finite set which preserves every nonzero level of a list preserves zero as well,
and a list invariant under the translations in a generating set is constant.
-/

namespace SkewExistenceAyb

/-- An injective self-map of a finite type which preserves each nonzero value of `f` preserves
`f` everywhere. -/
theorem comp_eq_of_injective_of_ne_zero {G K : Type*} [Finite G] [Zero K] (f : G → K)
    {σ : G → G} (hσ : Function.Injective σ) (h : ∀ x, f x ≠ 0 → f (σ x) = f x) (x : G) :
    f (σ x) = f x := by
  by_cases hx : f x = 0
  swap
  · exact h x hx
  by_contra hne
  set c := f (σ x) with hc
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [h0, hx])
  have hmaps : Set.MapsTo σ {y | f y = c} {y | f y = c} := fun y hy => by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [h y (by rwa [hy]), hy]
  have hsurj := ((Set.toFinite {y | f y = c}).injOn_iff_bijOn_of_mapsTo hmaps).1 hσ.injOn
  obtain ⟨y, hy, hyx⟩ := hsurj.surjOn (show σ x ∈ {y | f y = c} from hc.symm)
  rw [hσ hyx] at hy
  exact hc0 (hy.symm.trans hx)

/-- A function on an additive group invariant under translation by every member of a set
generating the group is constant. -/
theorem eq_of_closure_eq_top_of_add_invariant {G K : Type*} [AddGroup G] {f : G → K} {S : Set G}
    (hS : AddSubgroup.closure S = ⊤) (h : ∀ s ∈ S, ∀ x, f (x + s) = f x) (x y : G) :
    f x = f y := by
  have key : ∀ g ∈ AddSubgroup.closure S, ∀ x, f (x + g) = f x := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem s hs => exact h s hs
    | zero => simp
    | add a b _ _ ha hb => intro x; rw [← add_assoc, hb, ha]
    | neg a _ ha => intro x; rw [← ha (x + -a), neg_add_cancel_right]
  have h0 : ∀ z, f z = f 0 := fun z => by
    have := key z (hS ▸ AddSubgroup.mem_top z) 0
    rwa [zero_add] at this
  rw [h0 x, h0 y]

end SkewExistenceAyb
