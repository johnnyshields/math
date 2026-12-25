/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CyclicSeparation.lean (cited tensor)
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Basic.Finite.Prod

/-!
# Addition and subtraction of opposite-color steps

Formalizes the finite injection (`eq:add`, `eq:subtract`) and the subgroup comparability step in
`shields-2026-skew-restoration-tensor.tex`, «The leading shifts» (`sec:leading`, `lem:translation`).
The disjoint-support reduction and the quotient sign argument are separate from these steps.
-/

namespace SkewRestorationTensor

variable {G : Type*} [AddCommGroup G] {P Q : Set G}

/-- The sum rule gives the subtraction rule by a finite injection on the product of the two
classes. An opposite mixed pair would be the only possible collision between the two branches. -/
theorem mixed_subtract_of_mixed_add [Finite G] (opposite : ∀ x ∈ P, -x ∉ Q)
    (add : ∀ x ∈ P, ∀ y ∈ Q, x + y ∈ P ∨ x + y ∈ Q) :
    ∀ x ∈ P, ∀ y ∈ Q, x - y ∈ P ∨ y - x ∈ Q := by
  classical
  let f (z : P × Q) : P × Q :=
    if h : (z.1 : G) + z.2 ∈ P then (⟨z.1 + z.2, h⟩, z.2)
    else (z.1, ⟨z.1 + z.2, (add _ z.1.2 _ z.2.2).resolve_left h⟩)
  have h₁ {z : P × Q} (hz : (z.1 : G) + z.2 ∈ P) :
      ((f z).1 : G) = z.1 + z.2 ∧ (f z).2 = z.2 := by
    simp [f, hz]
  have h₂ {z : P × Q} (hz : (z.1 : G) + z.2 ∉ P) :
      (f z).1 = z.1 ∧ ((f z).2 : G) = z.1 + z.2 := by
    simp [f, hz]
  have cross {u v : P × Q} (hu : (u.1 : G) + u.2 ∈ P) (hv : (v.1 : G) + v.2 ∉ P)
      (h : f u = f v) : False := by
    have hq : (u.2 : G) = v.1 + v.2 := by
      rw [← (h₂ hv).2, ← h, (h₁ hu).2]
    have hp : (v.1 : G) = u.1 + u.2 := by
      rw [← (h₂ hv).1, ← h, (h₁ hu).1]
    have hneg : -(u.1 : G) = v.2 := by
      rw [hp] at hq
      have hzero : (u.1 : G) + v.2 = 0 := add_left_cancel (show
        (u.2 : G) + (u.1 + v.2) = u.2 + 0 from by
          simpa only [add_assoc, add_comm (u.1 : G) (u.2 : G), add_zero] using hq.symm)
      calc
        -(u.1 : G) = -(u.1 : G) + (u.1 + v.2) := by rw [hzero, add_zero]
        _ = v.2 := by rw [← add_assoc, neg_add_cancel, zero_add]
    exact opposite _ u.1.2 (hneg.symm ▸ v.2.2)
  have hf : Function.Injective f := by
    intro u v h
    by_cases hu : (u.1 : G) + u.2 ∈ P <;> by_cases hv : (v.1 : G) + v.2 ∈ P
    · have hq : u.2 = v.2 := (h₁ hu).2.symm.trans ((congrArg Prod.snd h).trans (h₁ hv).2)
      have hp : (u.1 : G) + u.2 = v.1 + v.2 :=
        (h₁ hu).1.symm.trans ((congrArg (fun z : P × Q => (z.1 : G)) h).trans (h₁ hv).1)
      rw [hq] at hp
      exact Prod.ext (Subtype.ext (add_right_cancel hp)) hq
    · exact (cross hu hv h).elim
    · exact (cross hv hu h.symm).elim
    · have hp : u.1 = v.1 := (h₂ hu).1.symm.trans ((congrArg Prod.fst h).trans (h₂ hv).1)
      have hq : (u.1 : G) + u.2 = v.1 + v.2 :=
        (h₂ hu).2.symm.trans ((congrArg (fun z : P × Q => (z.2 : G)) h).trans (h₂ hv).2)
      rw [hp] at hq
      exact Prod.ext hp (Subtype.ext (add_left_cancel hq))
  intro x hx y hy
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hf (⟨x, hx⟩, ⟨y, hy⟩)
  by_cases h : (z.1 : G) + z.2 ∈ P
  · left
    have hx' : (z.1 : G) + z.2 = x := (h₁ h).1.symm.trans
      (congrArg (fun t : P × Q => (t.1 : G)) hz)
    have hy' : (z.2 : G) = y := congrArg Subtype.val ((h₁ h).2.symm.trans (congrArg Prod.snd hz))
    rw [← hy', ← hx', add_sub_cancel_right]
    exact z.1.2
  · right
    have hy' : (z.1 : G) + z.2 = y := (h₂ h).2.symm.trans
      (congrArg (fun t : P × Q => (t.2 : G)) hz)
    have hx' : (z.1 : G) = x := congrArg Subtype.val ((h₂ h).1.symm.trans (congrArg Prod.fst hz))
    rw [← hx', ← hy', add_sub_cancel_left]
    exact z.2.2

/-- If mixed sums stay in the union, the generated subgroups are comparable. -/
theorem comparable_closures_of_mixed_add
    (add : ∀ x ∈ P, ∀ y ∈ Q, x + y ∈ P ∨ x + y ∈ Q) :
    AddSubgroup.closure P ≤ AddSubgroup.closure Q ∨
      AddSubgroup.closure Q ≤ AddSubgroup.closure P := by
  classical
  by_cases h : P ⊆ AddSubgroup.closure Q
  · left
    rwa [AddSubgroup.closure_le]
  · right
    rw [AddSubgroup.closure_le]
    obtain ⟨x, hx, ho⟩ := Set.not_subset.mp h
    intro y hy
    have hxy : x + y ∈ P := (add x hx y hy).resolve_right fun hxy => ho (by
      change x ∈ AddSubgroup.closure Q
      simpa only [add_sub_cancel_right] using
        (AddSubgroup.closure Q).sub_mem (AddSubgroup.subset_closure hxy)
          (AddSubgroup.subset_closure hy))
    change y ∈ AddSubgroup.closure P
    simpa only [add_sub_cancel_left] using
      (AddSubgroup.closure P).sub_mem (AddSubgroup.subset_closure hxy)
        (AddSubgroup.subset_closure hx)

end SkewRestorationTensor
