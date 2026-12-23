/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation

/-!
# Finite return paths

The termination argument of `lem:buffer` in `sec:exchange` of
`shields-2026-skew-ribbon-cuts.tex`. The return is defined exactly off the output
boundary and hits exactly the complement of the input boundary.
-/
namespace SkewRibbonCuts.ReturnPath
open Relation
variable {X Y : Type} {I : X → Prop} {O : Y → Prop}
variable (step : X ≃ Y) (back : {y // ¬ O y} ≃ {x // ¬ I x})

/-- A forward step followed by a compulsory return. -/
def Next (x z : X) : Prop := ∃ h : ¬ O (step x), (back ⟨step x,h⟩).val = z

lemma no_entry {x z : X} (h : Next step back x z) : ¬ I z := by
  obtain ⟨h,rfl⟩ := h
  exact (back ⟨step x,h⟩).property

lemma unique_prev {x y z : X} (h : Next step back x z) (g : Next step back y z) : x = y := by
  obtain ⟨h,he⟩ := h
  obtain ⟨g,ge⟩ := g
  exact step.injective (congrArg Subtype.val (back.injective (Subtype.ext (he.trans ge.symm))))

lemma unique_start {a b c : X} (ha : I a) (hb : I b)
    (p : ReflTransGen (Next step back) a c) (q : ReflTransGen (Next step back) b c) : a = b := by
  induction p with
  | refl =>
    rcases q.cases_tail with e | ⟨_,_,h⟩
    · exact e
    · exact (no_entry step back h ha).elim
  | @tail x z _ h ih =>
    rcases q.cases_tail with rfl | ⟨w,q',g⟩
    · exact (no_entry step back h hb).elim
    · have := unique_prev step back h g
      subst w; exact ih q'

/-- An infinite orbit would induce a self-injection of the reachable set missing its start. -/
lemma terminates [Finite X] (a : {x // I x}) :
    ∃ z, ReflTransGen (Next step back) a.val z ∧ O (step z) := by
  by_contra! h
  let S := {x // ReflTransGen (Next step back) a.val x}
  let f : S → S := fun x => ⟨(back ⟨step x.val,h x.val x.property⟩).val,
    x.property.tail ⟨h x.val x.property,rfl⟩⟩
  have hf (x : S) : Next step back x.val (f x).val := ⟨h x.val x.property,rfl⟩
  have inj : Function.Injective f := by
    intro x y e
    have hx := hf x
    rw [e] at hx
    exact Subtype.ext (unique_prev step back hx (hf y))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨a.val,.refl⟩
  have he := hf x
  rw [hx] at he
  exact no_entry step back he a.property

/-- The boundary bijection follows the triple step until its spare is empty. -/
theorem boundary [Finite X] [Finite Y] :
    ∃ e : {x // I x} ≃ {y // O y}, ∀ a, ∃ z,
      ReflTransGen (Next step back) a.val z ∧ step z = (e a).val := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  choose z hz ho using terminates step back
  let f : {x // I x} → {y // O y} := fun a => ⟨step (z a),ho a⟩
  have hi : Function.Injective f := by
    intro a b h
    have e : z a = z b := step.injective (congrArg Subtype.val h)
    exact Subtype.ext (unique_start step back a.property b.property (hz a) (e.symm ▸ hz b))
  have hc : Fintype.card {x // I x} = Fintype.card {y // O y} := by
    have e := Fintype.card_congr step
    have b := Fintype.card_congr back
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl] at b
    have := Fintype.card_subtype_le I
    have := Fintype.card_subtype_le O
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩),
    fun a => ⟨z a,hz a,rfl⟩⟩

end SkewRibbonCuts.ReturnPath
