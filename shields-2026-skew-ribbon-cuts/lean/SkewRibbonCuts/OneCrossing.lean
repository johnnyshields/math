/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ReturnPath

/-!
# Deleting one edge of a return path

`lem:buffer` in `sec:exchange` of `shields-2026-skew-ribbon-cuts.tex`. Temporarily
join the two holes. There is a unique trajectory using that edge: it cannot lie on
a cycle since its label changes and no other edge changes label.
-/
namespace SkewRibbonCuts.ReturnPath
open Relation
variable {X Y L : Type} {I : X → Prop} {O : Y → Prop}
variable (s : X ≃ Y) (b : {y // ¬ O y} ≃ {x // ¬ I x})
  (f : X → L) (g : Y → L) (p : X)
  (hs : ∀ x, x ≠ p → f x = g (s x)) (hb : ∀ y, g y.val = f (b y).val)

include hs hb in
lemma orbit_labels {x z : X} (h : ReflTransGen (Next s b) x z) :
    f x = g (s z) ∨ (ReflTransGen (Next s b) x p ∧ f x = f p ∧ g (s z) = g (s p)) := by
  induction h with
  | refl => by_cases e : x = p; · subst x; exact .inr ⟨.refl,rfl,rfl⟩
            exact .inl (hs _ e)
  | @tail y z h e ih =>
    obtain ⟨hy,rfl⟩ := e
    have he := hb ⟨s y,hy⟩
    by_cases hz : (b ⟨s y,hy⟩).val = p
    · rw [hz] at he ⊢
      refine .inr ⟨h.tail ⟨hy,hz⟩,?_,rfl⟩
      exact ih.elim (fun i => i.trans he) (fun i => i.2.1)
    · rw [← hs _ hz,← he]
      exact ih

include hs hb in
lemma reaches_hole [Finite Y] (hne : f p ≠ g (s p)) :
    ∃ a : {x // I x}, ReflTransGen (Next s b) a.val p := by
  by_contra! h
  let D := {x // ReflTransGen (Next s b) x p}
  have hn (x : D) : ¬ I x.val := fun hx => h ⟨x.val,hx⟩ x.property
  let prev (x : D) := b.symm ⟨x.val, hn x⟩
  have he (x : D) : Next s b (s.symm (prev x).val) x.val := by
    unfold Next
    rw [Equiv.apply_symm_apply]
    exact ⟨(prev x).property,congrArg Subtype.val (b.apply_symm_apply ⟨x.val,hn x⟩)⟩
  let a : D → D := fun x => ⟨s.symm (prev x).val,x.property.head (he x)⟩
  have hi : Function.Injective a := by
    intro x y eq
    have e : s.symm (prev x).val = s.symm (prev y).val := congrArg Subtype.val eq
    exact Subtype.ext (congrArg (fun z : {x // ¬ I x} => z.val)
      (b.symm.injective (Subtype.ext (s.symm.injective e))))
  let _ := Finite.of_equiv Y s.symm
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨p,.refl⟩
  have hnext : Next s b (a x).val x.val := he x
  rw [hx] at hnext
  obtain ⟨hy,hyx⟩ := hnext
  have e : g (s p) = f x.val := (hb ⟨s p,hy⟩).trans (congrArg f hyx)
  have hp : f x.val = f p := by
    rcases x.property.cases_tail with heq | ⟨z,hz,hedge⟩
    · exact congrArg f heq.symm
    obtain ⟨h',he'⟩ := hedge
    exact (orbit_labels s b f g p hs hb hz).elim
      (fun e' => e'.trans ((hb ⟨_,h'⟩).trans (congrArg f he'))) (fun h' => h'.2.1)
  exact hne (e.trans hp).symm

include hs hb in
/-- Removing the exceptional edge cuts exactly one boundary trajectory. -/
theorem one_crossing [Finite X] [Finite Y] (hne : f p ≠ g (s p)) :
    ∃ e : {x // I x} ≃ {y // O y}, ∃ a, f a.val = f p ∧ g (e a).val = g (s p) ∧
      (∀ x, x ≠ a → f x.val = g (e x).val) ∧
      ∀ x, ∃ z, ReflTransGen (Next s b) x.val z ∧ s z = (e x).val := by
  obtain ⟨e,he⟩ := boundary s b
  obtain ⟨a,ha⟩ := reaches_hole s b f g p hs hb hne
  have left : f a.val = f p := by
    rcases ha.cases_tail with h | ⟨z,hz,edge⟩
    · exact congrArg f h.symm
    obtain ⟨hy,ey⟩ := edge
    exact (orbit_labels s b f g p hs hb hz).elim
      (fun h => h.trans ((hb ⟨_,hy⟩).trans (congrArg f ey))) (fun h => h.2.1)
  refine ⟨e,a,left,?_,?_,he⟩
  · obtain ⟨z,hz,ez⟩ := he a
    rw [← ez]
    have tail : ReflTransGen (Next s b) p z := by
      clear left
      have aux : ∀ x y, ReflTransGen (Next s b) x y → ReflTransGen (Next s b) x z →
          O (s z) → ReflTransGen (Next s b) y z := by
        intro x y h
        induction h with
        | refl => exact fun h _ => h
        | @tail u v _ edge ih =>
          intro h ho
          rcases (ih h ho).cases_head with rfl | ⟨w,g,gw⟩
          · exact (edge.choose ho).elim
          obtain ⟨_,rfl⟩ := edge
          obtain ⟨_,rfl⟩ := g
          exact gw
      exact aux _ _ ha hz (ez.symm ▸ (e a).property)
    clear hz ez
    induction tail with
    | refl => rfl
    | @tail x y _ edge ih =>
      obtain ⟨hy,rfl⟩ := edge
      by_cases e : (b ⟨s x,hy⟩).val = p
      · rw [e]
      · rw [← hs _ e,← hb]; exact ih
  · intro x hx
    obtain ⟨z,hz,ez⟩ := he x
    rw [← ez]
    exact (orbit_labels s b f g p hs hb hz).resolve_right fun h =>
      hx (Subtype.ext (unique_start s b x.property a.property h.1 ha))

/-- Complete a bijection between the two punctured sets by one formal edge. -/
lemma fill {x : X} {y : Y} (e : {a // a ≠ x} ≃ {a // a ≠ y}) :
    ∃ h : X ≃ Y, h x = y ∧ ∀ a (ha : a ≠ x), h a = (e ⟨a,ha⟩).val := by
  classical
  let f := fun a => if ha : a = x then y else (e ⟨a,ha⟩).val
  have hf : Function.Bijective f := by
    constructor
    · intro a c h
      unfold f at h
      split_ifs at h with ha hc hc
      · exact ha.trans hc.symm
      · exact ((e ⟨c,hc⟩).property h.symm).elim
      · exact ((e ⟨a,ha⟩).property h).elim
      · exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · intro c
      by_cases hc : c = y
      · exact ⟨x,by simp [f,hc]⟩
      obtain ⟨a,ha⟩ := e.surjective ⟨c,hc⟩
      exact ⟨a.val,by simp [f,a.property,ha]⟩
  exact ⟨Equiv.ofBijective f hf,show f x = y by simp [f],
    fun a ha => show f a = _ by simp [f,ha]⟩

end SkewRibbonCuts.ReturnPath
