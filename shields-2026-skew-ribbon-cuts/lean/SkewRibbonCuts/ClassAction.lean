/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Action
import SkewRibbonCuts.Assembly

/-!
# The action on the entire Schur class

`thm:action` in `sec:transport` of `shields-2026-skew-ribbon-cuts.tex`.
The canonical orientations enumerate exactly the Schur class. The same translation of
orientations acts on the unmarked orders and on their individual gap occurrences.
-/
namespace SkewRibbonCuts
open SkewRibbonAYB SkewRibbonCoarsenings ActionLayer Finset
noncomputable section
variable {L : List Rib}

/-- The subset recording the reversed entries is unique, and every member occurs. -/
theorem cube_class (hL : Rib.IsCanonicalList L) :
    Function.Bijective (fun a : Cube L => (⟨memberRib L a.val,member_valid hL a.val,
      (Assembly.classification_iff (prod_valid hL) (member_valid hL a.val) hL rfl
        (flip_canonical hL a.val) rfl).mpr (forall₂_flipAt L a.val) |>.symm⟩ :
      {g : Rib // g.Valid ∧ ribbon g.w g.c = ribbon (Rib.prod L).w (Rib.prod L).c})) := by
  constructor
  · intro a b hab
    have e : memberRib L a.val = memberRib L b.val := congrArg Subtype.val hab
    have he := Rib.canonical_unique (flip_canonical hL a.val) (flip_canonical hL b.val) e
    apply Subtype.ext
    by_contra hn
    obtain ⟨i,hi⟩ := symmDiff_nonempty.mpr hn
    exact getD_flip_ne a.property b.property hi (by rw [he])
  · rintro ⟨g,hg,he⟩
    obtain ⟨K,⟨hK,hgK⟩,_⟩ := SkewRibbonAYB.Assembly.canonical_list_unconditional hg
    have hr := (Assembly.classification_iff (prod_valid hL) hg hL rfl hK hgK).mp he.symm
    obtain ⟨hlen,hrel⟩ := List.forall₂_iff_get.mp hr
    let s := (nonpalPos L).filter fun i => K.getD i Rib.unit ≠ L.getD i Rib.unit
    have hs : flipAt L s = K := by
      apply List.ext_getElem ((length_flipAt L s).trans hlen)
      intro i hi hj
      have hil : i < L.length := by omega
      have r := hrel i hil hj
      have h := getD_flipAt L s i
      have hi' : (flipAt L s).getD i Rib.unit = (flipAt L s)[i] := by
        simp [List.getD_eq_getElem?_getD,hi]
      rw [hi'] at h
      have his : i ∈ s ↔ L[i].rev ≠ L[i] ∧ K[i] ≠ L[i] := by
        simp [s,nonpalPos,List.getD_eq_getElem?_getD,hil,hj]
      simp only [his,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hil,Option.getD_some] at h
      simp only [List.get_eq_getElem] at r
      rw [h]; rcases r with r | r <;> rw [r] <;> split <;> grind
    exact ⟨⟨s,filter_subset _ _⟩,Subtype.ext (show memberRib L s = g by rw [memberRib,hs,hgK])⟩

/-- Symmetric difference reverses precisely the selected factors. -/
def toggle (s a : Cube L) : Cube L :=
  ⟨symmDiff a.val s.val, symmDiff_subset_union.trans (union_subset a.property s.property)⟩

lemma toggle_twice (s a : Cube L) : toggle s (toggle s a) = a := by
  apply Subtype.ext; ext i; simp only [toggle,mem_symmDiff]; tauto

lemma toggle_comm (r s a : Cube L) : toggle r (toggle s a) = toggle s (toggle r a) := by
  apply Subtype.ext; ext i; simp only [toggle,mem_symmDiff]; tauto

abbrev Orders (L : List Rib) (a : Cube L) := {T // T ⊆ (memberRib L a.val).c}
abbrev MarkedOrders (L : List Rib) (a : Cube L) := Mark (Rib.prod L).w (memberRib L a.val).c

/-- A coherent system of transitions on a dependent family gives commuting involutions
on the disjoint union, even when there are no nonpalindromic positions. -/
theorem total_moves {X : Cube L → Type} (f : ∀ a b, X a → X b)
    (hi : ∀ a x, f a a x = x) (hc : ∀ a b c x, f b c (f a b x) = f a c x) :
    let move := fun (s : Cube L) (x : Sigma X) =>
      (⟨toggle s x.1, f x.1 (toggle s x.1) x.2⟩ : Sigma X)
    (∀ s, Function.Involutive (move s)) ∧ ∀ s r, Function.Commute (move s) (move r) := by
  constructor
  · rintro s ⟨a,x⟩
    dsimp only
    rw [hc,toggle_twice,hi]
  · rintro s r ⟨a,x⟩
    dsimp only
    rw [hc,hc,toggle_comm]

variable (M : ∀ a b : Cube L, CoarMor (Rib.prod L).w (memberRib L a.val).c (memberRib L b.val).c)

def moveOrder (s : Cube L) (x : Sigma (Orders L)) : Sigma (Orders L) :=
  ⟨toggle s x.1, (M x.1 (toggle s x.1)).base x.2⟩

def moveMark (s : Cube L) (x : Sigma (MarkedOrders L)) : Sigma (MarkedOrders L) :=
  ⟨toggle s x.1, (M x.1 (toggle s x.1)).toMark x.2⟩

lemma order_has_gap (hL : Rib.IsCanonicalList L) {a : Cube L} (T : Orders L a) :
    ∃ o : ℕ × ℕ, IsGap (Rib.prod L).w T.val o.1 o.2 := by
  have hn := (prod_valid hL).1
  have hP := (member_valid hL a.val).2
  rw [member_w] at hP
  have hT : IsCutSet (Rib.prod L).w T.val := fun _ hx => hP (T.property hx)
  have hsum := sum_gaps hT
  rw [gaps_eq_occs hn hT] at hsum
  obtain ⟨o,ho⟩ := (occs (Rib.prod L).w T.val).eq_empty_or_nonempty.resolve_left (by
    intro he; rw [he] at hsum; simp at hsum; omega)
  exact ⟨o,(mem_occs hT).mp ho⟩

/-- `thm:action`: on both disjoint unions the lifts commute, are involutions, and
come from one system preserving the finest classes between every pair of members. -/
theorem commuting_reversals (hL : Rib.IsCanonicalList L) :
    ∃ M : ∀ a b : Cube L, CoarMor (Rib.prod L).w (memberRib L a.val).c (memberRib L b.val).c,
      IsActionSystem L M ∧ (∀ s, Function.Involutive (moveOrder M s)) ∧
      (∀ s r, Function.Commute (moveOrder M s) (moveOrder M r)) ∧
      (∀ s, Function.Involutive (moveMark M s)) ∧
      (∀ s r, Function.Commute (moveMark M s) (moveMark M r)) := by
  obtain ⟨m,h⟩ := action_system hL
  have hi : ∀ a (x : MarkedOrders L a), (m a a).toMark x = x :=
    fun a x => DFunLike.congr_fun (h.1 a) x
  have hc : ∀ a b c (x : MarkedOrders L a), (m b c).toMark ((m a b).toMark x) =
      (m a c).toMark x := fun a b c x => DFunLike.congr_fun (h.2.1 a b c).symm x
  refine ⟨m,h,?_,?_,total_moves (X := MarkedOrders L) (fun a b => (m a b).toMark) hi hc⟩
  all_goals
    have base := total_moves (X := Orders L) (fun a b => (m a b).base)
      (fun a T => by
        obtain ⟨o,ho⟩ := order_has_gap hL T
        exact congrArg Sigma.fst (hi a ⟨T,o,ho⟩))
      (fun a b c T => by
        obtain ⟨o,ho⟩ := order_has_gap hL T
        exact congrArg Sigma.fst (hc a b c ⟨T,o,ho⟩))
    first | exact base.1 | exact base.2

end
end SkewRibbonCuts
