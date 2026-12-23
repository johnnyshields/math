/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.PairInventory

/-!
# The two exceptional pairs

`lem:unit` in `sec:exchange` of `shields-2026-skew-ribbon-cuts.tex`.
Erase one pair from each surplus component, then match the remaining fibers.
-/
namespace SkewRibbonCuts.Exchange
open Finset Buffer
noncomputable section

variable {P Q A : Finset ℕ} {t : ℕ} {M : Multiset ℕ}

def label (A : Finset ℕ) (t : ℕ) (z : Duo) := comp A t z.1.sum

lemma label_count (P Q A : Finset ℕ) (t : ℕ) (M : Multiset ℕ) (ht : M.sum = t)
    {a : ℕ} (ha : a ≤ t) :
    ((pairs P Q M).filter fun z => label A t z = comp A t a).card =
      (joinPoly P Q t (comp A t a)).coeff M := by
  classical
  subst t
  rw [← pair_count P Q M (comp A M.sum a) (filter_subset _ _)]
  congr 1
  refine filter_congr fun z hz => ?_
  have hs := sum_le hz
  rw [label,comp_eq_iff hs ha]
  rw [comp,mem_filter,mem_range]
  exact ⟨fun h => ⟨by omega,reach_symm h⟩,fun h => reach_symm h.2⟩

/-- A unit difference at two distinct labels gives a bijection except for one
specified-label element on either side. -/
lemma match_except {α β : Type} [DecidableEq α] [DecidableEq β] (X Y : Finset α)
    (f : α → β) (u v : β) (hne : u ≠ v)
    (h : ∀ k, ((X.filter fun x => f x = k).card : ℤ) - (Y.filter fun y => f y = k).card =
      (if k = u then 1 else 0) - (if k = v then 1 else 0)) :
    ∃ x ∈ X, ∃ y ∈ Y, f x = u ∧ f y = v ∧
      ∃ e : X.erase x ≃ Y.erase y, ∀ z, f (e z).val = f z.val := by
  have hu := h u
  have hv := h v
  simp [hne,hne.symm] at hu hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (X.filter fun x => f x = u).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Y.filter fun y => f y = v).card by omega)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  refine ⟨x,hx,y,hy,ex,ey,exists_equiv_of_fiber_card _ _ f f ?_⟩
  intro k
  have rem (S : Finset α) (z : α) (hz : z ∈ S) :
      ((S.erase z).filter fun a => f a = k).card + (if k = f z then 1 else 0) =
        (S.filter fun a => f a = k).card := by
    rw [filter_erase]
    split_ifs with he
    · have hmem : z ∈ S.filter (fun a => f a = k) := mem_filter.mpr ⟨hz,he.symm⟩
      have := card_pos.mpr ⟨z,hmem⟩
      rw [card_erase_of_mem hmem]; omega
    · rw [erase_eq_of_notMem (a := z) (fun h' => he (mem_filter.mp h').2.symm),add_zero]
  have h1 := rem X x hx
  have h2 := rem Y y hy
  rw [ex] at h1
  rw [ey] at h2
  have hd := h k
  split_ifs at * <;> omega

/-- `lem:unit`: an actual matching, including both signs and the positions of the
exceptions in the graph just before the birth. -/
theorem exceptional_pairs (ht : t ∈ births P Q t) :
    let M := (birthData P Q t).1
    let A := births P Q (t-1)
    ∃ x ∈ pairs P Q M, ∃ y ∈ pairs Q P M,
      (∃ e : (pairs P Q M).erase x ≃ (pairs Q P M).erase y,
        ∀ z, Reach A t z.val.1.sum (e z).val.1.sum) ∧
      (((birthData P Q t).2 = 1 ∧ Reach A t t x.1.sum ∧ Reach A t 0 y.1.sum) ∨
       ((birthData P Q t).2 = -1 ∧ Reach A t 0 x.1.sum ∧ Reach A t t y.1.sum)) := by
  classical
  let M := (birthData P Q t).1
  let A := births P Q (t-1)
  let f := label A t
  let s := (birthData P Q t).2
  let u := if s = 1 then comp A t t else comp A t 0
  let v := if s = 1 then comp A t 0 else comp A t t
  have hs : M.sum = t := birthData_sum ht
  have hne : comp A t 0 ≠ comp A t t := fun e => birth_not_reach' ht
    ((comp_eq_iff (Nat.zero_le t) le_rfl).mp e)
  have huv : u ≠ v := by unfold u v; split <;> first | exact hne.symm | exact hne
  have le : ∀ {L H z}, z ∈ pairs L H M → z.1.sum ≤ t := fun h => hs ▸ sum_le h
  have hd : ∀ k, (((pairs P Q M).filter fun x => f x = k).card : ℤ) -
      ((pairs Q P M).filter fun y => f y = k).card =
      (if k = u then 1 else 0) - (if k = v then 1 else 0) := by
    intro k
    by_cases hc : ∃ a ≤ t, k = comp A t a
    · obtain ⟨a,ha,rfl⟩ := hc
      rw [label_count P Q A t M hs ha,label_count Q P A t M hs ha]
      have h := unit_discrepancy ht ha
      change ((joinPoly P Q t (comp A t a)).coeff M : ℤ) -
        (joinPoly Q P t (comp A t a)).coeff M =
        if Reach A t a 0 then -s else if Reach A t a t then s else 0 at h
      rw [h,← comp_eq_iff ha (Nat.zero_le _),← comp_eq_iff ha le_rfl]
      have he : s = 1 ∨ s = -1 := birthData_eps ht
      unfold u v
      split_ifs <;> grind
    · have zero (L H) : ((pairs L H M).filter fun x => f x = k) = ∅ :=
        filter_eq_empty_iff.mpr fun z hz e => hc ⟨_,le hz,e.symm⟩
      have h0 : k ≠ comp A t 0 := fun e => hc ⟨0,by omega,e⟩
      have h1 : k ≠ comp A t t := fun e => hc ⟨t,le_rfl,e⟩
      have hu : k ≠ u := by unfold u; split <;> assumption
      have hv : k ≠ v := by unfold v; split <;> assumption
      simp [zero,hu,hv]
  obtain ⟨x,hx,y,hy,ex,ey,e,he⟩ := match_except _ _ f u v huv hd
  refine ⟨x,hx,y,hy,⟨e,fun z => (comp_eq_iff (le (mem_of_mem_erase z.property))
    (le (mem_of_mem_erase (e z).property))).mp (he z).symm⟩,?_⟩
  have hε : s = 1 ∨ s = -1 := birthData_eps ht
  rcases hε with h | h
  · simp only [u,v,h,↓reduceIte] at ex ey
    exact Or.inl ⟨h,(comp_eq_iff le_rfl (le hx)).mp ex.symm,
      (comp_eq_iff (Nat.zero_le _) (le hy)).mp ey.symm⟩
  · simp only [u,v,h,show (-1 : ℤ) ≠ 1 by decide,↓reduceIte] at ex ey
    exact Or.inr ⟨h,(comp_eq_iff (Nat.zero_le _) (le hx)).mp ex.symm,
      (comp_eq_iff le_rfl (le hy)).mp ey.symm⟩

end
end SkewRibbonCuts.Exchange
