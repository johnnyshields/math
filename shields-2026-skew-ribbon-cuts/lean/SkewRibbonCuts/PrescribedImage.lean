/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Examples
import SkewRibbonCuts.JointLabels

/-!
# Prescribing an image in a joint inventory

The conclusion of `ex:turn` in `sec:transport` of `shields-2026-skew-ribbon-cuts.tex`.
The designated two orders can be paired within a bijection of the entire families.
-/
namespace SkewRibbonCuts
open SkewRibbonCoarsenings Finset

lemma prescribe {α β : Type} {X Y : Finset α} {f : α → β} [DecidableEq β]
    (h : ∀ k, (X.filter fun a => f a = k).card = (Y.filter fun a => f a = k).card)
    (a : ↥X) (b : ↥Y) (hab : f a.val = f b.val) :
    ∃ e : ↥X ≃ ↥Y, e a = b ∧ ∀ x, f (e x).val = f x.val := by
  classical
  obtain ⟨e,he⟩ := exists_equiv_of_fiber_card X Y f f h
  refine ⟨e.trans (Equiv.swap (e a) b),Equiv.swap_apply_left _ _,fun x => ?_⟩
  rw [Equiv.trans_apply]
  by_cases h1 : e x = e a
  · rw [h1,Equiv.swap_apply_left,e.injective h1,hab]
  by_cases h2 : e x = b
  · rw [h2,Equiv.swap_apply_right,he,hab,← h2,he]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2,he]

namespace Examples

theorem prescribed_turn :
    ∃ e : ↥turnP.powerset ≃ ↥turnQ.powerset,
      (e ⟨{1,5},mem_powerset.mpr turn_reversal_141.1⟩).val = {2,3} ∧
      ∀ T, labels turnP turnQ 7 (e T).val = labels turnP turnQ 7 T.val := by
  classical
  obtain ⟨hp,hq,hrev,_⟩ := turn_halfturns
  have hG : G 7 turnP = G 7 turnQ := by rw [← hrev,G_revCuts _ _ hp]
  let A : ↥turnP.powerset := ⟨{1,5},mem_powerset.mpr turn_reversal_141.1⟩
  let B : ↥turnQ.powerset := ⟨{2,3},mem_powerset.mpr turn_image_214.1⟩
  have he : labels turnP turnQ 7 A.val = labels turnP turnQ 7 B.val := by
    have ha : IsCutSet 7 A.val := turn_reversal_141.1.trans hp
    have hb : IsCutSet 7 B.val := turn_image_214.1.trans hq
    obtain ⟨_,hg,g1,g4,g2,j1,j4,j2,h4,h2,h1,_⟩ := turn_image_214
    have ca : (occs 7 A.val).card = 3 := by
      have h := congrArg Multiset.card (gaps_eq_occs (by decide) ha)
      rw [show gaps 7 A.val = _ from turn_reversal_141.2.1] at h
      simpa using h.symm
    have cb : (occs 7 B.val).card = 3 := by
      have h := congrArg Multiset.card (gaps_eq_occs (by decide) hb)
      rw [show gaps 7 B.val = _ from hg] at h
      simpa using h.symm
    have ea : occs 7 A.val = {(0,1),(1,4),(5,2)} := by
      symm; apply eq_of_subset_of_card_le _ (by rw [ca]; decide)
      simp [Finset.insert_subset_iff,mem_occs ha,g1,g4,g2,A]
    have eb : occs 7 B.val = {(2,1),(3,4),(0,2)} := by
      symm; apply eq_of_subset_of_card_le _ (by rw [cb]; decide)
      simp [Finset.insert_subset_iff,mem_occs hb,j1,j4,j2,B]
    rw [labels,labels,ea,eb]
    have eq1 := Hybrid.labelRep_eq_of_reach (n := 7) (g := 1) (by decide) h1
    have eq2 := Hybrid.labelRep_eq_of_reach (n := 7) (g := 2) (by decide) h2
    have eq4 := Hybrid.labelRep_eq_of_reach (n := 7) (g := 4) (by decide) h4
    let f := fun o : ℕ × ℕ => (o.2,labelRep turnP turnQ 7 o.2 o.1)
    change ([(0,1),(1,4),(5,2)] : Multiset (ℕ × ℕ)).map f =
      ([(2,1),(3,4),(0,2)] : Multiset (ℕ × ℕ)).map f
    simp [f,eq1,eq2,eq4]
  obtain ⟨e,he',h⟩ := prescribe (Hybrid.labels_count hp hq hG (by decide)) A B he
  exact ⟨e,congrArg Subtype.val he',h⟩

end Examples
end SkewRibbonCuts
