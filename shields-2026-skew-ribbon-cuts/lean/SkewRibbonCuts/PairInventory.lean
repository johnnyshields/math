/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.RecursiveExchange
import SkewRibbonCuts.Buffer
import SkewRibbonAYB.Cuts

/-!
# The prefix fibers of the exchange

`sec:exchange`, `lem:unit` and `eq:bridge` of `shields-2026-skew-ribbon-cuts.tex`.
The coefficient at an exterior counts actual ordered pairs of lists, including empty arms.
-/
namespace SkewRibbonCuts.Exchange
open SkewRibbonCoarsenings SkewRibbonAYB Finset
noncomputable section

lemma legal_iff (μ : ℕ → Prop) (l : List ℕ) :
    Legal μ l ↔ IsParts l ∧ (∀ x ∈ partsCuts l, μ x) ∧ (l ≠ [] → μ l.sum) := by
  induction l generalizing μ with
  | nil => simp [Legal, IsParts, partsCuts]
  | cons x l ih =>
    rw [Legal, ih]
    cases l with
    | nil => simp [IsParts, partsCuts]
    | cons y l =>
      simp only [IsParts, List.forall_mem_cons, partsCuts_cons x (List.cons_ne_nil _ _),
        forall_mem_insert, forall_mem_image, List.cons_ne_nil, ne_eq, not_false_eq_true,
        true_implies, List.sum_cons, shift]
      tauto

def arm (P : Finset ℕ) (a : ℕ) : Finset (List ℕ) :=
  if a = 0 then {[]} else if a ∈ P then
    ((P.filter fun x => 0 < x ∧ x < a).powerset).image (cutsParts a) else ∅

variable {P Q : Finset ℕ} {a t : ℕ} {M : Multiset ℕ}

lemma sub_valid {U : Finset ℕ} (h : U ∈ (P.filter fun x => 0 < x ∧ x < a).powerset) :
    IsCutSet a U := fun _ hx => mem_Ioo.mpr (mem_filter.mp (mem_powerset.mp h hx)).2

lemma mem_arm {l : List ℕ} : l ∈ arm P a ↔ Legal (· ∈ P) l ∧ l.sum = a := by
  rw [legal_iff, arm]
  split_ifs with e h
  · subst a
    simp only [mem_singleton]
    constructor
    · rintro rfl; simp [IsParts, partsCuts]
    · exact fun h => eq_nil_of_sum_eq_zero h.1.1 h.2
  · constructor
    · intro hmem
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hmem
      obtain ⟨hp,hs,hc⟩ := cutsParts_spec (sub_valid hU)
      exact ⟨⟨hp,fun x hx => (mem_filter.mp (mem_powerset.mp hU (hc ▸ hx : x ∈ U))).1,
        fun _ => hs.symm ▸ h⟩,hs⟩
    · rintro ⟨⟨hp,hc,_⟩,rfl⟩
      have hu := partsCuts_isCutSet hp
      exact mem_image.mpr ⟨partsCuts l,mem_powerset.mpr fun x hx =>
        mem_filter.mpr ⟨hc x hx,mem_Ioo.mp (hu hx)⟩,
        partsCuts_injective (cutsParts_spec hu).1 hp (cutsParts_spec hu).2.1
          (cutsParts_spec hu).2.2⟩
  · simp only [notMem_empty, false_iff]
    rintro ⟨⟨_,_,h'⟩,rfl⟩
    exact h (h' (by rintro rfl; simp at e))

lemma pref_arm (P : Finset ℕ) (a : ℕ) :
    prefPoly P a = ∑ l ∈ arm P a, (AddMonoidAlgebra.single (l : Multiset ℕ) 1 : Poly) := by
  classical
  unfold prefPoly arm
  split_ifs with e h
  · simp; rfl
  · rw [sum_image]
    · refine sum_congr rfl fun U hU => ?_
      obtain ⟨hp,hs,hc⟩ := cutsParts_spec (sub_valid hU)
      have he := gaps_partsCuts _ hp (by intro hnil; rw [hnil] at hs; simp_all)
      rw [hs,hc] at he
      rw [he]
    · intro U hU V hV he
      exact (cutsParts_spec (sub_valid hU)).2.2.symm.trans
        ((congrArg partsCuts he).trans (cutsParts_spec (sub_valid hV)).2.2)
  · simp

abbrev Duo := List ℕ × List ℕ

def bag (z : Duo) : Multiset ℕ := (z.1 : Multiset ℕ) + z.2

def pairs (P Q : Finset ℕ) (M : Multiset ℕ) : Finset Duo :=
  ((range (M.sum+1)).biUnion fun a => arm P a ×ˢ arm Q (M.sum-a)).filter (fun z => bag z = M)

lemma bag_sum (z : Duo) : (bag z).sum = z.1.sum + z.2.sum := by simp [bag]

lemma mem_pairs {z : Duo} : z ∈ pairs P Q M ↔
    Legal (· ∈ P) z.1 ∧ Legal (· ∈ Q) z.2 ∧ bag z = M := by
  simp only [pairs,mem_filter,mem_biUnion,mem_range,mem_product,mem_arm]
  constructor
  · rintro ⟨⟨_,_,⟨h,_⟩,g,_⟩,e⟩; exact ⟨h,g,e⟩
  · rintro ⟨h,g,rfl⟩
    rw [bag_sum]
    exact ⟨⟨_,by omega,⟨h,rfl⟩,g,by omega⟩,rfl⟩

lemma sum_le {z : Duo} (h : z ∈ pairs P Q M) : z.1.sum ≤ M.sum := by
  rw [← (mem_pairs.mp h).2.2,bag_sum]; omega

/-- The coefficient on an arbitrary set of first weights. -/
theorem pair_count (P Q : Finset ℕ) (M : Multiset ℕ) (K : Finset ℕ)
    (_hK : K ⊆ range (M.sum + 1)) :
    ((pairs P Q M).filter fun z => z.1.sum ∈ K).card = (joinPoly P Q M.sum K).coeff M := by
  classical
  let f := fun a => (arm P a ×ˢ arm Q (M.sum-a)).filter fun z => bag z = M
  have eq : ((pairs P Q M).filter fun z => z.1.sum ∈ K) = K.biUnion f := by
    ext z
    simp only [mem_filter, mem_pairs, mem_biUnion, f, mem_product, mem_arm]
    constructor
    · rintro ⟨⟨h,g,rfl⟩,hk⟩
      rw [bag_sum]; exact ⟨_,hk,⟨⟨h,rfl⟩,g,by omega⟩,rfl⟩
    · rintro ⟨a,ha,⟨⟨h,rfl⟩,g,_⟩,e⟩; exact ⟨⟨h,g,e⟩,ha⟩
  rw [eq, card_biUnion, joinPoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  · refine sum_congr rfl fun a _ => ?_
    rw [pref_arm, pref_arm, sum_mul]
    simp only [mul_sum]
    rw [← sum_product' _ _ (fun (l r : List ℕ) =>
      (AddMonoidAlgebra.single (l : Multiset ℕ) 1 : Poly) *
        AddMonoidAlgebra.single (r : Multiset ℕ) 1)]
    simp only [f, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, bag]
    exact Finset.card_filter (s := arm P a ×ˢ arm Q (M.sum-a)) (p := fun z => bag z = M)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hi hj
    exact hij ((mem_arm.mp (mem_product.mp (mem_filter.mp hi).1).1).2.symm.trans
      (mem_arm.mp (mem_product.mp (mem_filter.mp hj).1).1).2)

end
end SkewRibbonCuts.Exchange
