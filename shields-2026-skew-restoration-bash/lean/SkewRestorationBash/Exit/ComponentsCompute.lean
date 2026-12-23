/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.InteriorTopology

/-!
# Computing the edge components of a concrete diagram

`edgeComponents` is defined through the reachability relation and is noncomputable.  For a concrete
diagram the two facts that determine its components are decidable: each proposed component is closed
under edge adjacency inside the diagram, and each is *chained* (its cells can be listed so that every
cell after the first is adjacent to an earlier one).  `edgeComponents_eq_of_parts` turns these into
an equality of finsets.
-/

namespace SkewRestorationBash

open CornerGluing
attribute [local instance 10] Classical.propDecidable

/-- A chain: every cell after the first is edge-adjacent to an earlier one of the list. -/
def IsChain : List (ℤ × ℤ) → Prop
  | [] => True
  | c :: l => ∀ k : Fin l.length, ∃ j : ℕ, j < k.val + 1 ∧
      CellAdj (l.get k) ((c :: l).getD j (0, 0))

instance (l : List (ℤ × ℤ)) : Decidable (IsChain l) := by
  cases l <;> unfold IsChain <;> infer_instance

/-- Every cell of a chain in `S` reaches the head of the chain inside `S`. -/
theorem diagReach_of_chain {S : Diagram} {c : ℤ × ℤ} {l : List (ℤ × ℤ)} (hchain : IsChain (c :: l))
    (hS : ∀ x ∈ c :: l, x ∈ S) : ∀ x ∈ c :: l, DiagReach S x c := by
  have key : ∀ n : ℕ, ∀ hn : n < (c :: l).length, DiagReach S ((c :: l).get ⟨n, hn⟩) c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | m
      · exact Relation.ReflTransGen.refl
      · have hm : m < l.length := by simpa using hn
        obtain ⟨j, hj, hadj⟩ := hchain ⟨m, hm⟩
        have hjl : j < (c :: l).length := by simp; omega
        have hge : (c :: l).getD j (0, 0) = (c :: l).get ⟨j, hjl⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
        rw [hge] at hadj
        have h1 := ih j (by omega) hjl
        have hx : (c :: l).get ⟨m + 1, hn⟩ = l.get ⟨m, hm⟩ := rfl
        rw [hx]
        refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨?_, ?_, hadj⟩) h1
        · exact hS _ (List.mem_cons_of_mem c (List.get_mem l ⟨m, hm⟩))
        · exact hS _ (List.get_mem _ _)
  intro x hx
  obtain ⟨⟨n, hn⟩, rfl⟩ := List.mem_iff_get.mp hx
  exact key n hn

/-- A subset of `S` that is closed under edge adjacency inside `S` and contains `a` has, as the
component of `a`, exactly the cells reachable from `a`; if all its cells reach `a`, it is that
component. -/
theorem component_eq_of_closed {S A : Diagram} {a : ℤ × ℤ} (haA : a ∈ A) (hAS : A ⊆ S)
    (hclosed : ∀ x ∈ A, ∀ y ∈ S, CellAdj x y → y ∈ A) (hreach : ∀ x ∈ A, DiagReach S x a) :
    S.filter (fun y => DiagReach S a y) = A := by
  classical
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, hr⟩
    have : ∀ z, DiagReach S a z → z ∈ A := by
      intro z hz
      induction hz with
      | refl => exact haA
      | tail _ hab ih => exact hclosed _ ih _ hab.2.1 hab.2.2
    exact this y hr
  · intro hy
    exact ⟨hAS hy, (hreach y hy).symm⟩

/-- **The edge components of a diagram that is a union of two closed chains.** -/
theorem edgeComponents_eq_of_parts {S A B : Diagram} {a b : ℤ × ℤ} {la lb : List (ℤ × ℤ)}
    (hA : A = (a :: la).toFinset) (hB : B = (b :: lb).toFinset)
    (hunion : S = A ∪ B) (hchA : IsChain (a :: la)) (hchB : IsChain (b :: lb))
    (hclA : ∀ x ∈ A, ∀ y ∈ S, CellAdj x y → y ∈ A)
    (hclB : ∀ x ∈ B, ∀ y ∈ S, CellAdj x y → y ∈ B) :
    edgeComponents S = {A, B} := by
  classical
  have hAS : A ⊆ S := by rw [hunion]; exact Finset.subset_union_left
  have hBS : B ⊆ S := by rw [hunion]; exact Finset.subset_union_right
  have haA : a ∈ A := by rw [hA]; simp
  have hbB : b ∈ B := by rw [hB]; simp
  have hrA : ∀ x ∈ A, DiagReach S x a := fun x hx => by
    refine diagReach_of_chain hchA (fun y hy => hAS (by rw [hA]; simpa using hy)) x ?_
    rw [hA] at hx; simpa using hx
  have hrB : ∀ x ∈ B, DiagReach S x b := fun x hx => by
    refine diagReach_of_chain hchB (fun y hy => hBS (by rw [hB]; simpa using hy)) x ?_
    rw [hB] at hx; simpa using hx
  have cA := component_eq_of_closed haA hAS hclA hrA
  have cB := component_eq_of_closed hbB hBS hclB hrB
  have same : ∀ {X : Diagram} {x a' : ℤ × ℤ}, DiagReach S x a' →
      S.filter (fun y => DiagReach S x y) = S.filter (fun y => DiagReach S a' y) := by
    intro X x a' hx
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h, r⟩ => ⟨h, hx.symm.trans r⟩, fun ⟨h, r⟩ => ⟨h, hx.trans r⟩⟩
  ext C
  rw [mem_edgeComponents, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hunion] at hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · left
      rw [same (X := A) (hrA x hxA), cA]
    · right
      rw [same (X := B) (hrB x hxB), cB]
  · rintro (rfl | rfl)
    · exact ⟨a, hAS haA, cA.symm⟩
    · exact ⟨b, hBS hbB, cB.symm⟩

end SkewRestorationBash
