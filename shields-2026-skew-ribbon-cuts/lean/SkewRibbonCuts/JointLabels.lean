/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Action
import SkewRibbonCuts.Positions

/-!
# Joint labels for an arbitrary coherent family

The equivalence after `thm:positions`(iii), `sec:transport` of
`shields-2026-skew-ribbon-cuts.tex`. The reverse implication counts the choices of a mark
in a label multiset; in particular it does not distinguish equal lengths by naming them.
-/
namespace SkewRibbonCuts
open SkewRibbonCoarsenings Finset
noncomputable section

open Classical in
def startClass (R : Fam) (t a : ℕ) := (range (t + 1)).filter (R t a)

variable {n t : ℕ} {P Q T : Finset ℕ} {R : Fam}

lemma startClass_eq (hR : IsPartitionThrough R (n - 1)) (ht : t < n)
    {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t) : startClass R t a = startClass R t b ↔ R t a b := by
  classical
  obtain ⟨hr,hs,he⟩ := hR t (by omega)
  constructor
  · intro eq
    have h : b ∈ startClass R t a := by
      rw [eq]; exact mem_filter.mpr ⟨mem_range.mpr (by omega),hr b hb⟩
    exact (mem_filter.mp h).2
  · intro h
    apply filter_congr
    intro c hc
    have hct := Nat.le_of_lt_succ (mem_range.mp hc)
    exact ⟨he b hb a ha c hct (hs a ha b hb h),he a ha b hb c hct h⟩

abbrev Joint := Multiset (ℕ × Finset ℕ)

def joint (R : Fam) (n : ℕ) (T : Finset ℕ) : Joint :=
  (occs n T).val.map fun o => (o.2, startClass R (n - o.2) o.1)

lemma gap_bound {a j : ℕ} (hT : IsCutSet n T) (g : IsGap n T a j) : a + j ≤ n := by
  rcases g.2.2.1 with h | h
  · exact h.le
  · exact (mem_Ioo.mp (hT h)).2.le

lemma joint_map (hT : IsCutSet n T) (hR : IsPartitionThrough R (n - 1))
    (hf : FinerThrough (finest P Q) R (n - 1)) :
    joint R n T = (labels P Q n T).map (fun z => (z.1,startClass R (n-z.1) z.2)) := by
  unfold joint labels
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro o ho
  have g := (mem_occs hT).mp ho
  have hj := g.1
  have hb := gap_bound hT g
  have h : finest P Q (n-o.2) o.1 (labelRep P Q n o.2 o.1) :=
    Nat.sInf_mem (show {b | finest P Q (n-o.2) o.1 b}.Nonempty from
      ⟨o.1, Relation.ReflTransGen.refl⟩)
  have hr : labelRep P Q n o.2 o.1 ≤ n - o.2 :=
    le_trans (Nat.sInf_le (s := {b | finest P Q (n-o.2) o.1 b})
      (show finest P Q (n-o.2) o.1 o.1 from Relation.ReflTransGen.refl)) (by omega)
  exact Prod.ext rfl ((startClass_eq hR (by omega) (by omega) hr).mpr
    (hf _ (by omega) _ (by omega) _ hr h))

lemma sum_of_counts {α β : Type} [DecidableEq β] (X Y : Finset α) (f : α → β)
    (h : ∀ b, (X.filter fun x => f x = b).card = (Y.filter fun y => f y = b).card)
    (u v : α → ℕ) (huv : ∀ x ∈ X, ∀ y ∈ Y, f x = f y → u x = v y) :
    ∑ x ∈ X, u x = ∑ y ∈ Y, v y := by
  obtain ⟨e,he⟩ := exists_equiv_of_fiber_card X Y f f h
  rw [← sum_attach X u,← sum_attach Y v]
  exact Fintype.sum_equiv e _ _ fun x => huv x x.property (e x) (e x).property (he x).symm

/-- How many occurrences of a given length and class can be marked with this exterior? -/
def marks (R : Fam) (n t a : ℕ) (M : Multiset ℕ) (Λ : Joint) : ℕ :=
  if (Λ.map Prod.fst).erase (n-t) = M then Λ.count (n-t,startClass R t a) else 0

open Classical in
lemma marks_eq (hT : IsCutSet n T) (hR : IsPartitionThrough R (n - 1))
    (ht : t < n) (M : Multiset ℕ) {a : ℕ} (ha : a ≤ t) :
    marks R n t a M (joint R n T) = ∑ b ∈ startClass R t a,
      if IsGap n T b (n-t) ∧ (gaps n T).erase (n-t) = M then 1 else 0 := by
  have hg : (joint R n T).map Prod.fst = gaps n T := by
    rw [gaps_eq_occs (by omega) hT,joint,Multiset.map_map]; rfl
  rw [marks,hg]
  split_ifs with he
  · simp only [he,and_true,← Finset.card_filter]
    let f := fun o : ℕ × ℕ => (o.2, startClass R (n - o.2) o.1)
    change ((occs n T).val.map f).count _ = _
    rw [Multiset.count_map]
    change ((occs n T).filter fun o => (n-t,startClass R t a) = f o).card = _
    apply card_nbij' Prod.fst (fun b => (b,n-t))
    · rintro ⟨b,j⟩ hb
      obtain ⟨ho,heq⟩ := mem_filter.mp hb
      have g := (mem_occs hT).mp ho
      change (n-t,startClass R t a) = (j,startClass R (n-j) b) at heq
      obtain ⟨rfl,hcl⟩ := Prod.mk.inj heq
      have hbt : b ≤ t := by have := gap_bound hT g; dsimp at this; omega
      rw [Nat.sub_sub_self ht.le] at hcl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),
        (startClass_eq hR ht ha hbt).mp hcl⟩,g⟩
    · intro b hb
      obtain ⟨hc,g⟩ := mem_filter.mp hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hc
      have hbt := Nat.le_of_lt_succ (mem_range.mp hb)
      refine mem_filter.mpr ⟨(mem_occs hT).mpr g,?_⟩
      simp [f,Nat.sub_sub_self ht.le,(startClass_eq hR ht ha hbt).mpr hb']
    · rintro ⟨b,j⟩ hb
      exact Prod.ext rfl (congrArg Prod.fst (mem_filter.mp hb).2)
    · exact fun _ _ => rfl
  · simp [he]

lemma classCount_sum (hP : IsCutSet n P) (hR : IsPartitionThrough R (n - 1))
    (ht : t < n) (M : Multiset ℕ) {a : ℕ} (ha : a ≤ t) :
    classCount n P R t M a = ∑ T ∈ P.powerset, marks R n t a M (joint R n T) := by
  classical
  unfold classCount markedCount
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun T h => (marks_eq (fun x hx => hP (mem_powerset.mp h hx) : IsCutSet n T)
    hR ht M ha).symm

/-- The joint inventory criterion for all coherent partitions, not just the finest. -/
theorem balanced_iff_joint (h : PositionHyp n P Q) (hR : IsPartitionThrough R (n - 1))
    (hc : CoherentThrough R (n - 1)) : BalancedThrough n P Q R (n - 1) ↔
      ∀ Λ, (P.powerset.filter fun T => joint R n T = Λ).card =
        (Q.powerset.filter fun T => joint R n T = Λ).card := by
  have hn := h.pos
  constructor
  · intro hb Λ
    have hf := finest_le h (by omega) hR hc hb
    rw [Finset.card_filter,Finset.card_filter]
    refine sum_of_counts _ _ _ (Hybrid.labels_count h.hP h.hQ h.hG hn) _ _ ?_
    intro X hx Y hy he
    have hX : IsCutSet n X := fun _ i => h.hP (mem_powerset.mp hx i)
    have hY : IsCutSet n Y := fun _ i => h.hQ (mem_powerset.mp hy i)
    simp only [joint_map hX hR hf, joint_map hY hR hf,he]
  · intro he t ht M a ha
    rw [classCount_sum h.hP hR (by omega) M ha,classCount_sum h.hQ hR (by omega) M ha]
    exact sum_of_counts _ _ _ he _ _ fun _ _ _ _ e => congrArg (marks R n t a M) e

end
end SkewRibbonCuts
