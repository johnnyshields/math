/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.RunTree
import SkewRibbonCuts.NodeTransport

/-!
# Reorienting a tree of runs

The tree construction in `thm:action` of `shields-2026-skew-ribbon-cuts.tex`.
Take the tree in the original orientation as common coordinates. At a reversed
level the local rule is fixed by the factor and the incoming multiplicity. The
occurrence map, not a permutation of distinct sizes, reindexes the children.
-/
namespace SkewRibbonCuts.Runs
open SkewRibbonCoarsenings SkewRibbonAYB ActionLayer
noncomputable section
variable {L : List Rib}

/-- The same local table is used for all nodes of the given type. -/
def rule (K : Rib) (h : K.Valid) (u : ℕ) (hu : 0 < u) := (node_maps h).choose u hu

lemma rule_classes (K : Rib) (h : K.Valid) (u : ℕ) (hu : 0 < u) :
    (rule K h u hu).PreservesClasses
      (finest (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u)) :=
  (node_maps h).choose_spec u hu

/-- Reindex children by corresponding occurrences before changing their orientations. -/
def nodeEquiv {n : ℕ} {P Q : Finset ℕ} {A B : List Rib} (f : CoarMor n P Q)
    (g : ∀ v : ℕ, 0 < v → Tree A v ≃ Tree B v) :
    (Σ T : Sub P, ∀ o : Gap n T.val, Tree A o.val.2) ≃
      (Σ T : Sub Q, ∀ o : Gap n T.val, Tree B o.val.2) := by
  refine Equiv.sigmaCongr f.base fun T => Equiv.piCongr (f.occ T) fun o => ?_
  rw [f.len T o]
  exact g _ o.property.1

/-- Coordinate change for all the reversed entries of a list. -/
def reorient (L : List Rib) (hL : ∀ K ∈ L, K.Valid) (L' : List Rib)
    (r : List.Forall₂ Rib.Rel L L') (u : ℕ) (hu : 0 < u) : Tree L u ≃ Tree L' u := by
  classical
  induction L generalizing L' u with
  | nil =>
    have e : L' = [] := List.eq_nil_of_length_eq_zero r.length_eq.symm
    subst L'; exact Equiv.refl _
  | cons K L ih =>
    have hK := hL K (by simp)
    have h := fun k hk => hL k (List.mem_cons_of_mem _ hk)
    cases L' with
    | nil => have := r.length_eq; simp at this
    | cons J L' =>
      have hr : Rib.Rel K J ∧ List.Forall₂ Rib.Rel L L' := by
        cases r; exact ⟨by assumption,by assumption⟩
      let g := ih h L' hr.2
      rw [Tree,Tree]
      by_cases he : J = K
      · subst J; exact nodeEquiv (CoarMor.refl _ _) g
      · have e : J = K.rev := Or.resolve_left hr.1 he
        subst J; exact nodeEquiv (rule K hK u hu) g

lemma near_one (K : Rib) : nearPowerCuts K.w K.c 1 = K.c := by
  ext x
  simp [nearPowerCuts]

def coordinates (hL : Rib.IsCanonicalList L) (a : Cube L) : Tree L 1 ≃ Orders L a := by
  have hl := fun k hk => (hL.1 k hk).1
  have hf := fun k hk => ((flip_canonical hL a.val).1 k hk).1
  refine (reorient L hl _ (forall₂_flipAt L a.val) 1 (by decide)).trans
    ((treeEquiv _ hf 1).trans ?_)
  rw [near_one]; exact Equiv.refl _

/-- The change of coordinates between members of the class is path independent. -/
def treeMove (hL : Rib.IsCanonicalList L) (s : Cube L) (x : Sigma (Orders L)) :
    Sigma (Orders L) :=
  ⟨toggle s x.1,coordinates hL (toggle s x.1) ((coordinates hL x.1).symm x.2)⟩

theorem tree_commutes (hL : Rib.IsCanonicalList L) :
    (∀ s, Function.Involutive (treeMove hL s)) ∧
    ∀ s r, Function.Commute (treeMove hL s) (treeMove hL r) := by
  exact total_moves (X := Orders L)
    (fun a b x => coordinates hL b ((coordinates hL a).symm x))
    (fun a x => Equiv.apply_symm_apply _ _) (fun a b c x => by simp)

end
end SkewRibbonCuts.Runs
