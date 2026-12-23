/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.RunFibers

/-!
# Recursive ordinary transport

`lem:ordinary`, `sec:insertion` of `shields-2026-skew-ribbon-cuts.tex`.
The recursion is on the whole weight. At a split it acts on retained joins by the
smaller map, and then matches the two refinement fibers without altering their gaps.
-/
namespace SkewRibbonCuts.Runs
open SkewRibbonCoarsenings Finset
noncomputable section
variable {n m e : ℕ} {P Q A B E : Finset ℕ}

abbrev Sub (P : Finset ℕ) := {T // T ⊆ P}
abbrev Ordinary (n : ℕ) (P Q : Finset ℕ) :=
  {f : Sub P ≃ Sub Q // ∀ T, gaps n (f T).val = gaps n T.val}

def splitRuns (hA : IsCutSet m A) (he : 0 < e) (hE : IsCutSet e E) :
    Sub (compCuts m A e E) ≃ Σ U : Sub A, ↥(fiber m e E U.val) where
  toFun x := ⟨⟨sampleCuts e m x.val,joins_subset he hE x.property⟩,
    ⟨x.val,mem_filter.mpr ⟨mem_powerset.mpr (restrict_joins hA x.property),rfl⟩⟩⟩
  invFun x := ⟨x.2.val,(mem_powerset.mp (mem_filter.mp x.2.property).1).trans (mono x.1.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨U,hU⟩,⟨T,hT⟩⟩
    have h : sampleCuts e m T = U := (mem_filter.mp hT).2
    subst U; rfl

/-- Lift the smaller map, with the retained joins prescribed, rather than choosing a
permutation of all coarsenings of a given inventory. -/
theorem lift_runs (hA : IsCutSet m A) (hB : IsCutSet m B) (he : 0 < e)
    (hE : IsCutSet e E) (hm : 0 < m) (f : Ordinary m A B) :
    ∃ g : Ordinary (m*e) (compCuts m A e E) (compCuts m B e E), ∀ T,
      sampleCuts e m (g.val T).val = (f.val ((splitRuns hA he hE T).1)).val := by
  have hex (U : Sub A) := fiber_transport he hE hm (U.property.trans hA)
    ((f.val U).property.trans hB) (f.property U).symm
  choose r hr using hex
  let g := (splitRuns hA he hE).trans ((Equiv.sigmaCongr f.val r).trans
    (splitRuns hB he hE).symm)
  refine ⟨⟨g,fun T => hr _ (splitRuns hA he hE T).2⟩,?_⟩
  intro T
  exact (mem_filter.mp (r _ (splitRuns hA he hE T).2).property).2

lemma rev_subset (n : ℕ) (h : P ⊆ Q) : revCuts n P ⊆ revCuts n Q := image_mono _ h

def turn (hP : IsCutSet n P) : Ordinary n P (revCuts n P) :=
  ⟨{toFun := fun T => ⟨revCuts n T.val,rev_subset n T.property⟩
    invFun := fun T => ⟨revCuts n T.val,by
      have h := rev_subset n T.property
      rwa [revCuts_revCuts hP] at h⟩
    left_inv := fun T => Subtype.ext (revCuts_revCuts (T.property.trans hP))
    right_inv := fun T => Subtype.ext (revCuts_revCuts (T.property.trans (revCuts_isCutSet hP)))},
    fun T => gaps_revCuts n T.val (T.property.trans hP)⟩

def orient (hQ : IsCutSet n Q) (h : B = Q ∨ B = revCuts n Q) : Ordinary n B Q := by
  by_cases e : B = Q
  · subst B; exact ⟨Equiv.refl _,fun _ => rfl⟩
  · have e' := h.resolve_left e
    subst B
    exact ⟨(turn hQ).val.symm,fun T => by
      have ht := (turn hQ).property ((turn hQ).val.symm T)
      rw [Equiv.apply_symm_apply] at ht; exact ht.symm⟩

/-- Data for the nontrivial branch of the recursion. -/
structure Split (n : ℕ) (P Q : Finset ℕ) where
  m : ℕ
  e : ℕ
  A : Finset ℕ
  B : Finset ℕ
  E : Finset ℕ
  weight : m * e = n
  smaller : m < n
  pos : 0 < e
  inner : IsCutSet e E
  outer : PositionHyp m A B
  left : P = compCuts m A e E
  right : compCuts m B e E = Q ∨ compCuts m B e E = revCuts n Q

lemma split_exists (h : PositionHyp n P Q) (same : Q ≠ P) (rev : Q ≠ revCuts n P) :
    Nonempty (Split n P Q) := by
  obtain ⟨_,_,Z,hZ,_,_,m,e,A,B,E,hw,hm,hmn,he,_,_,hA,hB,hE,hP,hZ',hg,_⟩ :=
    common_inner_full h.hP h.hQ h.hG same rev
  rw [hZ'] at hZ
  exact ⟨⟨m,e,A,B,E,hw,hmn,by omega,hE,⟨by omega,hA,hB,hg⟩,hP,hZ⟩⟩

/-- The recursive choice records an actual reduction on the outer weight. -/
def ordinary {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) : Ordinary n P Q := by
  classical
  by_cases same : Q = P
  · subst Q; exact ⟨Equiv.refl _,fun _ => rfl⟩
  by_cases rev : Q = revCuts n P
  · subst Q; exact turn h.hP
  let s := Classical.choice (split_exists h same rev)
  let f := ordinary s.outer
  let g := (lift_runs s.outer.hP s.outer.hQ s.pos s.inner s.outer.pos f).choose
  let g' : Ordinary n P (compCuts s.m s.B s.e s.E) :=
    Eq.mp (congrArg₂ (fun w X => Ordinary w X (compCuts s.m s.B s.e s.E))
      s.weight s.left.symm) g
  let o := orient h.hQ s.right
  exact ⟨g'.val.trans o.val,fun T => (o.property _).trans (g'.property T)⟩
termination_by n
decreasing_by exact s.smaller

end
end SkewRibbonCuts.Runs
