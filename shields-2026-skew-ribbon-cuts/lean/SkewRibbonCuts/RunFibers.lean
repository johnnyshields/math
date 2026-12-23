/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.CommonInner
import SkewRibbonCuts.TransportLabels

/-!
# Refining an outer coarsening

`lem:ordinary` and `prop:lift` in `shields-2026-skew-ribbon-cuts.tex`.
On a fixed set of retained joins the inventory of the refinements is the substitution
applied to a *single* monomial. This follows by cancellation on the Boolean lattice of
joins, including the case with no retained join.
-/
namespace SkewRibbonCuts.Runs
open SkewRibbonCoarsenings Finset
noncomputable section
variable {m e : ℕ} {A B E : Finset ℕ}

/-- Refinements retaining precisely the joins in `B`. -/
def fiber (m e : ℕ) (E B : Finset ℕ) :=
  (compCuts m B e E).powerset.filter fun T => sampleCuts e m T = B

lemma joins_subset (he : 0 < e) (hE : IsCutSet e E) {T : Finset ℕ}
    (hT : T ⊆ compCuts m A e E) : sampleCuts e m T ⊆ A := by
  intro x hx
  exact (mem_compCuts_of_dvd he hE x).mp (hT (mem_sampleCuts.mp hx).2)

lemma restrict_joins (hA : IsCutSet m A) {T : Finset ℕ} (hT : T ⊆ compCuts m A e E) :
    T ⊆ compCuts m (sampleCuts e m T) e E := by
  intro x hx
  rcases mem_compCuts.mp (hT hx) with ⟨i,hi,rfl⟩ | h
  · exact mem_compCuts.mpr (.inl ⟨i,mem_filter.mpr ⟨hA hi,hx⟩,rfl⟩)
  · exact mem_compCuts.mpr (.inr h)

lemma mono (h : B ⊆ A) : compCuts m B e E ⊆ compCuts m A e E :=
  union_subset_union (image_mono _ h) (Subset.refl _)

lemma fiber_eq (hA : IsCutSet m A) (hB : B ⊆ A) :
    ((compCuts m A e E).powerset.filter fun T => sampleCuts e m T = B) = fiber m e E B := by
  ext T
  simp only [fiber, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hT,rfl⟩; exact ⟨restrict_joins hA hT,rfl⟩
  · exact fun h => ⟨h.1.trans (mono hB),h.2⟩

/-- Isolating a single outer order in the substitution formula. -/
theorem fiber_count (he : 0 < e) (hE : IsCutSet e E) (hm : 0 < m) (lam : Multiset ℕ)
    (hlam : ∀ x ∈ lam, 0 < x) (hA : IsCutSet m A) :
    (((fiber m e E A).filter (fun T => gaps (m*e) T = lam)).card : ℤ) =
      (Psi e E ((gaps m A).map hgen).prod).coeff (posParts lam).toFinsupp := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    have h := coeff_G (Nat.mul_pos hm he) (compCuts_isCutSet he hA hE) lam hlam
    rw [← Psi_G e E he hE m A hA, G, map_sum, MvPolynomial.coeff_sum, mult,
      Finset.card_filter, Nat.cast_sum] at h
    have hm' : ∀ T ∈ (compCuts m A e E).powerset, sampleCuts e m T ∈ A.powerset :=
      fun _ hT => mem_powerset.mpr (joins_subset he hE (mem_powerset.mp hT))
    rw [← sum_fiberwise_of_maps_to hm'] at h
    have ha : A ∈ A.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ ha,← sum_erase_add A.powerset _ ha] at h
    have aux (B) (hb : B ⊆ A) :
        ∑ T ∈ (compCuts m A e E).powerset with sampleCuts e m T = B,
          (↑(if gaps (m*e) T = lam then 1 else 0 : ℕ) : ℤ) =
          (((fiber m e E B).filter (fun T => gaps (m*e) T = lam)).card : ℤ) := by
      rw [fiber_eq hA hb, Finset.card_filter, Nat.cast_sum]
    rw [aux A (Subset.refl _)] at h
    refine (add_left_cancel (a := ∑ B ∈ A.powerset.erase A,
      (Psi e E ((gaps m B).map hgen).prod).coeff (posParts lam).toFinsupp) ?_).symm
    apply h.trans
    congr 1
    refine sum_congr rfl fun B hb => ?_
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    have hsub := mem_powerset.mp hb
    exact (aux B hsub).trans (ih B ⟨hsub,fun h => hne (Subset.antisymm hsub h)⟩ (hsub.trans hA))

/-- Match refinements of two outer orders with the same run sizes. -/
theorem fiber_transport (he : 0 < e) (hE : IsCutSet e E) (hm : 0 < m)
    (hA : IsCutSet m A) (hB : IsCutSet m B) (hg : gaps m A = gaps m B) :
    ∃ f : ↥(fiber m e E A) ≃ ↥(fiber m e E B), ∀ T, gaps (m*e) (f T).val = gaps (m*e) T.val := by
  apply exists_equiv_of_fiber_card _ _ (gaps (m*e)) (gaps (m*e))
  intro l
  by_cases hl : ∀ x ∈ l, 0 < x
  · have h := fiber_count he hE hm l hl hA
    rw [hg,← fiber_count he hE hm l hl hB] at h
    exact_mod_cast h
  · have zero (C) (hc : IsCutSet m C) :
        ((fiber m e E C).filter fun T => gaps (m*e) T = l) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro T hT heq
      apply hl
      rw [← heq]
      exact gaps_pos (Nat.mul_pos hm he) (fun _ h => compCuts_isCutSet he hc hE
        (mem_powerset.mp (mem_filter.mp hT).1 h))
    rw [zero _ hA,zero _ hB]

end
end SkewRibbonCuts.Runs
