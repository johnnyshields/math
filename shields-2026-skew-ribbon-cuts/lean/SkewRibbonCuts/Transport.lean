/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.TransportLabels
import SkewRibbonCuts.TransportHybrid

/-!
# Simultaneous transport of gap positions

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:transport` (the proof of
`thm:positions`(iii)).

Ribbons `P` and `Q` of equal inventories have the same number of coarsenings with each multiset of
labels (`SkewRibbonCuts.Hybrid.labels_count`, a counting induction on the label degree).  When `P`
and `Q` have the same number of coarsenings with each multiset of labels
(`SkewRibbonCuts.labels`), a bijection of the coarsenings matching the label multisets, and
for each coarsening a bijection of the occurrences matching the labels, is exactly the bijection of
`thm:positions`(iii) (`positions_bijection_of_labels`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `thm:positions`(iii) from the label counts: if for every multiset of labels `P` and `Q` have the
same number of coarsenings with that multiset, then there is a bijection of coarsenings with a
correspondence of the gap occurrences preserving the length and the class of the start. -/
theorem positions_bijection_of_labels {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P)
    (hQ : IsCutSet n Q)
    (hL : ∀ Λ : Multiset (ℕ × ℕ), (P.powerset.filter fun T => labels P Q n T = Λ).card =
      (Q.powerset.filter fun T => labels P Q n T = Λ).card) :
    ∃ f : {T // T ⊆ P} ≃ {T // T ⊆ Q}, ∀ T : {T // T ⊆ P},
      ∃ φ : {o : ℕ × ℕ // IsGap n T.1 o.1 o.2} ≃ {o : ℕ × ℕ // IsGap n (f T).1 o.1 o.2},
        ∀ o, (φ o).1.2 = o.1.2 ∧ finest P Q (n - o.1.2) o.1.1 (φ o).1.1 := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_card P.powerset Q.powerset (labels P Q n) (labels P Q n) hL
  let f : {T // T ⊆ P} ≃ {T // T ⊆ Q} :=
    (Equiv.subtypeEquivRight fun T => (mem_powerset (s := T) (t := P)).symm).trans
      (e.trans (Equiv.subtypeEquivRight fun T => (mem_powerset (s := T) (t := Q))))
  have hf : ∀ T : {T // T ⊆ P}, labels P Q n (f T).1 = labels P Q n T.1 := fun T => he _
  refine ⟨f, fun T => ?_⟩
  have hTc : IsCutSet n T.1 := fun x hx => hP (T.2 hx)
  have hfc : IsCutSet n (f T).1 := fun x hx => hQ ((f T).2 hx)
  have hlab := hf T
  -- fibers of the occurrence labels
  have hfib : ∀ c : ℕ × ℕ, ((occs n T.1).filter fun o => (o.2, labelRep P Q n o.2 o.1) = c).card =
      ((occs n (f T).1).filter fun o => (o.2, labelRep P Q n o.2 o.1) = c).card := by
    intro c
    have := congrArg (Multiset.count c) hlab
    simp only [labels, Multiset.count_map] at this
    simpa [Finset.card_def, Finset.filter_val, eq_comm] using this
  obtain ⟨e2, he2⟩ := exists_equiv_of_fiber_card (occs n T.1) (occs n (f T).1)
    (fun o => (o.2, labelRep P Q n o.2 o.1)) (fun o => (o.2, labelRep P Q n o.2 o.1)) hfib
  refine ⟨(Equiv.subtypeEquivRight fun o => (mem_occs hTc).symm).trans
    (e2.trans (Equiv.subtypeEquivRight fun o => mem_occs hfc)), fun o => ?_⟩
  have h := he2 ⟨o.1, (mem_occs hTc).2 o.2⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rw [h1] at h2
  exact finest_of_labelRep_eq h2.symm

/-- `thm:positions`(iii): for ribbons `P, Q` of weight `n > 0` with equal inventories, there is a
bijection of the coarsenings of `P` and `Q` with a correspondence of their gap occurrences
preserving the length `j` and the class of the start at `t = n - j`, for all occurrences
simultaneously. -/
theorem positions_bijection_of_inventories {n : ℕ} {P Q : Finset ℕ} (hn : 0 < n)
    (hP : IsCutSet n P) (hQ : IsCutSet n Q) (hG : G n P = G n Q) :
    ∃ f : {T // T ⊆ P} ≃ {T // T ⊆ Q}, ∀ T : {T // T ⊆ P},
      ∃ φ : {o : ℕ × ℕ // IsGap n T.1 o.1 o.2} ≃ {o : ℕ × ℕ // IsGap n (f T).1 o.1 o.2},
        ∀ o, (φ o).1.2 = o.1.2 ∧ finest P Q (n - o.1.2) o.1.1 (φ o).1.1 :=
  positions_bijection_of_labels hP hQ (Hybrid.labels_count hP hQ hG hn)

end SkewRibbonCuts
