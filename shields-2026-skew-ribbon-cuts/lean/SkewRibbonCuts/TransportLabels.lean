/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Graph

/-!
# Labels of the gap occurrences

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:transport` (the proof of
`thm:positions`(iii)).

Each gap occurrence `(a, j)` of a coarsening `T` of weight `n` is labeled by `(j, r)`, with `r`
the least element of the class of `a` in `H_{n-j}` (`labelRep`); `labels P Q n T` is the multiset of
the labels of the occurrences.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- Two finite sets labeled by `f`, `g` with equally many elements of each label are in
bijection by a label-preserving map. -/
lemma exists_equiv_of_fiber_card {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ)
    (h : ∀ c, (s.filter fun a => f a = c).card = (t.filter fun b => g b = c).card) :
    ∃ e : s ≃ t, ∀ a, g (e a).1 = f a.1 := by
  have h1 : ∀ c, Fintype.card {a : s // f a.1 = c} = Fintype.card {b : t // g b.1 = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 : (univ.filter fun a : s => f a.1 = c).card = (s.filter fun a => f a = c).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext x
      simp [and_comm]
    have e2 : (univ.filter fun a : t => g a.1 = c).card = (t.filter fun a => g a = c).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext x
      simp [and_comm]
    rw [e1, e2, h c]
  let e1 : ∀ c, {a : s // f a.1 = c} ≃ {b : t // g b.1 = c} :=
    fun c => Fintype.equivOfCardEq (h1 c)
  refine ⟨(Equiv.sigmaFiberEquiv (fun a : s => f a.1)).symm.trans
    (((Equiv.sigmaCongrRight e1)).trans (Equiv.sigmaFiberEquiv (fun b : t => g b.1))), fun a => ?_⟩
  simp [Equiv.sigmaFiberEquiv]
  exact ((e1 (f a.1)) ⟨a, rfl⟩).2
/-! ### Labeled occurrences -/

open Classical in
/-- The gap occurrences `(a, j)` of the coarsening `T` of weight `n`. -/
noncomputable def occs (n : ℕ) (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter fun o => IsGap n T o.1 o.2

/-- The representative of the class of the start `a` of a gap of length `j` at `t = n - j`. -/
noncomputable def labelRep (P Q : Finset ℕ) (n j a : ℕ) : ℕ :=
  sInf {b | finest P Q (n - j) a b}

/-- The labels `(j, representative of the class of the start at t = n - j)` of the gap occurrences
of the coarsening `T`, as a multiset. -/
noncomputable def labels (P Q : Finset ℕ) (n : ℕ) (T : Finset ℕ) : Multiset (ℕ × ℕ) :=
  (occs n T).val.map fun o => (o.2, labelRep P Q n o.2 o.1)

lemma mem_occs {n : ℕ} {T : Finset ℕ} (hT : IsCutSet n T) {o : ℕ × ℕ} :
    o ∈ occs n T ↔ IsGap n T o.1 o.2 := by
  classical
  unfold occs
  rw [mem_filter, mem_product, mem_range, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · obtain ⟨_, h1, _, _⟩ := h
    rcases h1 with h1 | h1
    · omega
    · have := (mem_Ioo.1 (hT h1)).2; omega
  · obtain ⟨h0, _, h2, _⟩ := h
    rcases h2 with h2 | h2
    · omega
    · have := (mem_Ioo.1 (hT h2)).2; omega

lemma finest_of_labelRep_eq {P Q : Finset ℕ} {n j a a' : ℕ}
    (h : labelRep P Q n j a = labelRep P Q n j a') : finest P Q (n - j) a a' := by
  have hne : ∀ x, ({b | finest P Q (n - j) x b} : Set ℕ).Nonempty :=
    fun x => ⟨x, Relation.ReflTransGen.refl⟩
  have h1 : finest P Q (n - j) a (labelRep P Q n j a) := Nat.sInf_mem (hne a)
  have h2 : finest P Q (n - j) a' (labelRep P Q n j a') := Nat.sInf_mem (hne a')
  rw [← h] at h2
  exact reach_trans h1 (reach_symm h2)

end SkewRibbonCuts
