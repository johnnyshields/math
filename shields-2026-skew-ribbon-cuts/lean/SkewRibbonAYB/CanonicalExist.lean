/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/CanonicalExist.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.CanonicalDefs

/-!
# Canonical lists: existence by normalization

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:canonical`
(`thm:canonical-list`, existence; the normalization step of `thm:main`).

Every ribbon is a product of nonunit factors admitting only trivial factorizations
(`exists_NA`).  `consNorm a K` prepends a factor to a canonical list, merging with the first factor
if the two compose trivially (two rows or two columns); `normalize` merges maximal runs.  The
merged factor is again a row or a column, and `consNorm` commutes with reversal of individual
factors (`consNorm_rel`).  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

namespace Rib

/-- Factors related by independent reversal: `b` equals `a` or its reversal. -/
def Rel (a b : Rib) : Prop := b = a ∨ b = rev a

lemma IsNA.nil : IsNA [] := by
  intro f hf; simp at hf

lemma IsNA.cons {f : Rib} {L : List Rib} (hf : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic) (hL : IsNA L) :
    IsNA (f :: L) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact hL g hg

lemma IsNA.head {f : Rib} {L : List Rib} (h : IsNA (f :: L)) :
    f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic := h f (by simp)

lemma IsNA.tail {f : Rib} {L : List Rib} (h : IsNA (f :: L)) : IsNA L :=
  fun g hg => h g (List.mem_cons_of_mem _ hg)

lemma IsNA.append {L L' : List Rib} (h : IsNA L) (h' : IsNA L') : IsNA (L ++ L') := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

lemma IsCanonicalList.nil : IsCanonicalList [] := ⟨IsNA.nil, List.isChain_nil⟩

lemma IsCanonicalList.tail {f : Rib} {L : List Rib} (h : IsCanonicalList (f :: L)) :
    IsCanonicalList L :=
  ⟨h.1.tail, h.2.tail⟩

lemma IsCanonicalList.singleton {f : Rib} (h : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic) :
    IsCanonicalList [f] :=
  ⟨IsNA.cons h IsNA.nil, List.isChain_singleton _⟩

lemma IsCanonicalList.cons {f k : Rib} {K : List Rib} (hf : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic)
    (hK : IsCanonicalList (k :: K)) (h : ¬ TrivialPair f k) : IsCanonicalList (f :: k :: K) :=
  ⟨IsNA.cons hf hK.1, List.isChain_cons_cons.mpr ⟨h, hK.2⟩⟩

lemma isChain_head_not_trivial {k k2 : Rib} {K : List Rib}
    (h : IsCanonicalList (k :: k2 :: K)) : ¬ TrivialPair k k2 :=
  (List.isChain_cons_cons.mp h.2).1

lemma Rel.w {a b : Rib} (h : Rel a b) : b.w = a.w := by
  rcases h with rfl | rfl <;> rfl

lemma Rel.isFlat_iff {a b : Rib} (ha : a.Valid) (h : Rel a b) {c : Bool} :
    b.IsFlat c ↔ a.IsFlat c := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact isFlat_rev_iff ha

lemma Rel.valid {a b : Rib} (ha : a.Valid) (h : Rel a b) : b.Valid := by
  rcases h with rfl | rfl
  · exact ha
  · exact ha.rev

lemma Rel.refl (a : Rib) : Rel a a := Or.inl rfl

lemma Rel.rev (a : Rib) : Rel a (rev a) := Or.inr rfl

lemma Rel.isUnit_iff {a b : Rib} (h : Rel a b) : b.IsUnit ↔ a.IsUnit := by
  unfold IsUnit; rw [h.w]

/-- A ribbon of a given flat type is determined by its weight. -/
lemma isFlat_ext {f g : Rib} {b : Bool} (hf : f.IsFlat b) (hg : g.IsFlat b) (hw : f.w = g.w) :
    f = g := by
  refine Rib.ext hw ?_
  rw [hf, hg, hw]

lemma trivialPair_rel {a a' k k' : Rib} (ha : a.Valid) (hk : k.Valid) (ha1 : ¬ a.IsUnit)
    (hk1 : ¬ k.IsUnit) (hr : Rel a a') (hr' : Rel k k') :
    TrivialPair a' k' ↔ TrivialPair a k := by
  rw [trivialPair_iff (by rwa [hr.isUnit_iff]) (by rwa [hr'.isUnit_iff]),
    trivialPair_iff ha1 hk1]
  simp only [hr.isFlat_iff ha, hr'.isFlat_iff hk]

lemma trivial_comp_flat {a k : Rib} (ha : a.Valid) (hk : k.Valid) (ha1 : ¬ a.IsUnit)
    (hk1 : ¬ k.IsUnit) (h : TrivialPair a k) :
    ∃ b, a.IsFlat b ∧ k.IsFlat b ∧ (comp a k).IsFlat b := by
  obtain ⟨b, h1, h2⟩ := (trivialPair_iff ha1 hk1).mp h
  exact ⟨b, h1, h2, isFlat_comp ha hk h1 h2⟩

open Classical in
/-- Prepending a factor to a list of factors, merging it with the first factor when the two
compose trivially. -/
noncomputable def consNorm (a : Rib) : List Rib → List Rib
  | [] => [a]
  | k :: K => if TrivialPair a k then comp a k :: K else a :: k :: K

/-- The normalization of a list: merge runs of rows and runs of columns. -/
noncomputable def normalize (L : List Rib) : List Rib := L.foldr consNorm []

lemma prod_consNorm (a : Rib) (K : List Rib) : prod (consNorm a K) = comp a (prod K) := by
  cases K with
  | nil => simp [consNorm, prod, comp_unit_right]
  | cons k K =>
    by_cases h : TrivialPair a k
    · simp [consNorm, h, prod, comp_assoc]
    · simp [consNorm, h, prod]

lemma consNorm_canonical {a : Rib} (ha : a.Valid ∧ ¬ a.IsUnit ∧ a.IsAtomic) {K : List Rib}
    (hK : IsCanonicalList K) : IsCanonicalList (consNorm a K) := by
  cases K with
  | nil => exact IsCanonicalList.singleton ha
  | cons k K =>
    have hk := hK.1.head
    by_cases h : TrivialPair a k
    · obtain ⟨b, h1, h2, h3⟩ := trivial_comp_flat ha.1 hk.1 ha.2.1 hk.2.1 h
      have hmv : (comp a k).Valid := ha.1.comp hk.1
      have hmu : ¬ (comp a k).IsUnit := by
        have := two_le_w ha.1 ha.2.1
        have := two_le_w hk.1 hk.2.1
        unfold IsUnit; rw [comp_w]
        nlinarith
      have hm : (comp a k).Valid ∧ ¬ (comp a k).IsUnit ∧ (comp a k).IsAtomic :=
        ⟨hmv, hmu, isAtomic_flat h3⟩
      simp only [consNorm, h, ite_true]
      cases K with
      | nil => exact IsCanonicalList.singleton hm
      | cons k2 K =>
        refine IsCanonicalList.cons hm hK.tail ?_
        intro htriv
        have hk2 := hK.tail.1.head
        obtain ⟨b', g1, g2⟩ := (trivialPair_iff hmu hk2.2.1).mp htriv
        have hbb : b' = b := isFlat_unique (by
          have := two_le_w hmv hmu; exact this) g1 h3
        subst hbb
        exact isChain_head_not_trivial hK
          ((trivialPair_iff hk.2.1 hk2.2.1).mpr ⟨b', h2, g2⟩)
    · simp only [consNorm, h, ite_false]
      exact IsCanonicalList.cons ha hK h

lemma normalize_cons (a : Rib) (L : List Rib) : normalize (a :: L) = consNorm a (normalize L) :=
  rfl

lemma normalize_spec {L : List Rib} (hL : IsNA L) :
    IsCanonicalList (normalize L) ∧ prod (normalize L) = prod L := by
  induction L with
  | nil => exact ⟨IsCanonicalList.nil, rfl⟩
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih hL.tail
    rw [normalize_cons]
    exact ⟨consNorm_canonical hL.head h1, by rw [prod_consNorm, h2]; rfl⟩

/-- `consNorm` commutes with independent reversal of factors. -/
lemma consNorm_rel {a a' : Rib} (ha : a.Valid ∧ ¬ a.IsUnit ∧ a.IsAtomic) (hr : Rel a a')
    {K K' : List Rib} (hK : IsCanonicalList K) (hKK : List.Forall₂ Rel K K') :
    List.Forall₂ Rel (consNorm a K) (consNorm a' K') := by
  cases hKK with
  | nil => exact List.Forall₂.cons hr List.Forall₂.nil
  | cons hk hKK' =>
    rename_i k k' K1 K1'
    have hkn := hK.1.head
    by_cases h : TrivialPair a k
    · have h' : TrivialPair a' k' :=
        (trivialPair_rel ha.1 hkn.1 ha.2.1 hkn.2.1 hr hk).mpr h
      obtain ⟨b, h1, h2, h3⟩ := trivial_comp_flat ha.1 hkn.1 ha.2.1 hkn.2.1 h
      obtain ⟨b', h1', h2', h3'⟩ := trivial_comp_flat (hr.valid ha.1) (hk.valid hkn.1)
        (by rw [hr.isUnit_iff]; exact ha.2.1) (by rw [hk.isUnit_iff]; exact hkn.2.1) h'
      have hbb : b' = b := by
        refine isFlat_unique ?_ h1' ((hr.isFlat_iff ha.1).mpr h1)
        rw [hr.w]; exact two_le_w ha.1 ha.2.1
      subst hbb
      have heq : comp a' k' = comp a k :=
        isFlat_ext h3' h3 (by rw [comp_w, comp_w, hr.w, hk.w])
      simp only [consNorm, h, h', ite_true]
      exact List.Forall₂.cons (Or.inl heq) hKK'
    · have h' : ¬ TrivialPair a' k' := fun h2 =>
        h ((trivialPair_rel ha.1 hkn.1 ha.2.1 hkn.2.1 hr hk).mp h2)
      simp only [consNorm, h, h', ite_false]
      exact List.Forall₂.cons hr (List.Forall₂.cons hk hKK')

lemma normalize_rel {M M' : List Rib} (hM : IsNA M) (h : List.Forall₂ Rel M M') :
    List.Forall₂ Rel (normalize M) (normalize M') := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab hrest ih =>
    rename_i a b A B
    rw [normalize_cons, normalize_cons]
    exact consNorm_rel hM.head hab (normalize_spec hM.tail).1 (ih hM.tail)

/-- Every ribbon is a product of nonunit factors admitting only trivial factorizations. -/
lemma exists_NA (n : ℕ) (s : Rib) (hs : s.Valid) (hn : s.w = n) :
    ∃ L, IsNA L ∧ prod L = s := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hu : s.IsUnit
    · exact ⟨[], IsNA.nil, (valid_w_eq_one hs hu).symm⟩
    by_cases hat : s.IsAtomic
    · exact ⟨[s], IsNA.cons ⟨hs, hu, hat⟩ IsNA.nil, by simp [prod, comp_unit_right]⟩
    · unfold IsAtomic at hat
      push Not at hat
      obtain ⟨f, g, ⟨hf, hg, hfg⟩, hnt⟩ := hat
      unfold TrivialPair at hnt
      push Not at hnt
      have hf2 := two_le_w hf hnt.1
      have hg2 := two_le_w hg hnt.2.1
      have hsw : s.w = f.w * g.w := by rw [← hfg]; rfl
      obtain ⟨L1, h1, p1⟩ := ih f.w (by nlinarith) f hf rfl
      obtain ⟨L2, h2, p2⟩ := ih g.w (by nlinarith) g hg rfl
      exact ⟨L1 ++ L2, h1.append h2, by rw [prod_append, p1, p2, hfg]⟩

/-- `thm:canonical-list`, existence: every ribbon has a canonical list of factors. -/
theorem exists_canonical {s : Rib} (hs : s.Valid) :
    ∃ L : List Rib, IsCanonicalList L ∧ prod L = s := by
  obtain ⟨L, h, p⟩ := exists_NA _ s hs rfl
  obtain ⟨h1, h2⟩ := normalize_spec h
  exact ⟨normalize L, h1, h2.trans p⟩

end Rib

end SkewRibbonAYB
