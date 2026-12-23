/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Canonical.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.CanonicalChains

/-!
# Canonical lists and class size

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:canonical`
(`thm:canonical-list`, `thm:main`, `cor:near-power-class`).

`canonical_list` is `thm:canonical-list`: existence is `Rib.exists_canonical` and uniqueness is
`Rib.canonical_unique`, from the normalization invariance of `CanonicalChains`.  `main_iff`,
`main_card` and `near_power_class` take `Rib.PairedListsStatement` (`prop:paired-lists`) as a
hypothesis; of that proposition they use only the equivalence between equality of the inventories
`G` and the existence of ordered presentations with factors equal or reversed, in the form
`(G f = G g ↔ ∃ L L', prod L = f ∧ prod L' = g ∧ L ~ L')`.  Beyond it, the proofs use
`Rib.normalize_rel` (the normalization of the paired lists), `Rib.canonical_unique`, and the
count of independent reversals.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

namespace Rib

/-- `thm:canonical-list`, uniqueness: two canonical lists with the same product are equal. -/
theorem canonical_unique {L L' : List Rib} (hL : IsCanonicalList L) (hL' : IsCanonicalList L')
    (h : prod L = prod L') : L = L' :=
  calc L = normalize L := (normalize_eq_self hL).symm
    _ = normalize L' := normalize_eq_of_prod_eq hL.1 hL'.1 h
    _ = L' := normalize_eq_self hL'

/-! ### Independent reversals of a list of factors -/

lemma forall₂_rel_w {L L' : List Rib} (h : List.Forall₂ Rel L L') : (prod L).w = (prod L').w := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [prod, comp_w, hab.w, ih]

lemma prod_map_rev {M : List Rib} (hM : ∀ x ∈ M, x.Valid) : prod (M.map rev) = rev (prod M) := by
  induction M with
  | nil => simp [prod, unit, rev, revCuts]
  | cons x M ih =>
    have hx := hM x (by simp)
    have hM' : ∀ y ∈ M, y.Valid := fun y hy => hM y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, prod]
    rw [ih hM', rev_comp hx (prod_valid hM')]

lemma IsNA.map_rev {M : List Rib} (hM : IsNA M) : IsNA (M.map rev) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2, h3⟩ := hM x hx
  refine ⟨h1.rev, ?_, isAtomic_rev h1 h3⟩
  unfold IsUnit at *
  rwa [rev_w]

lemma forall₂_rel_map_rev (M : List Rib) : List.Forall₂ Rel M (M.map rev) := by
  induction M with
  | nil => exact List.Forall₂.nil
  | cons x M ih => exact List.Forall₂.cons (Rel.rev x) ih

/-- Paired lists of ribbons, with units and non-atomic factors, refine to paired lists of nonunit
atomic factors with the same products. -/
lemma exists_NA_rel {L L' : List Rib} (h : List.Forall₂ Rel L L') (hv : ∀ x ∈ L, x.Valid) :
    ∃ M M' : List Rib, IsNA M ∧ IsNA M' ∧ List.Forall₂ Rel M M' ∧ prod M = prod L ∧
      prod M' = prod L' := by
  induction h with
  | nil => exact ⟨[], [], IsNA.nil, IsNA.nil, List.Forall₂.nil, rfl, rfl⟩
  | cons hab hrest ih =>
    rename_i a b A B
    obtain ⟨M₁, M₁', h1, h1', h12, p1, p1'⟩ :=
      ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have ha := hv a (by simp)
    obtain ⟨Ma, hMa, hpa⟩ := exists_NA a.w a ha rfl
    have hMav : ∀ x ∈ Ma, x.Valid := fun x hx => (hMa x hx).1
    have hMb : ∃ Mb, IsNA Mb ∧ prod Mb = b ∧ List.Forall₂ Rel Ma Mb := by
      rcases hab with rfl | rfl
      · exact ⟨Ma, hMa, hpa, List.forall₂_same.mpr fun x _ => Rel.refl x⟩
      · exact ⟨Ma.map rev, hMa.map_rev, by rw [prod_map_rev hMav, hpa], forall₂_rel_map_rev _⟩
    obtain ⟨Mb, hMb1, hpb, hrel⟩ := hMb
    refine ⟨Ma ++ M₁, Mb ++ M₁', hMa.append h1, hMb1.append h1', List.rel_append hrel h12, ?_, ?_⟩
    · change prod (Ma ++ M₁) = comp a (prod A)
      rw [prod_append, hpa, p1]
    · change prod (Mb ++ M₁') = comp b (prod B)
      rw [prod_append, hpb, p1']

/-- Independent reversal of factors keeps a list canonical. -/
lemma isCanonical_of_rel {L L' : List Rib} (hL : IsCanonicalList L) (h : List.Forall₂ Rel L L') :
    IsCanonicalList L' := by
  induction h with
  | nil => exact IsCanonicalList.nil
  | cons hab hrest ih =>
    rename_i a b A B
    have ha := hL.1.head
    have hb : b.Valid ∧ ¬ b.IsUnit ∧ b.IsAtomic := by
      refine ⟨hab.valid ha.1, by rw [hab.isUnit_iff]; exact ha.2.1, ?_⟩
      rcases hab with rfl | rfl
      · exact ha.2.2
      · exact isAtomic_rev ha.1 ha.2.2
    have hA := ih hL.tail
    cases hrest with
    | nil => exact IsCanonicalList.singleton hb
    | cons hk hrest' =>
      rename_i a₂ b₂ A₂ B₂
      have hk2 := hL.1.tail.head
      refine IsCanonicalList.cons hb hA ?_
      intro hT
      exact isChain_head_not_trivial hL
        ((trivialPair_rel ha.1 hk2.1 ha.2.1 hk2.2.1 hab hk).mp hT)

/-- The lists obtained from `L` by independently reversing factors. -/
def relLists : List Rib → Finset (List Rib)
  | [] => {[]}
  | a :: L => (({a, rev a} : Finset Rib) ×ˢ relLists L).image fun p => p.1 :: p.2

lemma mem_relLists {L L' : List Rib} : L' ∈ relLists L ↔ List.Forall₂ Rel L L' :=
  match L, L' with
  | [], L' => by
    simp only [relLists, Finset.mem_singleton]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | a :: L, L' => by
    simp only [relLists, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨b, B⟩, ⟨hb, hB⟩, rfl⟩
      exact List.Forall₂.cons hb (mem_relLists.mp hB)
    · intro h
      cases h with
      | cons hab hrest => exact ⟨(_, _), ⟨hab, mem_relLists.mpr hrest⟩, rfl⟩

lemma card_relLists (L : List Rib) :
    (relLists L).card = 2 ^ (L.countP fun a => decide (rev a ≠ a)) :=
  match L with
  | [] => by simp [relLists]
  | a :: L => by
    rw [relLists, Finset.card_image_of_injective _ (fun p q h => by
        obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp h
        exact Prod.ext h1 h2), Finset.card_product, card_relLists L, List.countP_cons]
    by_cases h : rev a = a
    · simp [h]
    · have h' : a ≠ rev a := fun e => h e.symm
      simp [h, Finset.card_pair h', pow_succ, mul_comm]

/-! ### The Schur class -/

lemma mem_schurClass {f g : Rib} :
    g ∈ f.schurClass ↔ g.w = f.w ∧ g.c ⊆ Finset.Ioo 0 f.w ∧ G f.w g.c = G f.w f.c := by
  constructor
  · intro h
    simp only [schurClass, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at h
    obtain ⟨S, ⟨hS, hG⟩, rfl⟩ := h
    exact ⟨rfl, hS, hG⟩
  · rintro ⟨hw, hS, hG⟩
    simp only [schurClass, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨g.c, ⟨hS, hG⟩, Rib.ext hw.symm rfl⟩

lemma schurClass_valid {f g : Rib} (hf : f.Valid) (h : g ∈ f.schurClass) : g.Valid := by
  obtain ⟨hw, hS, -⟩ := mem_schurClass.mp h
  refine ⟨by rw [hw]; exact hf.1, ?_⟩
  change g.c ⊆ Finset.Ioo 0 g.w
  rw [hw]; exact hS

/-- Prepending a row to a canonical list does not change the number of factors that differ from
their reversals. -/
lemma countP_consNorm_row {ρ : Rib} {L : List Rib} (hρ : ρ.Valid ∧ ¬ρ.IsUnit ∧ ρ.IsAtomic)
    (hρr : ρ.IsRow) (hL : IsNA L) :
    (consNorm ρ L).countP (fun a => decide (rev a ≠ a)) =
      L.countP (fun a => decide (rev a ≠ a)) := by
  have hρf : ρ.IsFlat false := isRow_iff.mp hρr
  have hρrev : rev ρ = ρ := isFlat_rev hρf
  cases L with
  | nil => simp [consNorm, hρrev]
  | cons k K =>
    have hk := hL.head
    by_cases hT : TrivialPair ρ k
    · obtain ⟨b, h1, h2⟩ := (trivialPair_iff hρ.2.1 hk.2.1).mp hT
      have hkrev : rev k = k := isFlat_rev h2
      have hc : rev (comp ρ k) = comp ρ k :=
        isFlat_rev (isFlat_comp hρ.1 hk.1 h1 h2)
      simp [consNorm, hT, hc, hkrev]
    · simp [consNorm, hT, hρrev]

/-- A row of weight at least two is a nonunit atomic ribbon. -/
lemma row_NA {m : ℕ} (hm : 2 ≤ m) : (row m).Valid ∧ ¬ (row m).IsUnit ∧ (row m).IsAtomic := by
  have hflat : (row m).IsFlat false := by simp [IsFlat, flatCuts, row]
  refine ⟨⟨show 0 < m by omega, ?_⟩, show ¬ (m = 1) by omega, isAtomic_flat hflat⟩
  change (row m).c ⊆ Finset.Ioo 0 (row m).w
  simp [row]

end Rib

/-- `thm:canonical-list`: every ribbon up to translation has exactly one canonical list of
factors.  Existence is `Rib.exists_canonical`; uniqueness is `Rib.canonical_unique`
(all saturated chains of inner weights give one normalized list, together with the fact that a
canonical list is fixed by normalization). -/
theorem canonical_list {s : Rib} (hs : s.Valid) :
    ∃! L : List Rib, Rib.IsCanonicalList L ∧ Rib.prod L = s := by
  obtain ⟨L, hL, hp⟩ := Rib.exists_canonical hs
  exact ⟨L, ⟨hL, hp⟩, fun L' ⟨hL', hp'⟩ => Rib.canonical_unique hL' hL (hp'.trans hp.symm)⟩

/-- `thm:main`, first assertion, from `Rib.PairedListsStatement` (`prop:paired-lists`): equal
inventories iff canonical lists have the same length and corresponding factors equal or reversed.
The hypothesis `hpaired` is used in both directions through its equivalence
`G f = G g ↔ ∃ L L', prod L = f ∧ prod L' = g ∧ L ~ L'`; the forward direction also normalizes the
paired lists (`Rib.exists_NA_rel`, `Rib.normalize_rel`) and identifies the result with `L`, `L'`
by `Rib.canonical_unique`. -/
theorem main_iff (hpaired : Rib.PairedListsStatement) {f g : Rib} (hf : f.Valid) (hg : g.Valid)
    (hw : f.w = g.w) {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    G f.w f.c = G g.w g.c ↔ List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L' := by
  constructor
  · intro hG
    obtain ⟨L₁, L₂, hv, hp1, hp2, hF⟩ := ((hpaired f g hf hg hw).1).mp hG
    have hF' : List.Forall₂ Rib.Rel L₁ L₂ := hF
    obtain ⟨M, M', hM, hM', hMM', hpM, hpM'⟩ := Rib.exists_NA_rel hF' hv
    have hrel := Rib.normalize_rel hM hMM'
    obtain ⟨hc1, hq1⟩ := Rib.normalize_spec hM
    obtain ⟨hc2, hq2⟩ := Rib.normalize_spec hM'
    have e1 : Rib.normalize M = L :=
      Rib.canonical_unique hc1 hL (by rw [hq1, hpM, hp1, hfL])
    have e2 : Rib.normalize M' = L' :=
      Rib.canonical_unique hc2 hL' (by rw [hq2, hpM', hp2, hgL])
    rw [e1, e2] at hrel
    exact hrel
  · intro hrel
    exact ((hpaired f g hf hg hw).1).mpr ⟨L, L', fun x hx => (hL.1 x hx).1, hfL, hgL, hrel⟩

/-- `thm:main`, class size: the class of a ribbon whose canonical list has `r` factors different
from their reversals has exactly `2 ^ r` members up to translation.  The class is the image under
`Rib.prod` of the lists obtained by independent reversals of the factors (`main_iff`), and `prod`
is injective on canonical lists (`canonical_list`). -/
theorem main_card (hpaired : Rib.PairedListsStatement) {f : Rib} (hf : f.Valid) {L : List Rib}
    (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f) :
    f.schurClass.card = 2 ^ (L.countP fun a => decide (Rib.rev a ≠ a)) := by
  have himg : f.schurClass = (Rib.relLists L).image Rib.prod := by
    ext g
    rw [Rib.mem_schurClass, Finset.mem_image]
    constructor
    · rintro ⟨hw, hS, hG⟩
      have hgv : g.Valid := ⟨by rw [hw]; exact hf.1, by
        change g.c ⊆ Finset.Ioo 0 g.w
        rw [hw]; exact hS⟩
      obtain ⟨Lg, hLg, hpg⟩ := Rib.exists_canonical hgv
      have hiff := main_iff hpaired hf hgv hw.symm hL hfL hLg hpg
      have hG' : G f.w f.c = G g.w g.c := by rw [hw]; exact hG.symm
      exact ⟨Lg, Rib.mem_relLists.mpr (hiff.mp hG'), hpg⟩
    · rintro ⟨L', hL', rfl⟩
      have hrel := Rib.mem_relLists.mp hL'
      have hL'c := Rib.isCanonical_of_rel hL hrel
      have hv' : (Rib.prod L').Valid := Rib.prod_valid_of_isNA hL'c.1
      have hw : (Rib.prod L').w = f.w := by
        rw [← hfL]; exact (Rib.forall₂_rel_w hrel).symm
      have hiff := main_iff hpaired hf hv' hw.symm hL hfL hL'c rfl
      refine ⟨hw, ?_, ?_⟩
      · have := hv'.2
        unfold IsCutSet at this
        rw [hw] at this
        exact this
      · have := hiff.mpr hrel
        rw [hw] at this
        exact this.symm
  rw [himg, Finset.card_image_of_injOn, Rib.card_relLists]
  intro L₁ h₁ L₂ h₂ h
  exact Rib.canonical_unique (Rib.isCanonical_of_rel hL (Rib.mem_relLists.mp h₁))
    (Rib.isCanonical_of_rel hL (Rib.mem_relLists.mp h₂)) h

/-- `cor:near-power-class`: `γ ↦ γ^{⊙m}` is a bijection from the ribbon Schur class of `β` to that
of `β^{⊙m}`, `β^{⊙m} = (m) ∘ β`. -/
theorem near_power_class (hpaired : Rib.PairedListsStatement) {β : Rib} (hβ : β.Valid) {m : ℕ}
    (hm : 1 ≤ m) :
    Set.BijOn (fun γ : Rib => Rib.comp (Rib.row m) γ) (β.schurClass : Set Rib)
      ((Rib.comp (Rib.row m) β).schurClass : Set Rib) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have h1 : ∀ γ : Rib, Rib.comp (Rib.row 1) γ = γ := Rib.comp_unit_left
    simp only [h1]
    exact Set.bijOn_id _
  · have hρ := Rib.row_NA hm2
    have hρrow : (Rib.row m).IsRow := rfl
    obtain ⟨L₀, hL₀, hp₀⟩ := Rib.exists_canonical hβ
    have hN₀ : Rib.IsCanonicalList (Rib.consNorm (Rib.row m) L₀) :=
      Rib.consNorm_canonical hρ hL₀
    have hp₀' : Rib.prod (Rib.consNorm (Rib.row m) L₀) = Rib.comp (Rib.row m) β := by
      rw [Rib.prod_consNorm, hp₀]
    have hρβ : (Rib.comp (Rib.row m) β).Valid := hρ.1.comp hβ
    have hcardA := main_card hpaired hβ hL₀ hp₀
    have hcardB := main_card hpaired hρβ hN₀ hp₀'
    have hcnt := Rib.countP_consNorm_row hρ hρrow hL₀.1
    have hmaps : ∀ γ ∈ β.schurClass,
        Rib.comp (Rib.row m) γ ∈ (Rib.comp (Rib.row m) β).schurClass := by
      intro γ hγ
      have hγv := Rib.schurClass_valid hβ hγ
      obtain ⟨hw, -, hG⟩ := Rib.mem_schurClass.mp hγ
      obtain ⟨Lγ, hLγ, hpγ⟩ := Rib.exists_canonical hγv
      have hiff := main_iff hpaired hβ hγv hw.symm hL₀ hp₀ hLγ hpγ
      have hG' : G β.w β.c = G γ.w γ.c := by rw [hw]; exact hG.symm
      have hrel : List.Forall₂ Rib.Rel L₀ Lγ := hiff.mp hG'
      have hrel' := Rib.consNorm_rel hρ (Rib.Rel.refl _) hL₀ hrel
      have hcγ := Rib.consNorm_canonical hρ hLγ
      have hpγ' : Rib.prod (Rib.consNorm (Rib.row m) Lγ) = Rib.comp (Rib.row m) γ := by
        rw [Rib.prod_consNorm, hpγ]
      have hγv' : (Rib.comp (Rib.row m) γ).Valid := hρ.1.comp hγv
      have hw' : (Rib.comp (Rib.row m) β).w = (Rib.comp (Rib.row m) γ).w := by
        rw [Rib.comp_w, Rib.comp_w, hw]
      have hiff' := main_iff hpaired hρβ hγv' hw' hN₀ hp₀' hcγ hpγ'
      refine Rib.mem_schurClass.mpr ⟨hw'.symm, ?_, ?_⟩
      · have := hγv'.2
        unfold IsCutSet at this
        rw [← hw']  at this
        exact this
      · have := hiff'.mpr hrel'
        rw [← hw'] at this
        exact this.symm
    have hinj : Set.InjOn (fun γ : Rib => Rib.comp (Rib.row m) γ) (β.schurClass : Set Rib) := by
      intro γ hγ γ' hγ' h
      have hγv := Rib.schurClass_valid hβ hγ
      have hγv' := Rib.schurClass_valid hβ hγ'
      have hw : γ.w = γ'.w :=
        ((Rib.mem_schurClass.mp hγ).1).trans ((Rib.mem_schurClass.mp hγ').1).symm
      exact (Rib.comp_cancel hρ.1 hγv hρ.1 hγv' hw h).2
    have himg : β.schurClass.image (fun γ : Rib => Rib.comp (Rib.row m) γ) =
        (Rib.comp (Rib.row m) β).schurClass := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro g hg
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hg
        exact hmaps γ hγ
      · rw [Finset.card_image_of_injOn hinj, hcardA, hcardB, hcnt]
    refine ⟨fun γ hγ => hmaps γ hγ, hinj, fun g hg => ?_⟩
    have : g ∈ β.schurClass.image (fun γ : Rib => Rib.comp (Rib.row m) γ) := by
      rw [himg]; exact hg
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp this
    exact ⟨γ, hγ, rfl⟩

end SkewRibbonAYB
