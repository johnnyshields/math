/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Bridges.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Origin
import SkewRibbonAYB.PrivatePeriod
import SkewRibbonAYB.Excursions
import SkewRibbonAYB.Descent
import SkewRibbonAYB.CanonicalDefs

/-!
# Bridges between the sections

Formalizes `shields-2026-skew-ribbon-ayb.tex`, sections `sec:two-readings`,
`sec:excursions` and `sec:canonical` (the interfaces between `prop:private-period`,
`thm:common-inner` and `prop:paired-lists`).

`privatePeriodHyp` is the statement `PrivatePeriodHyp` of `sec:excursions`, proved from the matrix
identities (`aybIdentities`) and `prop:private-period` (`private_period`): equality of the
unsigned inventories `G N F = G N H` gives equality of the ribbon Schur functions by
`schur_eq_iff_G_eq`, and the two non-degeneracy hypotheses `H ≠ F`, `H ≠ F*` are exactly those of
`aybIdentities`.

`pairedListsStatement_of_commonInner` gives `Rib.PairedListsStatement`, the cut-set form of
`prop:paired-lists`, from `paired_lists` on lists of parts and `thm:common-inner`.  A ribbon
(weight with cut set) is carried to and from compositions by `ofParts`, which commutes with `∘`
(`ofParts_compose`), with products (`ofParts_compProd`) and with reversal (`ofParts_reverse`).  The
substitution conjunct follows from the equivalence through `Rib.paired_psi_G` (the substitution
laws of `prop:substitution`).
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-! ### From the matrix identities to the private-period hypothesis -/

/-- `PrivatePeriodHyp`: the output of `prop:private-period` for equal, non-rotation ribbons, from
the identities `aybIdentities` produced by the matrix computation. -/
theorem privatePeriodHyp : PrivatePeriodHyp := by
  intro N F H hN hF hH hG hne hrev
  have h : ribbon N F = ribbon N H := (schur_eq_iff_G_eq hN hF hH).mpr hG
  exact private_period hN hH (aybIdentities hN hF hH h hne hrev)

/-! ### From factor-paired lists of parts to factor-paired ribbons -/

/-- The ribbon (weight with cut set) of a list of parts. -/
noncomputable def ofParts (l : List ℕ) : Rib := ⟨l.sum, partsCuts l⟩

lemma ofParts_valid {l : List ℕ} (hl : IsParts l) (h0 : l ≠ []) : (ofParts l).Valid :=
  ⟨sum_pos_of_ne_nil hl h0, partsCuts_isCutSet hl⟩

lemma ofParts_reverse {l : List ℕ} (hl : IsParts l) : ofParts l.reverse = (ofParts l).rev := by
  unfold ofParts
  refine Rib.ext (by simp [Rib.rev]) ?_
  exact partsCuts_reverse hl

lemma ofParts_compose {α ε : List ℕ} (hα : IsParts α) (hε : ε ≠ []) :
    ofParts (compose α ε) = Rib.comp (ofParts α) (ofParts ε) := by
  unfold ofParts Rib.comp
  refine Rib.ext (by simpa using sum_compose α ε) ?_
  exact partsCuts_compose hα hε

lemma ofParts_one : ofParts [1] = Rib.unit := by
  simp [ofParts, Rib.unit, partsCuts]

lemma ofParts_compProd {αs : List (List ℕ)} (h : IsFactorList αs) :
    ofParts (compProd αs) = Rib.prod (αs.map ofParts) :=
  match αs, h with
  | [], _ => by simp [compProd, Rib.prod, ofParts_one]
  | α :: αs, h => by
    obtain ⟨hα, hαs⟩ := isFactorList_cons.mp h
    obtain ⟨_, hne⟩ := isParts_compProd' hαs
    rw [compProd, ofParts_compose hα.1 hne, ofParts_compProd hαs, List.map_cons, Rib.prod]

/-- Reading a list of parts as a ribbon and back. -/
lemma partsCuts_ofParts_valid_iff {f : Rib} (hf : f.Valid) :
    ∃ l : List ℕ, IsParts l ∧ l ≠ [] ∧ ofParts l = f := by
  obtain ⟨l, hl, hs, hc⟩ := exists_parts_of_isCutSet f.w f.c hf.2
  refine ⟨l, hl, ?_, Rib.ext hs hc⟩
  rintro rfl
  have := hf.1
  simp at hs
  omega

/-- Factor-paired lists of parts give lists of ribbons with equal or reversed factors. -/
lemma forall₂_ofParts {αs βs : List (List ℕ)} (hα : IsFactorList αs)
    (h : List.Forall₂ (fun a b => b = a ∨ b = a.reverse) αs βs) :
    List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) (αs.map ofParts) (βs.map ofParts) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b as bs hab _ ih =>
    obtain ⟨ha, has⟩ := isFactorList_cons.mp hα
    refine List.Forall₂.cons ?_ (ih has)
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (ofParts_reverse ha.1)

/-! ### Equal or reversed factors give equal inventories and substitution maps -/

lemma Rib.rel_valid {L L' : List Rib} (hL : ∀ x ∈ L, x.Valid)
    (h : List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L') {x : Rib} (hx : x ∈ L') :
    x.Valid := by
  induction h with
  | nil => simp at hx
  | @cons a b as bs hab _ ih =>
    rcases List.mem_cons.mp hx with h | hx
    · rw [h]
      rcases hab with hab | hab
      · rw [hab]; exact hL a (by simp)
      · rw [hab]; exact (hL a (by simp)).rev
    · exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hx

lemma Rib.G_comp {x y : Rib} (hx : x.Valid) (hy : y.Valid) :
    G (Rib.comp x y).w (Rib.comp x y).c = Psi y.w y.c (G x.w x.c) :=
  (Psi_G y.w y.c hy.1 hy.2 x.w x.c hx.2).symm

lemma Rib.Psi_comp {x y : Rib} (hx : x.Valid) (hy : y.Valid) :
    Psi (Rib.comp x y).w (Rib.comp x y).c = (Psi y.w y.c).comp (Psi x.w x.c) :=
  Psi_compCuts hy.1 hx.2 hy.2

/-- `prop:substitution`: products of factors equal or reversed have equal weight, equal inventories
and equal substitution maps. -/
lemma Rib.paired_psi_G {L L' : List Rib} (hL : ∀ x ∈ L, x.Valid)
    (h : List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L') :
    (Rib.prod L').w = (Rib.prod L).w ∧
    G (Rib.prod L').w (Rib.prod L').c = G (Rib.prod L).w (Rib.prod L).c ∧
      Psi (Rib.prod L').w (Rib.prod L').c = Psi (Rib.prod L).w (Rib.prod L).c := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons a b as bs hab hrel ih =>
    have hLa : a.Valid := hL a (by simp)
    have hLs : ∀ x ∈ as, x.Valid := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hLs' : ∀ x ∈ bs, x.Valid := fun _ hx => Rib.rel_valid hLs hrel hx
    obtain ⟨ihW, ihG, ihP⟩ := ih hLs
    have hPv : (Rib.prod as).Valid := Rib.prod_valid hLs
    have hPv' : (Rib.prod bs).Valid := Rib.prod_valid hLs'
    have hbv : b.Valid := by
      rcases hab with rfl | rfl
      · exact hLa
      · exact hLa.rev
    have hbw : b.w = a.w := by
      rcases hab with rfl | rfl
      · rfl
      · rfl
    have hGab : G b.w b.c = G a.w a.c ∧ Psi b.w b.c = Psi a.w a.c := by
      rcases hab with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨G_revCuts _ _ hLa.2, Psi_revCuts hLa.2⟩
    simp only [Rib.prod]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Rib.comp_w, hbw, ihW]
    · rw [Rib.G_comp hbv hPv', Rib.G_comp hLa hPv, ihP, hGab.1]
    · rw [Rib.Psi_comp hbv hPv', Rib.Psi_comp hLa hPv, ihP, hGab.2]

/-! ### The statement `Rib.PairedListsStatement` -/

/-- `prop:paired-lists` in cut-set form, from `paired_lists` on lists of parts, given
`thm:common-inner` (`CommonInnerStatement`). -/
theorem pairedListsStatement_of_commonInner (hc : CommonInnerStatement) :
    Rib.PairedListsStatement := by
  intro f g hf hg hw
  have key : G f.w f.c = G g.w g.c → ∃ L L' : List Rib, (∀ x ∈ L, x.Valid) ∧
      Rib.prod L = f ∧ Rib.prod L' = g ∧
        List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L' := by
    intro hG
    obtain ⟨β, hβ, hβ0, hβf⟩ := partsCuts_ofParts_valid_iff hf
    obtain ⟨γ, hγ, hγ0, hγg⟩ := partsCuts_ofParts_valid_iff hg
    subst hβf
    subst hγg
    obtain ⟨αs, βs, hα, hβe, hγe, hrel⟩ :=
      ((paired_lists hc hβ hγ hβ0 hγ0).1).mp hG
    refine ⟨αs.map ofParts, βs.map ofParts, ?_, ?_, ?_, forall₂_ofParts hα hrel⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact ofParts_valid (hα a ha).1 (hα a ha).2
    · rw [← ofParts_compProd hα, ← hβe]
    · rw [← ofParts_compProd (isFactorList_of_rel hα hrel), ← hγe]
  refine ⟨⟨key, ?_⟩, ?_⟩
  · rintro ⟨L, L', hL, rfl, rfl, hrel⟩
    exact (Rib.paired_psi_G hL hrel).2.1.symm
  · intro hG
    obtain ⟨L, L', hL, rfl, rfl, hrel⟩ := key hG
    exact (Rib.paired_psi_G hL hrel).2.2.symm

end SkewRibbonAYB
