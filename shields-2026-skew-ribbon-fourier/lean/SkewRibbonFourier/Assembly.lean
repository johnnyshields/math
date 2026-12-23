/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Assembly.lean
-- (statements unchanged; the common inner factor is supplied by the Fourier route of this paper)
import SkewRibbonFourier.Grid.Fourier
import SkewRibbonClock.PairedLists
import SkewRibbonAYB.Canonical
import SkewRibbonAYB.RibbonWeight

/-!
# Assembly of the main results

Formalizes `shields-2026-skew-ribbon-fourier.tex`, sections `sec:joins` and `sec:canonical`
(`thm:common-inner`, `prop:presentations`, `lem:canonical`, `thm:classification`).

`commonInner` is the common inner factor theorem (`thm:common-inner`) without its nonpalindromic
clauses, obtained from `Grid.common_inner_fourier_unconditional`; with it,
`pairedListsStatement_of_commonInner` gives the cut-set form of `prop:presentations`, and the
uniqueness of the canonical list and the class size of the descent modules give
`thm:classification`, both in the inventory form and in the Schur-function form.  No hypothesis
enters beyond the ribbons and their canonical lists.  Sorry-free.
-/

namespace SkewRibbonFourier

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset

namespace Assembly

/-- `thm:common-inner` without the nonpalindromic clauses: the factorization `F = δ ∘ ε`,
`H' = ζ ∘ ε` with `G_δ = G_ζ`. -/
theorem commonInner : CommonInnerStatement := by
  intro N F H hF hH hG hne hrev
  obtain ⟨H', hH', m, p, A, Z, E, hmp, hm3, hmN, hp3, hpN, hA, hZ, hE, hFe, hHe, hGAZ, -, -, -⟩ :=
    Grid.common_inner_fourier_unconditional N F H hF hH hG hne hrev
  exact ⟨H', hH', m, p, A, Z, E, hmp, hm3, hmN, hp3, hpN, hA, hZ, hE, hFe, hHe, hGAZ⟩

/-- `prop:presentations`, in cut-set form. -/
theorem paired_lists : Rib.PairedListsStatement :=
  pairedListsStatement_of_commonInner commonInner

/-- `thm:classification`, first assertion, in the inventory form: ribbons with canonical lists
`L, L'` have equal unsigned inventories if and only if `L, L'` have the same length and
corresponding factors equal or reversed. -/
theorem main_iff_inventory {f g : Rib} (hf : f.Valid) (hg : g.Valid) (hw : f.w = g.w)
    {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    G f.w f.c = G g.w g.c ↔ List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L' :=
  SkewRibbonAYB.main_iff paired_lists hf hg hw hL hfL hL' hgL

/-- `thm:classification`, second assertion, in the inventory form: the class of `f` has `2^r`
elements, `r` the number of factors of its canonical list that differ from their reversal. -/
theorem main_card_inventory {f : Rib} (hf : f.Valid) {L : List Rib}
    (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f) :
    f.schurClass.card = 2 ^ (L.countP fun a => decide (Rib.rev a ≠ a)) :=
  SkewRibbonAYB.main_card paired_lists hf hL hfL

/-- Valid ribbons of the same weight have equal ribbon Schur functions iff equal inventories. -/
lemma ribbon_eq_iff_G_eq {f g : Rib} (hf : f.Valid) (hg : g.Valid) (hw : f.w = g.w) :
    ribbon f.w f.c = ribbon g.w g.c ↔ G f.w f.c = G g.w g.c := by
  obtain ⟨n, S⟩ := f
  obtain ⟨m, T⟩ := g
  change n = m at hw
  subst hw
  exact schur_eq_iff_G_eq hf.1 hf.2 hg.2

/-- `thm:classification`, first assertion: valid ribbons with canonical lists `L, L'` have equal
ribbon Schur functions if and only if `L, L'` have the same length and corresponding factors equal
or reversed. -/
theorem classification_iff {f g : Rib} (hf : f.Valid) (hg : g.Valid)
    {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    ribbon f.w f.c = ribbon g.w g.c ↔ List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L' := by
  constructor
  · intro h
    have hw : f.w = g.w := ribbon_weight_eq hf.1 hg.1 hf.2 hg.2 h
    exact (main_iff_inventory hf hg hw hL hfL hL' hgL).mp ((ribbon_eq_iff_G_eq hf hg hw).mp h)
  · intro hrel
    obtain ⟨hw, hG, -⟩ := Rib.paired_psi_G (fun x hx => (hL.1 x hx).1) hrel
    rw [hfL, hgL] at hw hG
    exact (ribbon_eq_iff_G_eq hf hg hw.symm).mpr hG.symm

/-- The valid ribbons with the ribbon Schur function of `f` are exactly the members of the class
`f.schurClass`. -/
theorem schurClass_eq_ribbon_eq {f : Rib} (hf : f.Valid) :
    {g : Rib | g.Valid ∧ ribbon g.w g.c = ribbon f.w f.c} = (f.schurClass : Set Rib) := by
  ext g
  rw [Finset.mem_coe]
  constructor
  · rintro ⟨hg, h⟩
    have hw : g.w = f.w := ribbon_weight_eq hg.1 hf.1 hg.2 hf.2 h
    exact Rib.mem_schurClass.mpr
      ⟨hw, by rw [← hw]; exact hg.2, by
        have := (ribbon_eq_iff_G_eq hg hf hw).mp h
        rwa [hw] at this⟩
  · intro h
    have hg := Rib.schurClass_valid hf h
    obtain ⟨hw, -, hG⟩ := Rib.mem_schurClass.mp h
    exact ⟨hg, (ribbon_eq_iff_G_eq hg hf hw).mpr (by rw [hw]; exact hG)⟩

/-- `thm:classification`, second assertion: the number of valid ribbons with the ribbon Schur
function of `f` is `2^r`, `r` the number of factors of the canonical list that differ from their
reversal. -/
theorem classification_card {f : Rib} (hf : f.Valid) {L : List Rib}
    (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f) :
    Set.ncard {g : Rib | g.Valid ∧ ribbon g.w g.c = ribbon f.w f.c}
      = 2 ^ (L.countP fun a => decide (Rib.rev a ≠ a)) := by
  rw [schurClass_eq_ribbon_eq hf, Set.ncard_coe_finset]
  exact main_card_inventory hf hL hfL

end Assembly

end SkewRibbonFourier
