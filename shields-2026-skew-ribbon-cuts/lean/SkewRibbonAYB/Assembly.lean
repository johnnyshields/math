/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Assembly.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Bridges
import SkewRibbonAYB.Canonical
import SkewRibbonAYB.RibbonWeight

/-!
# Assembly of the main results

Formalizes `shields-2026-skew-ribbon-ayb.tex`, sections `sec:two-readings`,
`sec:excursions` and `sec:canonical` (`prop:private-period`, `thm:common-inner`,
`prop:paired-lists`, `thm:main`, `thm:canonical-list`, `cor:near-power-class`).

The results of `sec:canonical` take the cut-set form of `prop:paired-lists`
(`Rib.PairedListsStatement`) as an input, `prop:paired-lists` takes `thm:common-inner`
(`CommonInnerStatement`), and `thm:common-inner` takes the output of `prop:private-period`
(`PrivatePeriodHyp`).  Here the chain is closed: `PrivatePeriodHyp` is obtained from the matrix
identities (`aybIdentities`) and `private_period` (`privatePeriodHyp`), `common_inner` gives
`common_inner_unconditional`, `pairedListsStatement_of_commonInner` gives
`paired_lists_unconditional`, and `main_iff`, `main_card` and `near_power_class` are applied to
it.  None of the theorems in this file carries a hypothesis other than the paper's parameters.
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

namespace Assembly

/-- `thm:common-inner`: the matrix identities (`aybIdentities`), `prop:private-period`
(`private_period`) and the excursion analysis (`common_inner`). -/
theorem common_inner_unconditional : CommonInnerStatement :=
  SkewRibbonAYB.common_inner privatePeriodHyp

/-- `prop:paired-lists`, in cut-set form. -/
theorem paired_lists_unconditional : Rib.PairedListsStatement :=
  pairedListsStatement_of_commonInner common_inner_unconditional

/-- `thm:canonical-list`: a ribbon has exactly one canonical list of factors. -/
theorem canonical_list_unconditional {s : Rib} (hs : s.Valid) :
    ∃! L : List Rib, Rib.IsCanonicalList L ∧ Rib.prod L = s :=
  SkewRibbonAYB.canonical_list hs

/-- `thm:main`, first assertion: ribbons with canonical lists `L, L'` have equal Schur functions
if and only if `L, L'` have the same length and corresponding factors equal or reversed. -/
theorem main_iff_unconditional {f g : Rib} (hf : f.Valid) (hg : g.Valid) (hw : f.w = g.w)
    {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    G f.w f.c = G g.w g.c ↔ List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L' :=
  SkewRibbonAYB.main_iff paired_lists_unconditional hf hg hw hL hfL hL' hgL

/-- `thm:main`, second assertion: the ribbon Schur class of `f` has `2^r` elements, `r` the number
of factors of its canonical list that differ from their reversal. -/
theorem main_card_unconditional {f : Rib} (hf : f.Valid) {L : List Rib}
    (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f) :
    f.schurClass.card = 2 ^ (L.countP fun a => decide (Rib.rev a ≠ a)) :=
  SkewRibbonAYB.main_card paired_lists_unconditional hf hL hfL

/-- `cor:near-power-class`: `γ ↦ γ^{⊙m}` is a bijection from the ribbon Schur class of `β` to that
of `β^{⊙m}`, `β^{⊙m} = (m) ∘ β`. -/
theorem near_power_class_unconditional {β : Rib} (hβ : β.Valid) {m : ℕ} (hm : 1 ≤ m) :
    Set.BijOn (fun γ : Rib => Rib.comp (Rib.row m) γ) (β.schurClass : Set Rib)
      ((Rib.comp (Rib.row m) β).schurClass : Set Rib) :=
  SkewRibbonAYB.near_power_class paired_lists_unconditional hβ hm

/-! ### The Schur-function form of `thm:main` -/

/-- Valid ribbons of the same weight have equal ribbon Schur functions iff equal inventories. -/
lemma ribbon_eq_iff_G_eq {f g : Rib} (hf : f.Valid) (hg : g.Valid) (hw : f.w = g.w) :
    ribbon f.w f.c = ribbon g.w g.c ↔ G f.w f.c = G g.w g.c := by
  obtain ⟨n, S⟩ := f
  obtain ⟨m, T⟩ := g
  change n = m at hw
  subst hw
  exact schur_eq_iff_G_eq hf.1 hf.2 hg.2

/-- `thm:main`, first assertion, in the Schur-function form: valid ribbons with canonical lists
`L, L'` have equal ribbon Schur functions if and only if `L, L'` have the same length and
corresponding factors equal or reversed.  The weight hypothesis of `main_iff_unconditional` is
not assumed: equal ribbon Schur functions have equal weight (`ribbon_weight_eq`), and factors
equal or reversed give equal weight (`Rib.paired_psi_G`). -/
theorem main_iff_schur {f g : Rib} (hf : f.Valid) (hg : g.Valid)
    {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    ribbon f.w f.c = ribbon g.w g.c ↔ List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L' := by
  constructor
  · intro h
    have hw : f.w = g.w := ribbon_weight_eq hf.1 hg.1 hf.2 hg.2 h
    exact (main_iff_unconditional hf hg hw hL hfL hL' hgL).mp
      ((ribbon_eq_iff_G_eq hf hg hw).mp h)
  · intro hrel
    obtain ⟨hw, hG, -⟩ := Rib.paired_psi_G (fun x hx => (hL.1 x hx).1) hrel
    rw [hfL, hgL] at hw hG
    exact (ribbon_eq_iff_G_eq hf hg hw.symm).mpr hG.symm

/-- `thm:main`, second assertion, in the Schur-function form: the valid ribbons whose ribbon Schur
function is that of `f` are exactly the members of the class `f.schurClass`, which has `2^r`
elements, `r` the number of factors of the canonical list of `f` that differ from their reversal. -/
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

/-- `thm:main`, second assertion, in the Schur-function form: the number of valid ribbons with the
ribbon Schur function of `f` is `2^r`, `r` the number of factors of the canonical list that
differ from their reversal. -/
theorem main_card_schur {f : Rib} (hf : f.Valid) {L : List Rib}
    (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f) :
    Set.ncard {g : Rib | g.Valid ∧ ribbon g.w g.c = ribbon f.w f.c}
      = 2 ^ (L.countP fun a => decide (Rib.rev a ≠ a)) := by
  rw [schurClass_eq_ribbon_eq hf, Set.ncard_coe_finset]
  exact main_card_unconditional hf hL hfL

end Assembly

end SkewRibbonAYB
