/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.GenericFactor
import SkewRibbonClock.CanonicalSuffix

/-!
# Generic orders and the canonical suffix

The last paragraph of `sec:generic-orders`.  Only this identification, not the
reconstruction of the factor at the gcd, uses canonical classification.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings SkewRibbonAYB

/-- For distinct Schur-equal ribbons in the given orientations, the product of the weights
of the longest identical canonical suffix is the generic order gcd. -/
theorem generic_suffix {f g : Rib} (hf : f.Valid) (hg : g.Valid)
    (heq : ribbon f.w f.c = ribbon g.w g.c) (hne : g ≠ f)
    {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    ((longestCommonSuffix L L').map Rib.w).prod = genericWeight f.w f.c g.c := by
  have hw := ribbon_weight_eq hf.1 hg.1 hf.2 hg.2 heq
  obtain ⟨N, F⟩ := f
  obtain ⟨M, H⟩ := g
  change N = M at hw
  subst M
  have hdiff : H ≠ F := fun h => hne (Rib.ext rfl h)
  obtain ⟨t, ⟨ht, htw, a, b, ha, hb, hft, hgt, hab⟩, _⟩ :=
    generic_unique_factor hf.1 hf.2 hg.2 heq hdiff
  refine longestCommonSuffix_weight hL hfL hL' hgL ⟨a, b, t, ha, hb, ht, htw, hft, hgt, hab⟩ ?_
  intro x y u hx hy hu hxu hyu
  exact (sharedInner_of_comp hx hy hu hxu hyu).dvd_genericWeight hf.2 hg.2

/-- The empty common suffix has weight one. -/
theorem generic_weight_of_empty_suffix {f g : Rib} (hf : f.Valid) (hg : g.Valid)
    (heq : ribbon f.w f.c = ribbon g.w g.c) (hne : g ≠ f)
    {L L' : List Rib} (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g)
    (hempty : longestCommonSuffix L L' = []) : genericWeight f.w f.c g.c = 1 := by
  rw [← generic_suffix hf hg heq hne hL hfL hL' hgL, hempty]
  rfl

end SkewRibbonClock
