/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/CommonInner.lean (the mixed-derivative route to the profile, repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.DescentStruct
import SkewRibbonClock.Bridge.Series
import SkewRibbonCoarsenings.DepthCancel
import SkewRibbonAYB.Cuts
import SkewRibbonAYB.Descent

/-!
# The common inner factor

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:descent` (`thm:common-inner`).

Equal unsigned inventories give consistent coordinate recurrences (`consistent_of_G_eq`), which
give the factorization `F = δ ∘ ε`, `H' = ζ ∘ ε` (`struct_common_inner`).  The substitution
`Ψ_ε` is injective (`Psi_injective`), so `G_{δ ∘ ε} = G_{ζ ∘ ε}` gives `G_δ = G_ζ`.  The result is
`CommonInnerStatement` of the descent module.  Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings SkewRibbonAYB

/-- The substitution `Ψ_ε` of a ribbon `ε` of positive weight is injective: the first ordinary
degree of a nonzero polynomial is preserved.

**Differs from the paper's route.** The paper reads off the coefficient of the highest power of
`h_{je}` and inducts on `j`; here injectivity follows from `depth_cancel_int`, which preserves
the lowest nonzero homogeneous component. -/
theorem Psi_injective {p : ℕ} {E : Finset ℕ} (hp : 0 < p) (hE : IsCutSet p E) :
    Function.Injective (Psi p E) := by
  intro F F' h
  by_contra hne
  obtain ⟨r, hr⟩ := exists_isFirstDegree (sub_ne_zero.mpr hne)
  have h0 : Psi p E (F - F') = 0 := by rw [map_sub, h, sub_self]
  exact (depth_cancel_int hp hE hr).1.2 (by rw [h0]; simp)

/-- `thm:common-inner`: for equal, non-rotated ribbons there are an orientation `H'` of the second
and ribbons `δ, ζ, ε`, each of weight at least three and less than `N`, with `F = δ ∘ ε`,
`H' = ζ ∘ ε` and `G_δ = G_ζ`. -/
theorem common_inner_clock : CommonInnerStatement := by
  intro N F H hF hH hG hne hrev
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      subst h0
      have h1 : F = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hF hx); omega)
      have h2 : H = ∅ := Finset.subset_empty.mp (fun x hx => by
        have := Finset.mem_Ioo.mp (hH hx); omega)
      exact hne (h2.trans h1.symm)
    · exact h0
  obtain ⟨H', hH', m, p, A, Z, E, hmp, hm3, hmN, hp3, hpN, hA, hZ, hE, hFe, hHe⟩ :=
    struct_common_inner hF hH (consistent_of_G_eq hN hF hH hG) hne hrev
  refine ⟨H', hH', m, p, A, Z, E, hmp, hm3, hmN, hp3, hpN, hA, hZ, hE, hFe, hHe, ?_⟩
  have hG' : G N F = G N H' := by
    rcases hH' with rfl | rfl
    · exact hG
    · exact hG.trans (G_rev N hH).symm
  have hp0 : 0 < p := by omega
  rw [hFe, hHe, ← hmp, G_compCuts hp0 hA hE, G_compCuts hp0 hZ hE] at hG'
  exact Psi_injective hp0 hE hG'

end SkewRibbonClock
