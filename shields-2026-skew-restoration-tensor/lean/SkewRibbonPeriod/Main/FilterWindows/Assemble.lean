-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/Assemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/Assemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/Assemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.MixedBranch
import SkewRibbonPeriod.Main.FilterWindows.ClockLimits

/-!
# The window filter of an actual comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Whole-determinant noncancellation"
(`sec:whole-sign`, `tab:cap-signs`, `thm:scalar-synchronization`), section "Type and clock
compatibility" (`prop:clocks`) and section "Endpoint poles and outward boundary defects"
(`sec:poles`, `thm:end-filter`).

`capWindowFilter_of_clocks` is `CapWindowFilter` from five named inputs about the actual comparison:
`TypeCompat`, `ClockIdentity`, `BooleanQState`, `OrdResponse` (the response equations of an ordinary
template, proved on its own lane) and the mixed pair `MixedBoolean`, `MixedResponse`.  A mixed
competing chart gives the first or second disjunct (`mixed_windows_of_template`).  An ordinary one
has the clocked zero of `ordinary_zero_of_line` at one of the two line-chart clocks; by
`ClockIdentity` that clock is `a + σ - τ`, the zero is of `F`, and the third disjunct holds, or
it is `-(a + σ - τ)`, the zero is of `AT F` by `clockDer_schurInvolution`, and the fourth holds.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

/-- **`CapWindowFilter` from the clock identity, the Boolean state and the response equations.** -/
theorem capWindowFilter_of_clocks (hT : TypeCompat) (hCI : ClockIdentity) (hB : BooleanQState)
    (hR : OrdResponse) (hMB : MixedBoolean) (hMR : MixedResponse) : CapWindowFilter := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg σ τ hσ0 hσc hτ0
    hτc hpr
  have x : CapCtx c A B g L r σ τ :=
    ⟨hd1, hd2, hDl, hCl, hpA, hqB, hBA, hB2, hcop, hspan, hr0, hrg, hσ0, hσc, hτ0, hτc, hpr⟩
  have hq : 0 < B * g := Nat.mul_pos (by omega) (by omega)
  by_cases hm : χ'.ω.case.IsMixed
  · rcases mixed_windows_of_template hT hMB hMR x hm with h | h
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr (Or.inl ⟨hm, h⟩)
  · have hordχ : ¬ χ.ω.case.IsMixed := fun h => hm ((hT c x).mpr h)
    obtain ⟨lam, hz, -⟩ := ordinary_zero_of_line c hm hCl
    rw [hqB] at hz
    rcases hCI c x hm lam hz with h | h
    · have hz2 : ClockZero F B g L σ τ := by
        unfold ClockZero
        rw [← h]
        exact hz
      exact Or.inr (Or.inr (Or.inl ⟨hz2, ordWindows_of_clock hB hR x hm hordχ F (Or.inl rfl) hz2⟩))
    · have hFc := connected_of_isChartOf c.minF.1 c.minF.2.1
      have hz' : clockDer (B * g) (-capClock B g L σ τ) (cellProfile F).2.schur = 0 := by
        rw [← h]
        exact hz
      have hza := clockZero_anti_of_neg (L := L) (σ := σ) (τ := τ) hq hFc hz'
      exact Or.inr (Or.inr (Or.inr ⟨hza, ordWindows_of_clock hB hR x hm hordχ _ (Or.inr rfl) hza⟩))

/-- **`CapWindowFilter` from the Boolean limit of `lem:boolean`**, which supplies `ClockIdentity` and
`BooleanQState`; the remaining inputs are `TypeCompat`, `OrdResponse` and the mixed pair. -/
theorem capWindowFilter_of_limit (hT : TypeCompat) (hL : OrdBooleanLimit) (hR : OrdResponse)
    (hMB : MixedBoolean) (hMR : MixedResponse) : CapWindowFilter :=
  capWindowFilter_of_clocks hT (clockIdentity_of_limit hL) (booleanQState_of_limit hL) hR hMB hMR

end SkewRibbonPeriod
