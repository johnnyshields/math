/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailAssembly

/-!
# The nonasymmetric one-tail case splits into a live site and every step east

When every reflected pair of coarse source steps agrees, either some interior step is live in
both readings or no interior step is live in either reading.  The first branch is the
balanced-with-a-live-site case; the second is the all-east case.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- Some interior step of the coarse source is live. -/
def OneTailLiveSite (χ : Chart) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D j = true

/-- Every interior step of the coarse source is east, in both readings. -/
def OneTailAllEast (χ : Chart) : Prop :=
  ∀ j : ℕ, 0 < j → j < span χ.D →
    ordinarySourceLiveBit χ.D j = false ∧ ordinarySourceLiveBit (rotate χ.D) j = false

/-- A nonasymmetric source has a live site or has every step east. -/
theorem ordinary_one_tail_nonasymmetric_cases {χ : Chart} (h : ¬ OneTailAsymmetric χ) :
    OneTailLiveSite χ ∨ OneTailAllEast χ := by
  by_cases hl : OneTailLiveSite χ
  · exact Or.inl hl
  · refine Or.inr fun j hj0 hj1 => ?_
    have hfalse : ordinarySourceLiveBit χ.D j = false := by
      by_contra hne
      exact hl ⟨j, hj0, hj1, by simpa using hne⟩
    have hsym : ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
      by_contra hne
      exact h ⟨j, hj0, hj1, hne⟩
    exact ⟨hfalse, hsym ▸ hfalse⟩

/-- The balanced part with a live site. -/
def RibbonOrdinaryOneTailLiveSiteExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinaryOneTail → ¬ OneTailAsymmetric χ → OneTailLiveSite χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The all-east part. -/
def RibbonOrdinaryOneTailAllEastExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinaryOneTail → ¬ OneTailAsymmetric χ → OneTailAllEast χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The nonasymmetric exit is the live-site exit together with the all-east exit. -/
theorem ribbonOrdinaryOneTailNonAsymmetricExit_of_cases (hl : RibbonOrdinaryOneTailLiveSiteExit)
    (he : RibbonOrdinaryOneTailAllEastExit) : RibbonOrdinaryOneTailNonAsymmetricExit := by
  intro F H χ hχ hH hs hI hW ho hna
  rcases ordinary_one_tail_nonasymmetric_cases hna with h | h
  · exact hl F H χ hχ hH hs hI hW ho hna h
  · exact he F H χ hχ hH hs hI hW ho hna h

end SkewRestorationBash
