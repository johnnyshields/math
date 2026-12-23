/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionAssemble

/-!
# The type dichotomy fails as stated

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`).

The legal mark with `E` of ten cells, `W₋` a column of three cells, `v = (-2, 2)` and case (a) has
equal phases and `v₀ = -2`, while `1 - r(E) = -4` and `2 - r(E) = -3`.  So the displacement test
`PositiveTypeDichotomy` is false: a legal mark with a vertical window of height three is neither
of `e`-type nor of `h`-type in the sense of `v₀ ∈ {1 - r, 2 - r}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- The counterexample mark. -/
def dichotomyWitness : MarkedInner :=
  ⟨{(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)}, {(2,0),(3,0),(4,0)},
    (-2, 2), .a⟩

theorem dichotomyWitness_legal : dichotomyWitness.IsLegal := by decide +kernel

theorem dichotomyWitness_width : dichotomyWitness.width = 3 := by decide

theorem rowCount_dichotomyWitness : rowCount dichotomyWitness.E = 5 := by decide

theorem dichotomyWitness_equal_phases : ¬ DistinctPhases dichotomyWitness := by
  rintro ⟨s, t, ⟨h1, h2, h3, h4, hs, ht⟩, hne⟩
  have hw : dichotomyWitness.widthZ = 3 := by decide +kernel
  rw [hw] at h2 h4 hs ht
  have a0 := hs 0 (by omega) (by omega)
  have a1 := hs 1 (by omega) (by omega)
  have a2 := hs 2 (by omega) (by omega)
  have b0 := ht 0 (by omega) (by omega)
  have b1 := ht 1 (by omega) (by omega)
  have b2 := ht 2 (by omega) (by omega)
  have d0 : ¬ dichotomyWitness.TailLower 0 := by unfold MarkedInner.TailLower; decide +kernel
  have d1 : ¬ dichotomyWitness.TailLower 1 := by unfold MarkedInner.TailLower; decide +kernel
  have d2 : dichotomyWitness.TailLower 2 := by unfold MarkedInner.TailLower; decide +kernel
  have e0 : dichotomyWitness.TailUpper 0 := by unfold MarkedInner.TailUpper; decide +kernel
  have e1 : dichotomyWitness.TailUpper 1 := by unfold MarkedInner.TailUpper; decide +kernel
  have e2 : ¬ dichotomyWitness.TailUpper 2 := by unfold MarkedInner.TailUpper; decide +kernel
  simp only [d0, d1, d2, e0, e1, e2, false_iff, true_iff, not_le, not_lt] at a0 a1 a2 b0 b1 b2
  omega

/-- **The displacement dichotomy is false** for legal marks of equal phases. -/
theorem not_positiveTypeDichotomy : ¬ PositiveTypeDichotomy := by
  intro h
  rcases h dichotomyWitness dichotomyWitness_legal (by rw [dichotomyWitness_width]; norm_num)
    dichotomyWitness_equal_phases with he | hh
  · unfold IsETypeMark at he
    rw [rowCount_dichotomyWitness] at he
    revert he; decide
  · unfold IsHTypeMark at hh
    rw [rowCount_dichotomyWitness] at hh
    revert hh; decide

end SkewRibbonPeriod
