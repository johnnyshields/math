-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/FineFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/FineFactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/FineFactor.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.AlignedClosing
import SkewRibbonPeriod.ChangeOuter

/-!
# The fine factorization of an occurrence

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Each
corresponding actual component of `F^-` has area less than `n`.  By the original fine minimum,
`lem:oim` and `lem:lower-full` give it that same fine marked factor."

In the aligned setting the fine chart `χ'` is source-minimal at `H` and no member of the class of
`F` has a proper line-inner chart, so the fine inner is not a line (`fine_not_line`).  Then for
every connected outer `Z` of at least two cells, `⟨Z, η⟩` is source-minimal (`lem:oim`), and every
connected diagram `G` of area below `n` with `s_G = s_{Z ∘_η U}` lies in the full fiber
`𝓕(η, s_Z)` (`fine_factor`, `lem:lower-full`): `G` is a translate of a composition of `η` or its
rotation with an outer of function `s_Z`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The fine inner of an aligned setting is not a line. -/
theorem fine_not_line {n : ℕ} {F H : Diagram} {χ' : Chart} (hset : AlignedSetting n F H χ')
    (hs : cellSchur F = cellSchur H) : ¬ LineInner χ'.ω := by
  obtain ⟨-, hline, -, hmin⟩ := hset
  have hHc : IsConnectedSkew H := by
    obtain ⟨t, rfl⟩ := hmin.2.1
    exact isConnectedSkew_translate _ (hmin.1.2.2.2.isConnectedSkew_compose hmin.1.1)
  intro hl
  exact hline H ⟨hHc, hs.symm⟩ ⟨χ', hmin.1, hmin.2.1, hl⟩

/-- **The fine factorization.**  A connected diagram `G` of area below `n` whose function is that
of `Z ∘_η U`, for a connected outer `Z` of at least two cells, lies in the full fiber of the fine
marked inner `η` and the outer function `s_Z`. -/
theorem fine_factor {n : ℕ} {F H : Diagram} {χ' : Chart} (hset : AlignedSetting n F H χ')
    (hs : cellSchur F = cellSchur H) {Z G : Diagram} (hZ : IsConnectedSkew Z) (hZ2 : 2 ≤ Z.card)
    (hG : connectedClass (cellSchur (χ'.ω.compose Z)) G) (hGn : G.card < n) :
    G ∈ fiberClass cellSchur χ'.ω (cellSchur Z) := by
  have hnl := fine_not_line hset hs
  obtain ⟨hJ, -, -, hmin⟩ := hset
  have hpar : χ'.IsSourceMinimal χ'.parent := by
    obtain ⟨t, ht⟩ := hmin.2.1
    rw [ht] at hmin
    exact (Chart.isSourceMinimal_translate_iff χ' χ'.parent t).mp hmin
  have hZmin := hpar.outer_independent hnl hZ hZ2
  have hηl : χ'.ω.IsLegal := hmin.1.2.2.2
  have hZc : IsConnectedSkew (χ'.ω.compose Z) := hηl.isConnectedSkew_compose hZ
  have hcard : (χ'.ω.compose Z).card = G.card :=
    (SkewGluing.card_eq_of_cellSchur_eq hZc hG.1.1 hG.2).symm
  exact lower_full_jlower hJ (by omega) hZmin hG

end SkewRibbonPeriod
