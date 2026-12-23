/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsHeadDip
import SkewRestorationClock.Grid.GridBaseCounterexample

/-!
# The private condition does not follow from legality

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`).

The row of five cells `rowFive` (`Grid.rowFive`, a legal mark of period `4` and width `1`) has the
inner height `heightB rowFive.E 2 = 1` at the private phase `r = 2` (`w < 2 < p - 1`), so the
hypothesis `∀ r, w < r → r + 1 < p → 2 ≤ heightB ω.E r` of `privateClear_of_inner` fails
(`rowFive_not_privateCutFree`); by `privateCutFree_of_gridBase` `GridBase` then fails for `rowFive`
over every outer of span `≥ 2` (`rowFive_not_gridBase`).  Legality of the mark does not force the
private condition.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words

theorem rowFive_E_height : heightB Grid.rowFive.E 2 = 1 := by
  show heightB (skewOf [5] []) 2 = 1
  rw [heightB_eq (by decide) (by decide)]
  decide

/-- **`PrivateCutFree` fails for a legal mark** (`p = 4`, `w = 1`, private phase `r = 2`). -/
theorem rowFive_not_privateCutFree :
    ¬ ∀ r, Grid.rowFive.width < r → r + 1 < 4 → 2 ≤ heightB Grid.rowFive.E r := by
  intro h
  have := h 2 (by rw [Grid.rowFive_width]; norm_num) (by norm_num)
  rw [rowFive_E_height] at this
  omega

/-- **`GridBase` fails for `rowFive` over every connected outer of span `≥ 2`.** -/
theorem rowFive_not_gridBase {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M)
    (hM : 2 ≤ M) : ¬ GridBase (Grid.rowFive.compose A) 4 Grid.rowFive.width M := by
  intro hGB
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases Grid.rowFive_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts Grid.rowFive_legal hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hp : Grid.rowFive.period = ((4 : ℕ) : ℤ) := by rw [Grid.rowFive_period]; rfl
  exact rowFive_not_privateCutFree
    (privateCutFree_of_gridBase Grid.rowFive_legal hp (by norm_num) hph hA hspA hM hGB)

end SkewRestorationClock.Strip
