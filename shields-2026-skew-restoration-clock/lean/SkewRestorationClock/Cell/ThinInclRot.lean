/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.ThinInclInstances
import SkewRestorationClock.Cell.B20RotFlags

/-!
# `NonribbonThinIncl` at the half-turns of the held mates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:enter`): the window inclusions of the selections of a mate at the thin heads of
the outer, for the half-turned mates.

`b20MateR_thinInclAt`, `b20PartnerR_thinInclAt`: `NonribbonThinInclAt b20ChartP 3 _ 5` for
`b20Mate.rotate`, `b20Partner.rotate` (thin heads `1` and `5`); `thinParentR_thinInclAt`:
`NonribbonThinInclAt (Chart.mk thinOuter rowFive) 4 _ 4` for `thinParentProfile.rotate` (thin
heads `1` and `4`).  Together with `Grid/ThinInclInstances` these cover, at each chart, the mate,
the source and their half-turns.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock.Windows

/-- The half-turn of the thin composite. -/
abbrev thinParentR : Profile 3 := thinParentProfile.rotate

theorem b20MateR_incl_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20MateR + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20MateR + 1) :
    Incl 2 3 hw0 hws (Finset.univ.image (Prof.properCol b20MateR))
      (Finset.univ.image (Prof.properRow b20MateR)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20MateR_inclT_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20MateR + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20MateR + 1) :
    Incl 2 3 hw0 hws ((Finset.univ.image (Prof.properRow b20MateR)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20MateR)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20MateR_incl_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20MateR + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20MateR + 1) :
    Incl 2 15 hw0 hws (Finset.univ.image (Prof.properCol b20MateR))
      (Finset.univ.image (Prof.properRow b20MateR)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20MateR_inclT_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20MateR + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20MateR + 1) :
    Incl 2 15 hw0 hws ((Finset.univ.image (Prof.properRow b20MateR)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20MateR)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20MateR_at_aux {w : ℕ} (hw : w = 2) (hw0 : 0 + (w + 1) ≤ Prof.span b20MateR + 1)
    {j : ℕ} (hj : j = 1 ∨ j = 5) :
    (∀ hws : j * 3 + (w + 1) ≤ Prof.span b20MateR + 1,
        Incl w (j * 3) hw0 hws (Finset.univ.image (Prof.properCol b20MateR))
          (Finset.univ.image (Prof.properRow b20MateR))) ∧
      (∀ hws : (6 - j) * 3 + (w + 1) ≤ Prof.span b20MateR + 1,
        Incl w ((6 - j) * 3) hw0 hws
          ((Finset.univ.image (Prof.properRow b20MateR)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol b20MateR)).map Fin.revPerm.toEmbedding)) := by
  subst hw
  rcases hj with rfl | rfl
  · exact ⟨fun hws => b20MateR_incl_3 hw0 hws, fun hws => b20MateR_inclT_15 hw0 hws⟩
  · exact ⟨fun hws => b20MateR_incl_15 hw0 hws, fun hws => b20MateR_inclT_3 hw0 hws⟩

theorem b20PartnerR_incl_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20PartnerR + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20PartnerR + 1) :
    Incl 2 3 hw0 hws (Finset.univ.image (Prof.properCol b20PartnerR))
      (Finset.univ.image (Prof.properRow b20PartnerR)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20PartnerR_inclT_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20PartnerR + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20PartnerR + 1) :
    Incl 2 3 hw0 hws ((Finset.univ.image (Prof.properRow b20PartnerR)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20PartnerR)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20PartnerR_incl_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20PartnerR + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20PartnerR + 1) :
    Incl 2 15 hw0 hws (Finset.univ.image (Prof.properCol b20PartnerR))
      (Finset.univ.image (Prof.properRow b20PartnerR)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20PartnerR_inclT_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20PartnerR + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20PartnerR + 1) :
    Incl 2 15 hw0 hws ((Finset.univ.image (Prof.properRow b20PartnerR)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20PartnerR)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20PartnerR_at_aux {w : ℕ} (hw : w = 2) (hw0 : 0 + (w + 1) ≤ Prof.span b20PartnerR + 1)
    {j : ℕ} (hj : j = 1 ∨ j = 5) :
    (∀ hws : j * 3 + (w + 1) ≤ Prof.span b20PartnerR + 1,
        Incl w (j * 3) hw0 hws (Finset.univ.image (Prof.properCol b20PartnerR))
          (Finset.univ.image (Prof.properRow b20PartnerR))) ∧
      (∀ hws : (6 - j) * 3 + (w + 1) ≤ Prof.span b20PartnerR + 1,
        Incl w ((6 - j) * 3) hw0 hws
          ((Finset.univ.image (Prof.properRow b20PartnerR)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol b20PartnerR)).map Fin.revPerm.toEmbedding)) := by
  subst hw
  rcases hj with rfl | rfl
  · exact ⟨fun hws => b20PartnerR_incl_3 hw0 hws, fun hws => b20PartnerR_inclT_15 hw0 hws⟩
  · exact ⟨fun hws => b20PartnerR_incl_15 hw0 hws, fun hws => b20PartnerR_inclT_3 hw0 hws⟩

theorem thinParentR_incl_4 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentR + 1)
    (hws : 4 + (1 + 1) ≤ Prof.span thinParentR + 1) :
    Incl 1 4 hw0 hws (Finset.univ.image (Prof.properCol thinParentR))
      (Finset.univ.image (Prof.properRow thinParentR)) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParentR_inclT_4 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentR + 1)
    (hws : 4 + (1 + 1) ≤ Prof.span thinParentR + 1) :
    Incl 1 4 hw0 hws ((Finset.univ.image (Prof.properRow thinParentR)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol thinParentR)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParentR_incl_16 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentR + 1)
    (hws : 16 + (1 + 1) ≤ Prof.span thinParentR + 1) :
    Incl 1 16 hw0 hws (Finset.univ.image (Prof.properCol thinParentR))
      (Finset.univ.image (Prof.properRow thinParentR)) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParentR_inclT_16 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentR + 1)
    (hws : 16 + (1 + 1) ≤ Prof.span thinParentR + 1) :
    Incl 1 16 hw0 hws ((Finset.univ.image (Prof.properRow thinParentR)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol thinParentR)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParentR_at_aux {w : ℕ} (hw : w = 1) (hw0 : 0 + (w + 1) ≤ Prof.span thinParentR + 1)
    {j : ℕ} (hj : j = 1 ∨ j = 4) :
    (∀ hws : j * 4 + (w + 1) ≤ Prof.span thinParentR + 1,
        Incl w (j * 4) hw0 hws (Finset.univ.image (Prof.properCol thinParentR))
          (Finset.univ.image (Prof.properRow thinParentR))) ∧
      (∀ hws : (5 - j) * 4 + (w + 1) ≤ Prof.span thinParentR + 1,
        Incl w ((5 - j) * 4) hw0 hws
          ((Finset.univ.image (Prof.properRow thinParentR)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol thinParentR)).map Fin.revPerm.toEmbedding)) := by
  subst hw
  rcases hj with rfl | rfl
  · exact ⟨fun hws => thinParentR_incl_4 hw0 hws, fun hws => thinParentR_inclT_16 hw0 hws⟩
  · exact ⟨fun hws => thinParentR_incl_16 hw0 hws, fun hws => thinParentR_inclT_4 hw0 hws⟩

theorem b20MateR_thinInclAt : NonribbonThinInclAt b20ChartP 3 b20MateR 5 :=
  fun hw0 _ hj1 hjM hth =>
    b20MateR_at_aux b20ChartP_width hw0 (b20OuterP_thin_cases hj1 hjM hth)

theorem b20PartnerR_thinInclAt : NonribbonThinInclAt b20ChartP 3 b20PartnerR 5 :=
  fun hw0 _ hj1 hjM hth =>
    b20PartnerR_at_aux b20ChartP_width hw0 (b20OuterP_thin_cases hj1 hjM hth)

theorem thinParentR_thinInclAt :
    NonribbonThinInclAt (Chart.mk thinOuter rowFive) 4 thinParentR 4 :=
  fun hw0 _ hj1 hjM hth =>
    thinParentR_at_aux rowFive_chart_width hw0 (thinOuter_thin_cases hj1 hjM hth)

end SkewRestorationClock.Grid
