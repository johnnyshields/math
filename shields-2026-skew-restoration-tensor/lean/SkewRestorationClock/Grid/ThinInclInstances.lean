/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ThinInclInstances.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.ThinCuts
import SkewRestorationClock.Windows.BordersWinB20
import SkewRestorationClock.Cell.N20bUnique

/-!
# `NonribbonThinIncl` at held charts and mates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:enter`) and «Compensated inputs and the last column» (`lem:native-pair`):
the window inclusions of the selections of a mate at the thin heads of the outer.

`NonribbonThinInclAt χ p PH M'` is the conclusion of `NonribbonThinIncl` (`Probes/Split`) at one
chart `χ` of pitch `p` and one mate profile `PH`, for the thin heads `1 ≤ j < M' + 1`;
`nonribbonThinIncl_iff_at` says that `NonribbonThinIncl` is the universal statement of it.

Instances, by computation on the explicit selections:

* `b20_thinIncl`: the chart `b20ChartP` (`pairMark` over the nonribbon outer `b20OuterP`, pitch `3`,
  width `2`, span `6`), with the mate `b20Mate` and with the source `b20Partner` itself.  The thin
  heads are `1` and `5` (`b20OuterP_thin_cases`).
* `thinParent_thinIncl`: the chart `(rowFive, thinOuter)` (pitch `4`, width `1`, span `5`), the
  composite itself as the mate.  The thin heads are `1` and `4`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock.Windows

/-- **`NonribbonThinIncl` at one chart and one mate profile.** -/
def NonribbonThinInclAt (χ : Chart) (p : ℕ) {r : ℕ} (PH : Profile (r + 1)) (M' : ℕ) : Prop :=
  ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1,
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
      (∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))

theorem nonribbonThinIncl_iff_at : NonribbonThinIncl ↔
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ¬ IsRibbon χ.D → ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span χ.D = M' + 1 → NonribbonThinInclAt χ p PH M' :=
  Iff.rfl

/-! ### The b20 pair -/

theorem b20OuterP_thin_cases {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 5 + 1) (h : ThinAt b20OuterP j) :
    j = 1 ∨ j = 5 := by
  unfold ThinAt at h
  have e : ∀ k, k < 6 → heightB b20OuterP k = highEnd b20OuterP k - lowEnd b20OuterP k + 1 :=
    fun k hk => heightB_eq b20OuterP_connected (by rw [b20OuterP_span]; exact hk)
  rw [b20OuterP_span] at h
  obtain ⟨a, b, c, d⟩ := h
  have key : ∀ j, j < 6 → 1 ≤ j →
      (highEnd b20OuterP (j - 1) - lowEnd b20OuterP (j - 1) + 1 = 1 ∧
        highEnd b20OuterP j - lowEnd b20OuterP j + 1 = 1 ∧
        highEnd b20OuterP (6 - j) - lowEnd b20OuterP (6 - j) + 1 = 1 ∧
        highEnd b20OuterP (6 - j - 1) - lowEnd b20OuterP (6 - j - 1) + 1 = 1) →
      j = 1 ∨ j = 5 := by decide +kernel
  refine key j (by omega) hj1 ⟨?_, ?_, ?_, ?_⟩
  · rw [← e _ (by omega)]; exact a
  · rw [← e _ (by omega)]; exact b
  · rw [← e _ (by omega)]; exact c
  · rw [← e _ (by omega)]; exact d

theorem b20OuterP_not_ribbon : ¬ IsRibbon b20OuterP := by
  intro h
  have key : ∀ k, k < 6 → highEnd b20OuterP k - lowEnd b20OuterP k + 1 = 1 := by
    intro k hk
    rw [← heightB_eq b20OuterP_connected (by rw [b20OuterP_span]; exact hk)]
    exact h.2 k (by rw [b20OuterP_span]; exact hk)
  revert key
  decide +kernel

theorem b20Mate_incl_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20Mate + 1) :
    Incl 2 3 hw0 hws (Finset.univ.image (Prof.properCol b20Mate))
      (Finset.univ.image (Prof.properRow b20Mate)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Mate_incl_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20Mate + 1) :
    Incl 2 15 hw0 hws (Finset.univ.image (Prof.properCol b20Mate))
      (Finset.univ.image (Prof.properRow b20Mate)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Mate_inclT_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20Mate + 1) :
    Incl 2 3 hw0 hws ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Mate_inclT_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Mate + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20Mate + 1) :
    Incl 2 15 hw0 hws ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Partner_incl_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20Partner + 1) :
    Incl 2 3 hw0 hws (Finset.univ.image (Prof.properCol b20Partner))
      (Finset.univ.image (Prof.properRow b20Partner)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Partner_incl_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20Partner + 1) :
    Incl 2 15 hw0 hws (Finset.univ.image (Prof.properCol b20Partner))
      (Finset.univ.image (Prof.properRow b20Partner)) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Partner_inclT_3 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1)
    (hws : 3 + (2 + 1) ≤ Prof.span b20Partner + 1) :
    Incl 2 3 hw0 hws
      ((Finset.univ.image (Prof.properRow b20Partner)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20Partner)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20Partner_inclT_15 (hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1)
    (hws : 15 + (2 + 1) ≤ Prof.span b20Partner + 1) :
    Incl 2 15 hw0 hws
      ((Finset.univ.image (Prof.properRow b20Partner)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol b20Partner)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem b20ChartP_width : b20ChartP.ω.width = 2 := pairMark_width

theorem b20ChartP_span : span b20ChartP.D = 5 + 1 := b20OuterP_span

theorem b20Mate_at_aux {w : ℕ} (hw : w = 2) (hw0 : 0 + (w + 1) ≤ Prof.span b20Mate + 1)
    {j : ℕ} (hj : j = 1 ∨ j = 5) :
    (∀ hws : j * 3 + (w + 1) ≤ Prof.span b20Mate + 1,
        Incl w (j * 3) hw0 hws (Finset.univ.image (Prof.properCol b20Mate))
          (Finset.univ.image (Prof.properRow b20Mate))) ∧
      (∀ hws : (5 + 1 - j) * 3 + (w + 1) ≤ Prof.span b20Mate + 1,
        Incl w ((5 + 1 - j) * 3) hw0 hws
          ((Finset.univ.image (Prof.properRow b20Mate)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol b20Mate)).map Fin.revPerm.toEmbedding)) := by
  subst hw
  rcases hj with rfl | rfl
  · exact ⟨fun hws => b20Mate_incl_3 hw0 hws, fun hws => b20Mate_inclT_15 hw0 hws⟩
  · exact ⟨fun hws => b20Mate_incl_15 hw0 hws, fun hws => b20Mate_inclT_3 hw0 hws⟩

theorem b20Partner_at_aux {w : ℕ} (hw : w = 2) (hw0 : 0 + (w + 1) ≤ Prof.span b20Partner + 1)
    {j : ℕ} (hj : j = 1 ∨ j = 5) :
    (∀ hws : j * 3 + (w + 1) ≤ Prof.span b20Partner + 1,
        Incl w (j * 3) hw0 hws (Finset.univ.image (Prof.properCol b20Partner))
          (Finset.univ.image (Prof.properRow b20Partner))) ∧
      (∀ hws : (5 + 1 - j) * 3 + (w + 1) ≤ Prof.span b20Partner + 1,
        Incl w ((5 + 1 - j) * 3) hw0 hws
          ((Finset.univ.image (Prof.properRow b20Partner)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol b20Partner)).map Fin.revPerm.toEmbedding)) := by
  subst hw
  rcases hj with rfl | rfl
  · exact ⟨fun hws => b20Partner_incl_3 hw0 hws, fun hws => b20Partner_inclT_15 hw0 hws⟩
  · exact ⟨fun hws => b20Partner_incl_15 hw0 hws, fun hws => b20Partner_inclT_3 hw0 hws⟩

/-- **`NonribbonThinIncl` at the b20 chart with the mate `b20Mate`**: the plain window `3` and the
turned window `15` at the thin head `1`, the plain window `15` and the turned window `3` at the
thin head `5`. -/
theorem b20Mate_thinInclAt : NonribbonThinInclAt b20ChartP 3 b20Mate 5 :=
  fun hw0 _ hj1 hjM hth =>
    b20Mate_at_aux b20ChartP_width hw0 (b20OuterP_thin_cases hj1 hjM hth)

/-- **`NonribbonThinIncl` at the b20 chart with the source `b20Partner` as the mate.** -/
theorem b20Partner_thinInclAt : NonribbonThinInclAt b20ChartP 3 b20Partner 5 :=
  fun hw0 _ hj1 hjM hth =>
    b20Partner_at_aux b20ChartP_width hw0 (b20OuterP_thin_cases hj1 hjM hth)

/-- **The hypotheses of `NonribbonThinIncl` hold at the b20 chart with the mate `b20Mate`, and its
conclusion at the thin heads.** -/
theorem b20_thinIncl :
    IsProperLegalOfPitch b20ChartP 3 ∧ b20ChartP.IsChartOf b20Partner.cells ∧
      ¬ IsRibbon b20ChartP.D ∧ IsConnectedSkew b20Mate.cells ∧
      cellSchur b20Mate.cells = cellSchur b20Partner.cells ∧
      b20Mate.cells = translate 0 b20Mate.cells ∧ span b20ChartP.D = 5 + 1 ∧
      NonribbonThinInclAt b20ChartP 3 b20Mate 5 :=
  ⟨b20ChartP_proper, b20Partner_chartOf, b20OuterP_not_ribbon, b20Mate.isConnectedSkew_cells,
    by rw [cellSchur_cells, cellSchur_cells]; exact b20Schur,
    SkewGluing.translate_zero.symm, b20ChartP_span, b20Mate_thinInclAt⟩

/-! ### The thin composite `rowFive ∘ thinOuter` -/

theorem thinOuter_thin_cases {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 4 + 1) (h : ThinAt thinOuter j) :
    j = 1 ∨ j = 4 := by
  unfold ThinAt at h
  have e : ∀ k, k < 5 → heightB thinOuter k = highEnd thinOuter k - lowEnd thinOuter k + 1 :=
    fun k hk => heightB_eq thinOuter_connected (by rw [thinOuter_span]; exact hk)
  rw [thinOuter_span] at h
  obtain ⟨a, b, c, d⟩ := h
  have key : ∀ j, j < 5 → 1 ≤ j →
      (highEnd thinOuter (j - 1) - lowEnd thinOuter (j - 1) + 1 = 1 ∧
        highEnd thinOuter j - lowEnd thinOuter j + 1 = 1 ∧
        highEnd thinOuter (5 - j) - lowEnd thinOuter (5 - j) + 1 = 1 ∧
        highEnd thinOuter (5 - j - 1) - lowEnd thinOuter (5 - j - 1) + 1 = 1) →
      j = 1 ∨ j = 4 := by decide +kernel
  refine key j (by omega) hj1 ⟨?_, ?_, ?_, ?_⟩
  · rw [← e _ (by omega)]; exact a
  · rw [← e _ (by omega)]; exact b
  · rw [← e _ (by omega)]; exact c
  · rw [← e _ (by omega)]; exact d

theorem thinParent_incl_4 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentProfile + 1)
    (hws : 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1) :
    Incl 1 4 hw0 hws (Finset.univ.image (Prof.properCol thinParentProfile))
      (Finset.univ.image (Prof.properRow thinParentProfile)) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParent_incl_16 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentProfile + 1)
    (hws : 16 + (1 + 1) ≤ Prof.span thinParentProfile + 1) :
    Incl 1 16 hw0 hws (Finset.univ.image (Prof.properCol thinParentProfile))
      (Finset.univ.image (Prof.properRow thinParentProfile)) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParent_inclT_4 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentProfile + 1)
    (hws : 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1) :
    Incl 1 4 hw0 hws
      ((Finset.univ.image (Prof.properRow thinParentProfile)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol thinParentProfile)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParent_inclT_16 (hw0 : 0 + (1 + 1) ≤ Prof.span thinParentProfile + 1)
    (hws : 16 + (1 + 1) ≤ Prof.span thinParentProfile + 1) :
    Incl 1 16 hw0 hws
      ((Finset.univ.image (Prof.properRow thinParentProfile)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol thinParentProfile)).map Fin.revPerm.toEmbedding) := by
  unfold Incl winSel; decide +kernel +revert

theorem thinParent_at_aux {w : ℕ} (hw : w = 1)
    (hw0 : 0 + (w + 1) ≤ Prof.span thinParentProfile + 1) {j : ℕ} (hj : j = 1 ∨ j = 4) :
    (∀ hws : j * 4 + (w + 1) ≤ Prof.span thinParentProfile + 1,
        Incl w (j * 4) hw0 hws (Finset.univ.image (Prof.properCol thinParentProfile))
          (Finset.univ.image (Prof.properRow thinParentProfile))) ∧
      (∀ hws : (4 + 1 - j) * 4 + (w + 1) ≤ Prof.span thinParentProfile + 1,
        Incl w ((4 + 1 - j) * 4) hw0 hws
          ((Finset.univ.image (Prof.properRow thinParentProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol thinParentProfile)).map
            Fin.revPerm.toEmbedding)) := by
  subst hw
  rcases hj with rfl | rfl
  · exact ⟨fun hws => thinParent_incl_4 hw0 hws, fun hws => thinParent_inclT_16 hw0 hws⟩
  · exact ⟨fun hws => thinParent_incl_16 hw0 hws, fun hws => thinParent_inclT_4 hw0 hws⟩

theorem rowFive_chart_width : (Chart.mk thinOuter rowFive).ω.width = 1 := rowFive_width

/-- **`NonribbonThinIncl` at the chart `(rowFive, thinOuter)` with the composite as the mate.** -/
theorem thinParent_thinInclAt :
    NonribbonThinInclAt (Chart.mk thinOuter rowFive) 4 thinParentProfile 4 :=
  fun hw0 _ hj1 hjM hth =>
    thinParent_at_aux rowFive_chart_width hw0 (thinOuter_thin_cases hj1 hjM hth)

/-- **The hypotheses of `NonribbonThinIncl` hold at `(rowFive, thinOuter)` with the composite as the
mate, and its conclusion at the thin heads `1` and `4`.** -/
theorem thinParent_thinIncl :
    IsProperLegalOfPitch (Chart.mk thinOuter rowFive) 4 ∧
      (Chart.mk thinOuter rowFive).IsChartOf (Chart.mk thinOuter rowFive).parent ∧
      ¬ IsRibbon thinOuter ∧ IsConnectedSkew (Chart.mk thinOuter rowFive).parent ∧
      cellSchur (Chart.mk thinOuter rowFive).parent =
        cellSchur (Chart.mk thinOuter rowFive).parent ∧
      (Chart.mk thinOuter rowFive).parent = translate (0, -12) thinParentProfile.cells ∧
      span thinOuter = 4 + 1 ∧
      NonribbonThinInclAt (Chart.mk thinOuter rowFive) 4 thinParentProfile 4 :=
  ⟨⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, rowFive_legal⟩, rowFive_period⟩,
    ⟨0, SkewGluing.translate_zero.symm⟩, thinOuter_not_ribbon, thinParent_connected, rfl,
    thinParent_eq, thinOuter_span, thinParent_thinInclAt⟩

end SkewRestorationClock.Grid
