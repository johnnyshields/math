/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.HeadLayoutAssembly
import SkewRestorationClock.Domino.FreeHeadsInstances
import SkewRestorationClock.Domino.CellSandwichInstances
import SkewRestorationClock.Cell.N20bUnique
import SkewRestorationClock.Grid.ThinInclInstances
import SkewRestorationClock.Windows.BordersWinClosingL2

/-!
# `NonribbonHeadLayoutP` at the held charts, from the two route inputs at one mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Admitting a mark on a single copy» (`prop:admission`).

`HeadLayoutAt n χ p H` is the conclusion of `NonribbonHeadLayoutP` (`Grid/CoveredHeadRepair`) at
one chart `χ`, one pitch `p`, one connected mate `H` and every profile `PH` of `H`:
a family `large` of intervals, every head of which is `CoveredHeadAtP`, and `Cell.FirstHeadBetween`
at every internal head outside all intervals.

`headLayoutAt_of_inputs_at`: the restriction of `nonribbon_headLayoutP_of_inputs` to one chart and
one mate.  The universal inputs are replaced by their instances at `H`: `CellSandwich` at every
profile of `H` and `FreeHeadsBetweenAt H p w (span χ.D)`; the covered clause is
`covered_of_mate_component` and the free clause is `FreeHeadsBetweenAt`.

Instances (`p = 3`, `w = 2`, `E = pairMark.E`, `n` the card of the source):

* the chart `(b20OuterP, pairMark)` of `b20Partner` with the mate `b20Mate`
  (`b20_layout_partnerSrc`), and the chart `(b20OuterM, pairMark)` of `b20Mate` with the mate
  `b20Partner` (`b20_layout_mateSrc`): outer span `6`, intervals `(3, 1)` resp. `(2, 1)`;
* the chart `(l2OuterS, pairMark)` of `l2Src` with the mate `l2Mate` (`l2_layout`): outer span `5`,
  the interval `(1, 2)` of the noncell component `[3, 11]`, the free head `4`.

The outers `n17OuterM`, `n17OuterP` are ribbons, so `n17Mate` and `n17Partner` are not instances of
`NonribbonHeadLayoutP`; `FreeHeadsBetweenAt` and `CellSandwich` hold there
(`Domino/FreeHeadsInstances`, `Domino/CellSandwichInstances`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words
  SkewRestorationClock.Strip

/-- **The conclusion of `NonribbonHeadLayoutP` at one chart, one pitch and one mate.** -/
def HeadLayoutAt (n : ℕ) (χ : Chart) (p : ℕ) (H : Diagram) : Prop :=
  ∃ large : ℕ → ℕ → Prop,
    (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAtP n χ.ω.E H p χ.ω.width j) ∧
    ∀ j, 1 ≤ j → j < span χ.D → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
        ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
          (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
          Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws

/-- **`HeadLayoutAt` from the two route inputs at one mate.** -/
theorem headLayoutAt_of_inputs_at {n : ℕ} {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hn : F.card = n)
    {H : Diagram} (hH : IsConnectedSkew H)
    (hC : ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      CellSandwich χ.ω.E PH.cells p χ.ω.width)
    (hB : FreeHeadsBetweenAt H p χ.ω.width (span χ.D)) (hS : cellSchur H = cellSchur F) :
    HeadLayoutAt n χ p H := by
  refine ⟨fun a l => LargeMateComp H p χ.ω.width a l, ?_,
    fun j hj1 hjM hfree {r} PH v hHeq hw0 hws hbm =>
      hB j hj1 hjM hfree PH v hHeq hw0 hws hbm⟩
  intro a l hl j haj hjl
  obtain ⟨r, PH, v, hHeq, A, B, h0, hlarge, hAa, hBb⟩ := hl
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : m = r + 1 := by
    have h1 : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
    have h2 : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
    have := numRows_eq_of_cellSchur_eq hH hFc hS
    omega
  subst hrows
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  obtain ⟨t, ht⟩ := hF
  have hPF : PF.cells = translate (-u + t) χ.parent := by
    rw [eq_translate_symm hFeq, ht, translate_translate_eq]
  obtain ⟨a', l', hl1, hA', hB', hcov⟩ := covered_of_mate_component hχ rfl hPF hSch
    (hC PH v hHeq) h0 hlarge
  have hpp : 0 < p := by
    obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data ⟨t, ht⟩
    omega
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right hpp (by rw [← hAa, hA'])
  have hll : l = l' := by
    have : (a + l) * p = (a' + l') * p := by
      have := hBb.symm.trans hB'
      omega
    have := Nat.eq_of_mul_eq_mul_right hpp this
    omega
  subst haa; subst hll
  have hcard : χ.parent.card = n := by
    rw [← hn, ht, card_translate]
  have := coveredHeadAtP_translate PH.isConnectedSkew_cells v (hcov j haj hjl)
  rw [hcard] at this
  rwa [← hHeq] at this

/-! ### `N = 20`: the charts of `b20Partner` and `b20Mate` -/

/-- The chart of the mate. -/
def b20ChartM : Chart := ⟨Cell.b20OuterM, pairMark⟩

theorem b20ChartM_proper : IsProperLegalOfPitch b20ChartM 3 :=
  ⟨⟨Cell.b20OuterM_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    change pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem b20Mate_chartOf : b20ChartM.IsChartOf Cell.b20Mate.cells := by
  obtain ⟨v, hv⟩ := b20Mate_hv
  exact ⟨-v, eq_translate_symm hv⟩

theorem b20OuterM_not_ribbon : ¬ IsRibbon Cell.b20OuterM :=
  notRibbon_of_exists _ (by decide +kernel)

/-- **`NonribbonHeadLayoutP` at the chart of `b20Partner` and the mate `b20Mate`**, every profile
of the mate. -/
theorem b20_layout_partnerSrc :
    HeadLayoutAt Cell.b20Partner.cells.card Cell.b20ChartP 3 Cell.b20Mate.cells :=
  headLayoutAt_of_inputs_at Cell.b20ChartP_proper Cell.b20Partner_chartOf rfl
    Cell.b20Mate.isConnectedSkew_cells
    (fun PH v h => b20Mate_cellSandwich PH v h _)
    (by
      change FreeHeadsBetweenAt _ 3 pairMark.width (span Cell.b20OuterP)
      rw [pairMark_width, b20OuterP_span]
      exact b20Mate_freeHeads)
    (by rw [cellSchur_cells, cellSchur_cells]; exact Cell.b20Schur)

/-- **`NonribbonHeadLayoutP` at the chart of `b20Mate` and the mate `b20Partner`**, every profile
of the mate. -/
theorem b20_layout_mateSrc :
    HeadLayoutAt Cell.b20Mate.cells.card b20ChartM 3 Cell.b20Partner.cells :=
  headLayoutAt_of_inputs_at b20ChartM_proper b20Mate_chartOf rfl
    Cell.b20Partner.isConnectedSkew_cells
    (fun PH v h => b20Partner_cellSandwich PH v h _)
    (by
      change FreeHeadsBetweenAt _ 3 pairMark.width (span Cell.b20OuterM)
      rw [pairMark_width, b20OuterM_span]
      exact b20Partner_freeHeads)
    (by rw [cellSchur_cells, cellSchur_cells]; exact Cell.b20Schur.symm)

/-! ### The `l = 2` pair -/

/-- **The free heads of `l2Mate`**: the heads `1, 2, 3` lie in the interval `(1, 2)` of the
component `[3, 11]`; the head `4` is free. -/
theorem l2Mate_freeHeads : FreeHeadsBetweenAt l2Mate.cells 3 2 5 := by
  intro j hj1 hj5 hfree r PH v hH hw0 hws hbm
  have hsp : Prof.span PH = Prof.span l2Mate := by
    rw [l2Mate_span]; omega
  have hlarge : LargeMateComp l2Mate.cells 3 2 1 2 :=
    ⟨8, l2Mate, 0, (translate_zero).symm, 3, 11, l2Mate_comp, by norm_num, by norm_num,
      by norm_num⟩
  have hj : j = 4 := by
    by_contra hne
    exact hfree 1 2 hlarge ⟨by omega, by omega⟩
  subst hj
  refine firstHeadBetween_of_flags l2Mate PH v hH hsp hbm hw0 hws ?_
  rw [l2Mate_rows, l2Mate_cols]
  decide +kernel

/-- The chart of the source. -/
def l2ChartS : Chart := ⟨l2OuterS, pairMark⟩

theorem l2Src_chartOf : l2ChartS.IsChartOf l2Src.cells := by
  obtain ⟨v, hv⟩ := l2Src_hv
  exact ⟨-v, eq_translate_symm hv⟩

/-- **`NonribbonHeadLayoutP` at the chart of `l2Src` and the mate `l2Mate`**, every profile of the
mate: the covered interval `(1, 2)` is that of the noncell component, the head `4` is free. -/
theorem l2_layout : HeadLayoutAt l2Src.cells.card l2ChartS 3 l2Mate.cells :=
  headLayoutAt_of_inputs_at l2ChartS_proper l2Src_chartOf rfl l2Mate.isConnectedSkew_cells
    (fun PH v h => cellSandwich_of_composite_profile l2OuterM_connected l2Mate_composite PH v h _)
    (by
      change FreeHeadsBetweenAt _ 3 pairMark.width (span l2OuterS)
      rw [pairMark_width, l2OuterS_span]
      exact l2Mate_freeHeads)
    (by rw [cellSchur_cells, cellSchur_cells]; exact l2Schur)

end SkewRestorationClock.Domino
