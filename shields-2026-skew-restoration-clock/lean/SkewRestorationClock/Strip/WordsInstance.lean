/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsClosed
import SkewRestorationClock.Strip.WordsLowP
import SkewRestorationClock.Strip.WordsPeriodLow
import SkewRestorationClock.Strip.WordsGridded

/-!
# A concrete instance of the word and board hypotheses of the wiring theorems

The case-(a) mark of the chart figure (`chartFigureInner`: pitch `3`, width `2`), the outer `(1, 1)`
(span `M = 2`), the row `(5)` (span `N = 5`) and `a = 1`.

`instance_words`: the word-level fields of `EndData` (legality, period, phases of the mark and of
its half-turn, connectedness, spans `M < N`, the row condition, `1 ≤ a < M`).
`instance_board`: the board `LH = bdL (ω ∘ R)` of the row strip (`m = 17`) satisfies the board
hypotheses of `free_action_final_strip_closed` at the window `a p`: padded inverse, `0 ∉ CH`,
`last ∉ IH`, the cut `a p + w + 1`, the window bound, and `LowEnds` against the left source strip
and the child strip (child through the same mark and row), `hspan`.

`instance_gridded`: the arithmetic fields of `free_action_final_strip_gridded` (`hl`, `hlN`, `hS1`
at the letter `S = 3`, `hmod`) and the ratio of the composite with itself, gridded in every range
(the gridded hypotheses when the child strip is the source strip).

The algebraic fields (`hσ`, `hσ'`, the coarse squares `hLc`, `hLc'`) are checked at a rational point
by `lean/_docs/lanes/StripWords/scripts/check_instance.py`; the fields that need the solution board
(`hD`, `hgrid`, `hloc`, `hnb`, `hfree`) are not exhibited.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

theorem instance_words : ∃ s t s' t' : ℕ, chartFigureInner.IsLegal ∧
    chartFigureInner.period = ((3 : ℕ) : ℤ) ∧ 2 ≤ 3 ∧ chartFigureInner.HasPhases s t ∧
    chartFigureInner.rotate.HasPhases s' t' ∧
    IsConnectedSkew (skewOf [1, 1] []) ∧ IsConnectedSkew (skewOf [5] []) ∧
    span (skewOf [1, 1] []) = 2 ∧ span (skewOf [5] []) = 5 ∧ 2 < 5 ∧
    (∀ i, 1 ≤ i → i ≤ 5 → wordY (skewOf [5] []) i = 0) ∧ 1 ≤ 1 ∧ 1 < 2 := by
  have hleg : chartFigureInner.IsLegal := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hlegr := MarkedInner.isLegal_rotate hleg
  obtain ⟨s2, t2, hph2⟩ := MarkedInner.IsLegal.exists_hasPhases hlegr
  obtain ⟨⟨hs02, -, ht02, -⟩, -⟩ := MarkedInner.HasPhases.facts hlegr hph2
  obtain ⟨s2', rfl⟩ := Int.eq_ofNat_of_zero_le hs02
  obtain ⟨t2', rfl⟩ := Int.eq_ofNat_of_zero_le ht02
  exact ⟨s', t', s2', t2', hleg, by decide +kernel, by norm_num, hph, hph2, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by decide +kernel,
    by norm_num, by norm_num⟩

theorem instance_board :
    let R5 := skewOf [5] []
    let S := chartFigureInner.compose R5
    IsPaddedInverse (mulMat (Prof.span (cellProfile S).2) jtSeries) (bdL S)
        (Finset.univ.image (Prof.properCol (cellProfile S).2))
        (Finset.univ.image (Prof.properRow (cellProfile S).2)) ∧
      (0 : Fin (Prof.span (cellProfile S).2 + 1)) ∉
        Finset.univ.image (Prof.properCol (cellProfile S).2) ∧
      Fin.last (Prof.span (cellProfile S).2) ∉
        Finset.univ.image (Prof.properRow (cellProfile S).2) ∧
      IsCut (bdL S) (1 * 3 + (chartFigureInner.width + 1)) ∧
      1 * 3 + (chartFigureInner.width + 1) ≤ Prof.span (cellProfile S).2 + 1 ∧
      LowEnds (Finset.univ.image (Prof.properCol (cellProfile S).2))
        (Finset.univ.image (Prof.properRow (cellProfile S).2)) chartFigureInner 3 R5 ∧
      Prof.span (cellProfile S).2 ≤ Prof.span (cellProfile S).2 := by
  intro R5 S
  have hleg : chartFigureInner.IsLegal := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hp : chartFigureInner.period = ((3 : ℕ) : ℤ) := by decide +kernel
  have hR : IsConnectedSkew R5 := by decide +kernel
  have hspR : span R5 = 5 := by decide +kernel
  have hRrow : ∀ i, 1 ≤ i → i ≤ 5 → wordY R5 i = 0 := by decide +kernel
  obtain ⟨hL, h0, hl⟩ := bdL_facts S
  have hsp := strip_span hleg hp hR
  rw [hspR] at hsp
  have hw : chartFigureInner.width = 2 := by decide +kernel
  have hcut := (strip_cuts hleg hp (by norm_num) hR hspR hRrow (a := 1) (by norm_num)
    (by norm_num)).2
  refine ⟨hL, h0, hl, hcut, ?_, lowEnds_composite hleg hp (by norm_num) hph hR hR, le_rfl⟩
  rw [hsp, hw]; norm_num

theorem gridded_ratio_self (p n : ℕ) (Γ : LambdaField⟦X⟧) (h : constantCoeff Γ ≠ 0) :
    GriddedBelow p n (Γ * Γ⁻¹) := by
  intro k _ hk
  rw [PowerSeries.mul_inv_cancel _ h, PowerSeries.coeff_one]
  have : k ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero p)
  simp [this]

theorem instance_gridded :
    (1 ≤ 1 ∧ 1 ≤ 5 ∧ 1 * 3 ≤ ((3 : ℕ+) : ℕ) ∧ 3 ∣ 17 - 1 * 3 - 2) ∧
    ∀ n, GriddedBelow 3 n (gammaPair (chartFigureInner.compose (skewOf [5] [])) *
      (gammaPair (chartFigureInner.compose (skewOf [5] [])))⁻¹) := by
  refine ⟨⟨le_rfl, by norm_num, by norm_num, by norm_num⟩, fun n => ?_⟩
  exact gridded_ratio_self 3 n _ (by rw [constantCoeff_gammaPair]; exact one_ne_zero)

end SkewRestorationClock.Strip
