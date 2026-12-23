/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.PaperFinal
import SkewRestorationClock.Cell.N17BothChart
import SkewRestorationClock.Cell.N17SplitRest

/-!
# The hypothesis `δ_s ≠ 0` of `lem:neighbors` at the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:neighbors`).

The pair is `p = 3`, `w = 2`, `M = 5`: the source `n17Mate` over a ribbon outer of span `5`
(`n17_chart`), the mate `n17Partner`, the spanning head `s₀ = 2`.  `n17_delta_nonzero`: the series
`W` has nonzero constant term, and for every head split matching the actual heads `δ_3 ≠ 0` (at
the window `9` the plain mate corner is zero and the turned one is not), so the hypothesis of
`lem:neighbors` is satisfied at `s = 3` and the statements `LemTransverseActual`,
`LemNeighborsActual` are not vacuous there.  The deviations of this pair are not known to be
nonzero.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

set_option maxHeartbeats 2000000 in
-- the profile boards of `n17Mate` and `n17Partner` unfold through several layers
theorem n17_delta_nonzero :
    let L := n17x_hm ▸ Prof.properPaddedInverse n17Partner
    let m := Prof.span n17Mate
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
      fun j => Operators.blk (projOp m L jtSeries) (j * 3) (j * 3) (2 + 1)
    let Bm : ℕ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
      fun j => Operators.blk (projOp m (antiT L) jtSeries) (j * 3) (j * 3) (2 + 1)
    constantCoeff W ≠ 0 ∧ ∀ S : HeadSplit 2 W 5,
      S.A = Bp 2 - (corner (Bp 2) / constantCoeff W) • E0 2 W →
      (∀ j, 1 ≤ j → j < 5 → S.Bp j = Bp j ∧ S.Bm j = Bm j) → S.delta 3 ≠ 0 := by
  intro L m W Bp Bm
  have hwin : ∀ i, i < 5 → i * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := fun i hi => by
    rw [n17Mate_span]; omega
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner n17Mate n17Partner n17Schur n17x_hm (by norm_num)
    (hwin 2 (by norm_num)) (n17Partner_corner6 n17x_hm)
  have hsrc := fun i hi1 (hi : i < 5) CF IF h => n17x_hsrcIncl hi1 (by omega) (hwin i hi) CF IF h
  obtain ⟨hW, -⟩ := Domino.split_facts_of_pair n17Mate n17Partner n17Schur (M := 5) (p := 3)
    (w := 2) (by norm_num) (by rw [n17Mate_span]) n17x_heights n17x_heights' n17x_hm
    (by norm_num) hwin hconjF hconjH hsrc (s₀ := 2) (by norm_num) (by norm_num)
    (n17Partner_corner6 n17x_hm)
  refine ⟨hW, fun S hSA hSB hδ => ?_⟩
  obtain ⟨hlP, hlM⟩ := Domino.split_lam_of_pair n17Mate n17Partner n17Schur (M := 5) (p := 3)
    (w := 2) (by norm_num) (by rw [n17Mate_span]) n17x_heights n17x_heights' n17x_hm hwin
    (s₀ := 2) S hSA hSB 3 (by norm_num) (by norm_num)
  obtain ⟨hz, hnz⟩ := n17y_corners
  have h1 := blk_cast_eq_zero n17Partner n17Mate n17x_hm hz
  have h2 := blk_cast_turn_ne_zero n17Partner n17Mate n17x_hm hnz
  have hlam : S.lamP 3 = S.lamM 3 := by
    have : S.lamP 3 - S.lamM 3 = 0 := hδ
    exact sub_eq_zero.mp this
  apply h2
  rw [← hlM, ← hlam, hlP]
  exact h1

set_option maxHeartbeats 2000000 in
-- the profile boards of `n17Mate` and `n17Partner` unfold through several layers
/-- The mate `n17Partner` has a spanning internal head: the plain corner at the window `6`. -/
theorem n17_not_noSpan (w' : ℕ) (hw' : w' = 2)
    (h : ∀ t, 1 ≤ t → t < 5 →
      Operators.blk (n17x_hm ▸ Prof.properPaddedInverse n17Partner) (t * 3) (t * 3) (w' + 1) 0
          (Fin.last w') = 0 ∧
        Operators.blk (antiT (n17x_hm ▸ Prof.properPaddedInverse n17Partner)) (t * 3) (t * 3)
          (w' + 1) 0 (Fin.last w') = 0) : False := by
  subst hw'
  exact n17Partner_corner6 n17x_hm (h 2 (by norm_num) (by norm_num)).1

set_option maxHeartbeats 2000000 in
-- the profile boards of `n17Mate` and `n17Partner` unfold through several layers
/-- **`prop:spanning` and `prop:ribbon-outer` at the `N = 17` pair**: the chart `(D, ω)` of the
source is proper legal of pitch `3` over a ribbon outer of span `5`, the mate `n17Partner` has a
spanning internal head (the plain corner at the window `6`), so the inclusions at every internal
head hold (`ribbonSelInclSpanning_final`), and `n17Partner` has exactly two varying labeled residues
modulo `3` and a proper legal chart of pitch `3` of the same width and outer span
(`propRibbonOuter_final`). -/
theorem n17_paper_instances : ∃ χ : Chart, IsProperLegalOfPitch χ 3 ∧ χ.IsChartOf n17Mate.cells ∧
    IsRibbon χ.D ∧ χ.ω.width = 2 ∧ span χ.D = 5 ∧
    (∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span n17Partner + 1,
      Domino.SelInclConcl n17Partner χ.ω.width 3 4 hw0) ∧
    Ribbon.PitchConclusion n17Mate.cells χ 3 n17Partner.cells := by
  obtain ⟨χ, hχ, hF, hD, hw, hM⟩ := n17_chart
  have hwpos : 0 < χ.ω.width := by rw [hw]; norm_num
  have hwin : 1 * 3 + 3 ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have hcor := n17Partner_corner6 n17x_hm
  refine ⟨χ, hχ, hF, hD, hw, hM, fun hw0 => ?_, ?_⟩
  · refine Domino.ribbonSelInclSpanning_final n17Mate.cells χ 3 hχ hF hD n17Mate 0
      SkewGluing.translate_zero.symm n17Partner n17Schur (M' := 4) (by rw [hM]) hw0 hwpos
      n17x_hm ?_
    intro hns
    exact n17_not_noSpan χ.ω.width hw (fun t h1 h2 => hns t h1 (by rw [hM]; exact h2))
  · exact Domino.propRibbonOuter_final n17Mate.cells χ 3 hχ hF hD n17Partner.cells
      n17Partner.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact n17Schur.symm)

end SkewRestorationClock.Cell
