/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP3StripEnds.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairCoarse
import SkewRestorationClock.Strip.WordsPairP3Setting
import SkewRestorationClock.Windows.BordersWinSrc
import SkewRestorationClock.Windows.BordersWinCompComposite

/-!
# `StripEnds`, `SourceEnds` and `ChainSource` at the `p = 3`, `w = 1`, span `22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`).

For every `Windows.Setting 3 1 4 f p3Src p3Mate`, `Setting.stripEnds_of_isChartOf` applies with the
row `(8)`, the mark `markP3W1`, the source chart `(srcP3, markP3W1)` and, for the occurrence of the
source (start `6 = 2 p`, one cell of span `1`), the chart of a cell.  The coarse data are those of
`p3w1_uniform`.  Hence `p3_stripEnds`, `p3_sourceEnds`, `p3_chainSource`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell SkewRestorationClock.Domino PowerSeries

/-- The occurrence starts of a prime of span `4` in the source: only `6`. -/
theorem p3Src_occ_starts {f : Lambda} (O : ProfileOcc p3Src f 4) :
    ∀ i, i < O.r → O.a (i + 1) = 6 := by
  intro i hi
  have hc := O.flags.comp i hi
  have ei := O.e_eq i hi
  have ha1 : 1 ≤ O.a (i + 1) := cols_pos p3Src (O.flags.a_mem hi).1
  have hb : O.e i < Prof.span p3Src := rows_lt_span p3Src (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp p3Src
    (B := markP3W1.compose srcP3) p3Src_hv ha1 hb hc
  rw [ei] at hb hend hpos
  rw [p3Src_span] at hb
  have hU : UniqueKey (markP3W1.compose srcP3) 4 22 6 := by decide +kernel
  exact hU _ (by omega) ⟨ha1, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩

theorem row8_facts : IsConnectedSkew (skewOf [8] []) ∧ span (skewOf [8] []) = 8 ∧
    ∀ i, 1 ≤ i → i ≤ 8 → wordY (skewOf [8] []) i = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- **The strip shape of the source ends at the `p = 3`, `w = 1` pair.** -/
theorem p3_stripEnds {f : Lambda} (S : Windows.Setting 3 1 4 f p3Src p3Mate) :
    S.StripEnds (markP3W1.compose (skewOf [8] [])) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p3w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row8_facts
  have hF : IsConnectedSkew (markP3W1.compose srcP3) :=
    markP3W1_legal.isConnectedSkew_compose outers_connected.2.2.1
  obtain ⟨v, hv⟩ := p3Src_hv
  have hFP : cellProfile (markP3W1.compose srcP3) = ⟨18, p3Src⟩ :=
    cellProfile_compose_of_cells hF (t := -v) (eq_translate_symm hv)
  have hcd : ∀ D : Diagram, IsConnectedSkew D → span D ≤ 7 → CoarseData Hc Hc' D (span D) :=
    fun D hD hs => coarseData_of_lc hD (hLs D hD hs).1 (hLs D hD hs).2
  have hocc : ∀ k (hk : k < S.O₁.r), ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (S.O₁.flags.comp k hk)).cells = translate u (markP3W1.compose D) := by
    intro k hk
    have ha : S.O₁.a (k + 1) = 2 * 3 := by have := p3Src_occ_starts S.O₁ k hk; omega
    exact S.exists_composite_source hk markP3W1_legal markP3W1_period (by norm_num)
      outers_connected.2.2.1 (eq_translate_symm hv) (by omega) (by norm_num)
      (by rw [outers_span.2.2.1]; omega) (by rw [markP3W1_width]) ha
  refine S.stripEnds_of_isChartOf (ω := markP3W1) (R := skewOf [8] [])
    (F := markP3W1.compose srcP3) (N := 8) markP3W1_legal markP3W1_period (by norm_num)
    hR hspR hRrow hph hph' hσ hHc hσ' hHc' hF hFP ⟨srcP3, markP3W1⟩ rfl ⟨0, translate_zero.symm⟩
    outers_connected.2.2.1
    (by change 1 ≤ span srcP3 ∧ span srcP3 ≤ 8; rw [outers_span.2.2.1]; omega)
    (hcd _ outers_connected.2.2.1 (by rw [outers_span.2.2.1]))
    (fun k hk => ⟨(hocc k hk).choose, markP3W1⟩) (fun _ _ => rfl)
    (fun k hk => by
      obtain ⟨-, -, u, hu⟩ := (hocc k hk).choose_spec
      exact ⟨u, hu⟩)
    (fun k hk => (hocc k hk).choose_spec.1)
    (fun k hk => by
      have := (hocc k hk).choose_spec.2.1
      change 1 ≤ span (hocc k hk).choose ∧ span (hocc k hk).choose ≤ 8
      omega)
    (fun k hk => hcd _ (hocc k hk).choose_spec.1 (by
      have := (hocc k hk).choose_spec.2.1
      change span (hocc k hk).choose ≤ 7
      omega))

/-- **`SourceEnds` at the `p = 3`, `w = 1` pair.** -/
theorem p3_sourceEnds {f : Lambda} (S : Windows.Setting 3 1 4 f p3Src p3Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (p3_stripEnds S)

/-- **`ChainSource` at the `p = 3`, `w = 1` pair.** -/
theorem p3_chainSource {f : Lambda} (S : Windows.Setting 3 1 4 f p3Src p3Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (p3_sourceEnds S)

end SkewRestorationClock.Strip
