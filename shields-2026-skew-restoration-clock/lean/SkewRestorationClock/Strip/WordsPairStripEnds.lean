/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPairCoarse
import SkewRestorationClock.Strip.WordsPairP4M6Equal
import SkewRestorationClock.Windows.BordersWinSrc
import SkewRestorationClock.Windows.BordersWinCompComposite

/-!
# `StripEnds`, `SourceEnds` and `ChainSource` at the `p = 4`, `w = 1`, span `25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`).

For every `Windows.Setting 4 1 5 f m6Src m6Mate`, `Setting.stripEnds_of_isChartOf` applies with the
row `(7)`, the mark `markP4W1`, the source chart `(m6SrcOuter, markP4W1)` and, for each occurrence
of the source (starts `8`, `16`, grid positions `2 p`, `4 p`; one cell of span `1`), the chart of a
cell.  The coarse data are those of `p4w1_uniform`, with `l'` from the padded inverse of the
half-turned square.  Hence `m6_stripEnds`, `m6_sourceEnds`, `m6_chainSource`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell SkewRestorationClock.Domino PowerSeries

/-- The occurrence starts of a prime of span `5` in the source are `8` and `16`. -/
theorem m6Src_occ_starts {f : Lambda} (O : ProfileOcc m6Src f 5) :
    ∀ i, i < O.r → O.a (i + 1) = 8 ∨ O.a (i + 1) = 16 := by
  intro i hi
  have hc := O.flags.comp i hi
  have ei := O.e_eq i hi
  have ha1 : 1 ≤ O.a (i + 1) := cols_pos m6Src (O.flags.a_mem hi).1
  have hb : O.e i < Prof.span m6Src := rows_lt_span m6Src (posComp_b hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp m6Src
    (B := markP4W1.compose m6SrcOuter) m6Src_hv ha1 hb hc
  rw [ei] at hb hend hpos
  rw [m6Src_span] at hb
  have hU : ∀ a < 25, (1 ≤ a ∧ heightB (markP4W1.compose m6SrcOuter) (a - 1) = 1 ∧
      heightB (markP4W1.compose m6SrcOuter) (a + 5) = 1 ∧
      ∀ j < a + 5, a ≤ j → 2 ≤ heightB (markP4W1.compose m6SrcOuter) j) → a = 8 ∨ a = 16 := by
    decide +kernel
  exact hU _ (by omega) ⟨ha1, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩

theorem row7_facts : IsConnectedSkew (skewOf [7] []) ∧ span (skewOf [7] []) = 7 ∧
    ∀ i, 1 ≤ i → i ≤ 7 → wordY (skewOf [7] []) i = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- **The strip shape of the source ends at the `N = 25` pair.** -/
theorem m6_stripEnds {f : Lambda} (S : Windows.Setting 4 1 5 f m6Src m6Mate) :
    S.StripEnds (markP4W1.compose (skewOf [7] [])) := by
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', hσ, hσ', hHc, hHc', hLs⟩ := p4w1_uniform
  obtain ⟨hR, hspR, hRrow⟩ := row7_facts
  have hF : IsConnectedSkew (markP4W1.compose m6SrcOuter) :=
    markP4W1_legal.isConnectedSkew_compose m6_outers.1
  obtain ⟨v, hv⟩ := m6Src_hv
  have hFP : cellProfile (markP4W1.compose m6SrcOuter) = ⟨16, m6Src⟩ :=
    cellProfile_compose_of_cells hF (t := -v) (eq_translate_symm hv)
  have hcd : ∀ D : Diagram, IsConnectedSkew D → span D ≤ 6 → CoarseData Hc Hc' D (span D) :=
    fun D hD hs => coarseData_of_lc hD (hLs D hD hs).1 (hLs D hD hs).2
  have hocc : ∀ k (hk : k < S.O₁.r), ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (S.O₁.flags.comp k hk)).cells = translate u (markP4W1.compose D) := by
    intro k hk
    obtain ⟨a, ha⟩ : ∃ a, S.O₁.a (k + 1) = a * 4 ∧ (a = 2 ∨ a = 4) := by
      rcases m6Src_occ_starts S.O₁ k hk with h | h
      · exact ⟨2, by omega, Or.inl rfl⟩
      · exact ⟨4, by omega, Or.inr rfl⟩
    exact S.exists_composite_source hk markP4W1_legal markP4W1_period (by norm_num)
      m6_outers.1 (eq_translate_symm hv) (by omega) (by norm_num)
      (by rw [m6_outers.2.2.1]; omega) (by rw [markP4W1_width]) ha.1
  refine S.stripEnds_of_isChartOf (ω := markP4W1) (R := skewOf [7] [])
    (F := markP4W1.compose m6SrcOuter) (N := 7) markP4W1_legal markP4W1_period (by norm_num)
    hR hspR hRrow hph hph' hσ hHc hσ' hHc' hF hFP ⟨m6SrcOuter, markP4W1⟩ rfl
    ⟨0, translate_zero.symm⟩ m6_outers.1
    (by change 1 ≤ span m6SrcOuter ∧ span m6SrcOuter ≤ 7; rw [m6_outers.2.2.1]; omega)
    (hcd _ m6_outers.1 (by rw [m6_outers.2.2.1]))
    (fun k hk => ⟨(hocc k hk).choose, markP4W1⟩) (fun _ _ => rfl)
    (fun k hk => by
      obtain ⟨-, -, u, hu⟩ := (hocc k hk).choose_spec
      exact ⟨u, hu⟩)
    (fun k hk => (hocc k hk).choose_spec.1)
    (fun k hk => by
      have := (hocc k hk).choose_spec.2.1
      change 1 ≤ span (hocc k hk).choose ∧ span (hocc k hk).choose ≤ 7
      omega)
    (fun k hk => hcd _ (hocc k hk).choose_spec.1 (by
      have := (hocc k hk).choose_spec.2.1
      change span (hocc k hk).choose ≤ 6
      omega))

/-- **`SourceEnds` at the `N = 25` pair.** -/
theorem m6_sourceEnds {f : Lambda} (S : Windows.Setting 4 1 5 f m6Src m6Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (m6_stripEnds S)

/-- **`ChainSource` at the `N = 25` pair.** -/
theorem m6_chainSource {f : Lambda} (S : Windows.Setting 4 1 5 f m6Src m6Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (m6_sourceEnds S)

end SkewRestorationClock.Strip
