/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartSourceAny.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.NoLaterRowsSource
import SkewRestorationClock.Cell.TwoStartsChart

/-!
# The strip statements for a chart source with any number of rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`: initial positive rows at the internal heads, no later input on the positive rows).

`chart_rows_initial_any` and `chart_noLaterRows_any` are `Cell.chart_source_rows_initial` and
`Cell.chart_source_noLaterRows` for a profile `PF : Profile n` of any index; the proofs use only the
equation `cellProfile (ω ∘ D) = ⟨n, PF⟩`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino PowerSeries Matrix

theorem chart_rows_initial_any {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile n)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) :
    (∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ j' : Fin (χ.ω.width + 1),
      Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (j * p) (j * p)
        (χ.ω.width + 1) i j' =
      Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0
        (χ.ω.width + 1) i j') ∧
    (∀ i : Fin (χ.ω.width + 1), i ≠ 0 → ∀ j' : Fin (χ.ω.width + 1),
      Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (j * p) (j * p) (χ.ω.width + 1) i j' =
      Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        0 0 (χ.ω.width + 1) i j') := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  obtain ⟨⟨hD, hc, hcE, hω⟩, hper⟩ := hχ
  have hper' : χ.ω.period = p := by
    have : (χ.ω.period : ℤ) = p := hper
    exact_mod_cast this
  have hB : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have e : cellProfile (χ.ω.compose χ.D) = ⟨n, PF⟩ := by
    obtain ⟨t, ht⟩ := hF
    have h1 : cellProfile (χ.ω.compose χ.D) = cellProfile F := by
      rw [ht]; exact (cellProfile_translate hB t).symm
    rw [h1, hFeq]; exact cellProfile_translate_cells PF v
  have hMpos : 0 < span χ.D + 1 := by omega
  have hstrip := lem_strip (ω := χ.ω) (R := rowOuter (span χ.D + 1) hMpos) (A := χ.D) (p := p)
    (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hD (rowOuter_connected _ _) rfl
    (span_rowOuter _ _) (Nat.lt_succ_self _) (fun i h1 _ => wordY_rowOuter _ _ i h1)
  obtain ⟨l, l', c, hl0, hl0', hstripP, hstripT, -, -, -, -, ⟨s, t, hph, -⟩⟩ := hstrip
  refine ⟨?_, ?_⟩
  · have h := source_rows_initial (ω := χ.ω) (p := p) (R := rowOuter (span χ.D + 1) hMpos)
      (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hph hD (rowOuter_connected _ _) rfl
      (span_rowOuter _ _) (Nat.lt_succ_self _) (fun i h1 _ => wordY_rowOuter _ _ i h1) hl0
      hstripP hj1 hjM
    unfold bdL at h
    generalize cellProfile (χ.ω.compose χ.D) = Q at h e
    subst e
    exact h
  · have h := source_rows_initial_turn (ω := χ.ω) (p := p) (R := rowOuter (span χ.D + 1) hMpos)
      (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hph hD (rowOuter_connected _ _) rfl
      (span_rowOuter _ _) (Nat.lt_succ_self _) (fun i h1 _ => wordY_rowOuter _ _ i h1) hl0'
      hstripT hj1 hjM
    unfold bdL at h
    generalize cellProfile (χ.ω.compose χ.D) = Q at h e
    subst e
    exact h

theorem chart_noLaterRows_any {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n : ℕ} (PF : Profile n)
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {j : ℕ} (hjM : j < span χ.D) :
    NoLaterRows (Prof.span PF) χ.ω.width (j * p) (Prof.properPaddedInverse PF) ∧
      NoLaterRows (Prof.span PF) χ.ω.width (j * p) (antiT (Prof.properPaddedInverse PF)) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  obtain ⟨⟨hD, hc, hcE, hω⟩, hper⟩ := hχ
  have hper' : χ.ω.period = p := by
    have : (χ.ω.period : ℤ) = p := hper
    exact_mod_cast this
  have e : cellProfile (χ.ω.compose χ.D) = ⟨n, PF⟩ := by
    obtain ⟨t, ht⟩ := hF
    have hB : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
    have h1 : cellProfile (χ.ω.compose χ.D) = cellProfile F := by
      rw [ht]; exact (cellProfile_translate hB t).symm
    rw [h1, hFeq]; exact cellProfile_translate_cells PF v
  have hMpos : 0 < span χ.D + 1 := by omega
  have hstrip := lem_strip (ω := χ.ω) (R := rowOuter (span χ.D + 1) hMpos) (A := χ.D) (p := p)
    (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hD (rowOuter_connected _ _) rfl
    (span_rowOuter _ _) (Nat.lt_succ_self _) (fun i h1 _ => wordY_rowOuter _ _ i h1)
  obtain ⟨l, l', c, hl0, hl0', hstripP, hstripT, -, -, -, -, ⟨s, t, hph, -⟩⟩ := hstrip
  have h := composite_noLaterRows (ω := χ.ω) (p := p) (R := rowOuter (span χ.D + 1) hMpos)
    (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hD (rowOuter_connected _ _) rfl
    (span_rowOuter _ _) (Nat.le_succ _) (fun i h1 _ => wordY_rowOuter _ _ i h1) hl0 hl0'
    hstripP hstripT hjM
  unfold bdL at h
  generalize cellProfile (χ.ω.compose χ.D) = Q at h e
  subst e
  exact h

end SkewRestorationClock.Grid
