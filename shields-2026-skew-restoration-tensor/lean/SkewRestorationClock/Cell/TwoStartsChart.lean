/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsFromSource
import SkewRestorationClock.Cell.TwoStartsWindow
import SkewRestorationClock.Cell.TwoStartsBoardCut
import SkewRestorationClock.Cell.TwoStartsSrcRows
import SkewRestorationClock.Cell.FreeStopProfiles
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Strip.WordsStripBelow
import SkewRestorationClock.Statements.Setting

/-!
# `lem:two-starts` on the actual boards of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`: "If both first heads start cells, `π Δ_+|_{R_0} = 0`").

The setting is that of the paper: a proper legal chart `χ` of pitch `p` and width `w` of a source
`F` with the profile `PF` (`F` a translate of `PF.cells`), whose outer `χ.D` is any connected outer
(not only a ribbon), and a Schur mate with a board `L` of the same square and the same terminal
value (`chi_of_profile_pair`: the proper board of any connected Schur mate of the source).  Both
first heads start cells: `R₁` is a cell read of the plain board at the component `[p, 2 p + w]`,
`R₂` a cell read of the turned board starting at `p`.

* `chart_source_rows_initial`: for `1 ≤ j < M`, the rows `i ≥ 1` of the head block of the proper
  board of the source at the window `j p` are those at the window `0`, in both reads: `lem:strip`
  over a row outer of span `M + 1` (`Strip.lem_strip`) and `Strip.source_rows_initial`; no cut of
  the source at `j p` is used.
* `chart_source_cut_w1`: the source board and its turn have the cut at `w + 1`
  (`Grid.chart_source_end_cuts_of_lt`); by cut transfer so does the mate board.
* `lem_two_starts_chart`: from these, `lem_two_starts_of_cells_source` gives
  `π Δ_+|_{R_0} = 0`.  The cuts of the source at `p` and `2 p + w + 1` are the cut transfer from the
  mate, the first rows of the source heads need not be fixed, and the initial head of the mate is
  that of the cell by `cell_first_head_eq_window` from the first-window flags.  The outer span
  satisfies `M ≥ 3`, since the component `[p, 2 p + w]` ends before the last position of the board.
* `lem_two_starts_chart_mate`: the same with the mate the proper board of a profile `PH` with the
  same Schur function (`hS`) and the same span; the terminal value is `chi_of_profile_pair`.

Remaining inputs: the end heads `E` (`EndHeads`: `T^σ = (A^{-σ})^*` and the paired end equalities
`π (Δ_+ + Δ_-)|_{R_0} = 0`) and their identification with the proper heads of the cell (`hA`, `hT`,
`hA'`, `hT'`); the first-window flags of the two components (`hC`, `hI`, `hCt`, `hIt`); the
equality of the selections of the two cells (`hCY`, `hIY`, `hCYt`, `hIYt`: both are translates of
one `K`).  These are the content of `lem:windows`.  The cuts of the cell after `w` and before `p`
are derived (`compInv_cuts_of_board`) from the board cuts at `w + 1` and `p` and the flags.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Windows Matrix PowerSeries Finset

/-- A chart of a translate of `PF.cells` is a chart of `PF.cells`. -/
theorem isChartOf_cells {F : Diagram} {χ : Chart} (hF : χ.IsChartOf F) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) : χ.IsChartOf PF.cells := by
  obtain ⟨t, ht⟩ := hF
  refine ⟨-v + t, ?_⟩
  have h1 : PF.cells = translate (-v) F := by
    rw [hFeq, Windows.translate_translate_eq, neg_add_cancel, translate_zero]
  rw [h1, ht, Windows.translate_translate_eq]

/-- **The rows `i ≥ 1` of the head block of a chart source at the window `j p` are those at the
window `0`, in both reads** (`lem:strip`, `1 ≤ j < M`). -/
theorem chart_source_rows_initial {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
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
  have e : cellProfile (χ.ω.compose χ.D) = ⟨r + 1, PF⟩ := by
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

/-- **The proper board of a chart source and its turn have the cut at `w + 1`.** -/
theorem chart_source_cut_w1 {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) :
    IsCut (Prof.properPaddedInverse PF) (χ.ω.width + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) (χ.ω.width + 1) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  have hN : SkewGluing.span PF.cells = (span χ.D - 1 + 1) * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
    congr 2; omega
  exact (chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 (isChartOf_cells hF PF v hFeq)
    hχ.2 rfl hp (by omega) hwp hN).1

/-- **`lem:two-starts` on the actual boards of a chart source and a mate board.**  See the module
docstring; `hχ` is the equality of the terminal values of the source and mate boards (a Schur
mate). -/
theorem lem_two_starts_chart {F : Diagram} {χ : Chart} {p : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {m : ℕ} (hm : Prof.span PF = m) {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} {g₁ y₁ g₂ y₂ : Fin (m + 1)} {w : ℕ}
    {W : LambdaField⟦X⟧} (hwid : χ.ω.width = w)
    (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (R₂ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₂ y₂ p w W)
    (E : EndHeads LambdaField w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP jtSeries L g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP jtSeries L g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP jtSeries (antiT L) y₂.rev g₂.rev) (y₂.rev + p) hs2')
    (hCY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₂ y₂).erase y₂)
    (hCYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase y₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase y₂.rev)
    (hIYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase g₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase g₂.rev)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g₁ : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g₁ : ℕ) + c ∈ posSet I))
    (hCt : ∀ c, 1 ≤ c → c < p → (c ∈ posSet (I.map Fin.revPerm.toEmbedding) ↔
      (y₂.rev : ℕ) + c ∈ posSet (I.map Fin.revPerm.toEmbedding)))
    (hIt : ∀ c, c < p → (c ∈ posSet (C.map Fin.revPerm.toEmbedding) ↔
      (y₂.rev : ℕ) + c ∈ posSet (C.map Fin.revPerm.toEmbedding)))
    (hχ : coeff m (valueV m (hm ▸ Prof.properPaddedInverse PF) jtSeries) =
      coeff m (valueV m L jtSeries)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  subst hwid
  subst hm
  have hwp := R₁.hwp
  have hy1 := R₁.hy
  have hLast : (y₁ : ℕ) ≠ Prof.span PF := by
    intro h
    apply R₁.last_not_row
    have hyI := R₁.comp.hy
    have : y₁ = Fin.rev 0 := Fin.ext (by simp [h])
    rwa [this] at hyI
  have hy1m := y₁.2
  have hM3 : 2 < span χ.D := by
    obtain ⟨hspanF, -, hM, hp, hwp'⟩ := hχp.span_data hF
    have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
      rw [← hspanF, hFeq, SkewGluing.span_translate]
      unfold Prof.span
      exact (Prof.span_cells (P := PF)).symm
    by_contra hcon
    have : span χ.D * p ≤ 2 * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨hr1, hr1'⟩ := chart_source_rows_initial hχp hF PF v hFeq (j := 1) le_rfl (by omega)
  obtain ⟨hr2, hr2'⟩ := chart_source_rows_initial hχp hF PF v hFeq (j := 2) (by omega) hM3
  obtain ⟨hc1, hc2⟩ := chart_source_cut_w1 hχp hF PF v hFeq
  rw [one_mul] at hr1 hr1'
  rw [two_mul] at hr2 hr2'
  have hH : IsPaddedInverse (mulMat (Prof.span PF) (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R₁.inv; rwa [toep_eq_mulMat_gen] at this
  have hlastH : Fin.last (Prof.span PF) ∉ I := by simpa using R₁.last_not_row
  obtain ⟨hmc, hmc'⟩ := Ribbon.isCut_transfer (Prof.isPaddedInverse_properPaddedInverse PF) hH
    (Prof.properPadded_zero_notMem PF) R₁.zero_not_col (Prof.properPadded_last_notMem PF) hlastH
    hχ hc1 hc2
  have k1' : IsCut L p := by rw [← hg]; exact (isCut_of_compData R₁.comp).1
  have k3' : IsCut (antiT L) p := by rw [← hg']; exact (isCut_of_compData R₂.turn.comp).1
  obtain ⟨hcA₁, hcT₁⟩ := compInv_cuts_of_board R₁.comp R₁.hy hwp R₁.zero_not_col hmc k1' hC hI
  obtain ⟨hcA₂, hcT₂⟩ := compInv_cuts_of_board R₂.turn.comp R₂.turn.hy hwp R₂.turn.zero_not_col
    hmc' k3' hCt hIt
  have hA0 : E.A 1 = Operators.blk (projOp (Prof.span PF) L jtSeries) 0 0 (χ.ω.width + 1) := by
    rw [hA]; exact cell_first_head_eq_window R₁ hcA₁ hmc hC hI hs1
  have hA0' : E.A (-1) =
      Operators.blk (projOp (Prof.span PF) (antiT L) jtSeries) 0 0 (χ.ω.width + 1) := by
    rw [hA']; exact cell_first_head_eq_window R₂.turn hcA₂ hmc' hCt hIt hs1'
  exact lem_two_starts_of_cells_source R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT' hCY hIY hCYt hIYt
    hg hg' hcA₁ hcT₁ hcA₂ hcT₂ hA0 hA0' (Prof.isPaddedInverse_properPaddedInverse PF)
    (Prof.properPadded_zero_notMem PF) (Prof.properPadded_last_notMem PF) hχ hc1 hc2 hr1 hr1' hr2
    hr2'

/-- **`lem:two-starts` on the actual boards of a chart source and a Schur mate.**  `PH` is a profile
with the same Schur function as the source profile `PF`, and `m` the common span; its proper board
is `castBoard PH hm'`.  Both first heads start cells (`R₁`, `R₂`), and the conclusion is
`π Δ_+|_{R_0} = 0`. -/
theorem lem_two_starts_chart_mate {F : Diagram} {χ : Chart} {p : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {m : ℕ} (hm : Prof.span PF = m) (hm' : Prof.span PH = m)
    {C I : Finset (Fin (m + 1))} {g₁ y₁ g₂ y₂ : Fin (m + 1)} {w : ℕ}
    {W : LambdaField⟦X⟧} (hwid : χ.ω.width = w)
    (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) (castBoard PH hm') C I g₁ y₁ p w W)
    (R₂ : CellRead (jtSeries : LambdaField⟦X⟧) (castBoard PH hm') C I g₂ y₂ p w W)
    (E : EndHeads LambdaField w W)
    (hs1 : (g₁ : ℕ) + w < m + 1) (hs2 : (g₁ : ℕ) + p + w < m + 1)
    (hs1' : (y₂.rev : ℕ) + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP jtSeries (castBoard PH hm') g₁ y₁) g₁ hs1)
    (hT : E.T 1 = blk (properP jtSeries (castBoard PH hm') g₁ y₁) (g₁ + p) hs2)
    (hA' : E.A (-1) = blk (properP jtSeries (antiT (castBoard PH hm')) y₂.rev g₂.rev) y₂.rev hs1')
    (hT' : E.T (-1) = blk (properP jtSeries (antiT (castBoard PH hm')) y₂.rev g₂.rev)
      (y₂.rev + p) hs2')
    (hCY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₁ y₁).erase g₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (C ∩ Icc g₂ y₂).erase g₂)
    (hIY : ∀ x : Fin (p + w + 1),
      (⟨g₁ + x, by have := R₁.hy; have := y₁.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₁ y₁).erase y₁ ↔
      (⟨g₂ + x, by have := R₂.hy; have := y₂.2; omega⟩ : Fin (m + 1)) ∈
        (I ∩ Icc g₂ y₂).erase y₂)
    (hCYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase y₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((I.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase y₂.rev)
    (hIYt : ∀ x : Fin (p + w + 1),
      (⟨(y₁.rev : ℕ) + x, by have := R₁.turn.hy; have := g₁.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₁.rev g₁.rev).erase g₁.rev ↔
      (⟨(y₂.rev : ℕ) + x, by have := R₂.turn.hy; have := g₂.rev.2; omega⟩ : Fin (m + 1)) ∈
        ((C.map Fin.revPerm.toEmbedding) ∩ Icc y₂.rev g₂.rev).erase g₂.rev)
    (hg : (g₁ : ℕ) = p) (hg' : (y₂.rev : ℕ) = p)
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g₁ : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g₁ : ℕ) + c ∈ posSet I))
    (hCt : ∀ c, 1 ≤ c → c < p → (c ∈ posSet (I.map Fin.revPerm.toEmbedding) ↔
      (y₂.rev : ℕ) + c ∈ posSet (I.map Fin.revPerm.toEmbedding)))
    (hIt : ∀ c, c < p → (c ∈ posSet (C.map Fin.revPerm.toEmbedding) ↔
      (y₂.rev : ℕ) + c ∈ posSet (C.map Fin.revPerm.toEmbedding))) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  subst hm
  exact lem_two_starts_chart hχp hF PF v hFeq rfl hwid R₁ R₂ E hs1 hs2 hs1' hs2' hA hT hA' hT'
    hCY hIY hCYt hIYt hg hg' hC hI hCt hIt (chi_of_profile_pair PF PH hS hm')

end SkewRestorationClock.Cell
