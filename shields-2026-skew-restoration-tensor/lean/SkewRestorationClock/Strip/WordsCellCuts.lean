/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCellCuts.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsGrid

/-!
# Cells of a composite source: grid positions from a Setting, cuts at the cell ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`) and «Compensated inputs and the last column» (`lem:strip`).

* `occOnGrid_of_source_grid`: `OccOnGrid O p M` from the grid positions `a (i + 1) = c p`,
  `1 ≤ c`, `a (i + 1) + s < span` of the occurrences (the form of `Setting.source_occurrence_grid`),
  for a profile whose cells are `ω ∘ A`, `span A = M`, `s = p + w`.
* `equalSourceCells_composite_of_onGrid`: `equalSourceCells_composite` with `OccOnGrid` in place of
  `GridBase`; only the equality of the outer bits at the two cells remains.
* `isCut_compose_private`, `isCut_compose_head`: the proper board of `ω ∘ A` is cut at `(j + 1) p`
  when `heightB A j = 1` and at `j p + w + 1` when `heightB A j = 1`; so a cell
  `[c p, (c + 1) p + w]` with `heightB A (c - 1) = heightB A (c + 1) = 1` is cut at both ends.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **`OccOnGrid` from the grid positions of the occurrences** (`Setting.source_occurrence_grid`). -/
theorem occOnGrid_of_source_grid {n : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hA : IsConnectedSkew A) (hspA : span A = M)
    (hPF : ∃ v, ω.compose A = translate v PF.cells) {f : Lambda} {s : ℕ} (hs : s = p + ω.width)
    (O : ProfileOcc PF f s)
    (hgrid : ∀ i, i < O.r → ∃ c, O.a (i + 1) = c * p ∧ 1 ≤ c ∧ O.a (i + 1) + s < Prof.span PF) :
    OccOnGrid O p M := by
  intro j hj1 hjr
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, hc, hc1, hc2⟩ := hgrid i (by omega)
  have hsp : Prof.span PF = M * p + ω.width := by
    rw [← span_cells_of_translate hPF, span_compose_nat hω hp hA, hspA]
  refine ⟨c, hc1, ?_, hc⟩
  have h1 : (c + 1) * p < M * p := by
    have e : (c + 1) * p = c * p + p := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h1

/-- **`equalSourceCells` for a composite source with `OccOnGrid`.** -/
theorem equalSourceCells_composite_of_onGrid {n : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s' t')
    (hA : IsConnectedSkew A) (hspA : span A = M)
    (hPF : ∃ v, ω.compose A = translate v PF.cells) {f : Lambda} {s : ℕ} (hs : s = p + ω.width)
    (O : ProfileOcc PF f s) (hg : OccOnGrid O p M) {k : ℕ} (hk : k + 1 < O.r)
    (hports : ∀ i i', O.a (k + 1) = i * p → O.a (k + 2) = i' * p →
      (wordX A i = wordX A i' ∧ wordY A i = wordY A i') ∧
        (wordX A (i + 1) = wordX A (i' + 1) ∧ wordY A (i + 1) = wordY A (i' + 1)))
    {LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (s + 1))}
    (hl : IsChildBoard O.mate k LYl CYl IYl) (hr : IsChildBoard O.mate (k + 1) LYr CYr IYr) :
    LYl = LYr := by
  obtain ⟨i, hi1, hi2, h1⟩ := hg (k + 1) (by omega) (by omega)
  obtain ⟨i', hi1', hi2', h2⟩ := hg (k + 2) (by omega) (by omega)
  obtain ⟨⟨pX, pY⟩, ⟨pX1, pY1⟩⟩ := hports i i' h1 h2
  have hwords : ∀ x, x ≤ s → wordX PF.cells (O.a (k + 1) + x) = wordX PF.cells (O.a (k + 2) + x) ∧
      wordY PF.cells (O.a (k + 1) + x) = wordY PF.cells (O.a (k + 2) + x) := fun x hx => by
    have hsp := span_compose_nat hω hp hA
    have hspP := span_cells_of_translate hPF
    have b1 : O.a (k + 1) + x ≤ Prof.span PF := by
      have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have e : (i + 1) * p = i * p + p := by ring
      rw [← hspP, hsp, hspA]; omega
    have b2 : O.a (k + 2) + x ≤ Prof.span PF := by
      have : (i' + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
      have e : (i' + 1) * p = i' * p + p := by ring
      rw [← hspP, hsp, hspA]; omega
    rw [(word_cells_of_translate hPF b1).1, (word_cells_of_translate hPF b1).2,
      (word_cells_of_translate hPF b2).1, (word_cells_of_translate hPF b2).2, h1, h2]
    exact compose_cell_words_eq hω hp hf hph hA (by omega) (by omega) pX pY pX1 pY1
      (by omega)
  obtain ⟨hC, hI⟩ := equalSourceCells_sel_of_words O hk hwords hl hr
  subst hC hI
  exact hl.1.unique hr.1

/-- **Cut of the board of a composite at the end of a block (`(j + 1) p`) at base height.** -/
theorem isCut_compose_private (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {j : ℕ} (hj : j < span A) (h1 : heightB A j = 1) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) ((j + 1) * p) := by
  have hC' := hω.isConnectedSkew_compose hA
  have hsR := span_compose_nat hω hp hA
  have hjp : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = span (ω.compose A) :=
    span_cellProfile hC'
  have hw := width_lt_of_legal hω hp
  have hh : heightB (cellProfile (ω.compose A)).2.cells ((j + 1) * p - 1) = 1 := by
    rw [heightB_cellProfile hC' (by omega), heightB_compose_private hω hp hf hA hj, h1]
  exact isCut_properPadded_generic _ (Nat.mul_pos (Nat.succ_pos j) (by omega)) (by omega) hh

/-- **Cut of the board of a composite at the end of a head (`j p + w + 1`) at base height.** -/
theorem isCut_compose_head (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {j : ℕ} (hj : j < span A) (h1 : heightB A j = 1) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) (j * p + ω.width + 1) := by
  have hC' := hω.isConnectedSkew_compose hA
  have hsR := span_compose_nat hω hp hA
  have hjp : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have e : (j + 1) * p = j * p + p := by ring
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = span (ω.compose A) :=
    span_cellProfile hC'
  have hw := width_lt_of_legal hω hp
  have hh : heightB (cellProfile (ω.compose A)).2.cells (j * p + ω.width + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel, heightB_cellProfile hC' (by omega),
      heightB_compose_head hω hp hf hA hj, h1]
  exact isCut_properPadded_generic _ (by omega) (by omega) hh

end SkewRestorationClock.Strip
