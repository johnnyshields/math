/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCellCut.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinClause3
import SkewRestorationClock.Windows.BordersWinInnerHeights
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Cell.CompHeights

/-!
# The cuts of a cell component after `w` and before `p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph): "At `l = 1` there is no such call: the component is a realization
of `s_E`.  Its proper cuts after `w` and before `p` follow by `lem:paired` from those of `E` in both
reads."  (`lem:paired`: "A cut present in both source readings transfers to both mate readings.")

`heightB_of_isCut`: a cut of the proper board at `k + 1` is the height `1` of the closed word at
`k`.

`cell_heights_of_schur_eq`: connected `Y`, `E` with equal skew Schur functions and the heights
`H_E(w) = H_E(span E - w - 1) = 1` (the cut of `E` after `w` in the plain and in the turned read)
have `H_Y(w) = H_Y(span Y - w - 1) = 1`: the cuts transfer to both readings of `Y`
(`mate_cuts_of_source_cuts`).

`cell_component_heights`: for a legal mark `ω` and a connected `Y` with `cellSchur Y = cellSchur
ω.E`, `H_Y(w) = H_Y(p - 1) = 1`, and `cell_component_singleCell`: the diagonal `w` of `Y` is a
single cell.  `cell_translate_of_schur`: with the windows, `Y` is a translate of `ω.E`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip

/-- **A cut of the proper board is the height `1` of the closed word.** -/
theorem heightB_of_isCut {n : ℕ} (P : Profile n) {k : ℕ} (hk : k < Prof.span P)
    (h : IsCut (Prof.properPaddedInverse P) (k + 1)) : heightB P.cells k = 1 := by
  have h0c : 0 ∉ profCols P := fun h => by have := cols_pos P h; omega
  have h0r : 0 ∉ profRows P := Strip.profRows_zero_notMem P
  have hb := bal_of_isCut_profile P h
  have := (Windows.bal_iff_hAt _ _ _).1 hb
  have e := Strip.hAt_eq_heightB P h0c h0r hk
  omega

/-- A profile with one row has all heights `1`. -/
theorem heightB_eq_one_of_profile_zero (P : Profile 0) {k : ℕ} (hk : k < Prof.span P) :
    heightB P.cells k = 1 := by
  have h0c : 0 ∉ profCols P := fun h => by have := cols_pos P h; omega
  have h0r : 0 ∉ profRows P := Strip.profRows_zero_notMem P
  have e := Strip.hAt_eq_heightB P h0c h0r hk
  have hr : profRows P = ∅ := Finset.card_eq_zero.1 (by rw [profRows_card])
  have hc : profCols P = ∅ := Finset.card_eq_zero.1 (by rw [profCols_card])
  rw [hr, hc] at e
  simp [hAt, step] at e
  omega

/-- **The cuts of `E` after `w` transfer to every connected `Y` with the same skew Schur function.**
`H_E(w) = 1` is the plain cut of `E` at `w + 1`; `H_E(span E - w - 1) = 1` is its cut in the turned
read. -/
theorem cell_heights_of_schur_eq_succ {m : ℕ} {PE PY : Profile (m + 1)} {v v' : ℤ × ℤ} {w : ℕ}
    (hE : IsConnectedSkew (translate v PE.cells)) (hY : IsConnectedSkew (translate v' PY.cells))
    (hS : cellSchur (translate v' PY.cells) = cellSchur (translate v PE.cells))
    (hw : w + 1 < span (translate v PE.cells))
    (h1 : heightB (translate v PE.cells) w = 1)
    (h2 : heightB (translate v PE.cells) (span (translate v PE.cells) - w - 1) = 1) :
    heightB (translate v' PY.cells) w = 1 ∧
      heightB (translate v' PY.cells) (span (translate v' PY.cells) - w - 1) = 1 := by
  have hrows : numRows (translate v' PY.cells) = numRows (translate v PE.cells) :=
    numRows_eq_of_cellSchur_eq hY hE hS
  rw [numRows_translate_cells, numRows_translate_cells] at hrows
  have hSch : PE.schur = PY.schur := by
    rw [cellSchur_translate, cellSchur_cells, cellSchur_translate, cellSchur_cells] at hS
    exact hS.symm
  have hsp : Prof.span PY = Prof.span PE := by
    have := span_eq_of_cellSchur_eq PE.isConnectedSkew_cells PY.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hSch)
    rw [Prof.span_cells (P := PE), Prof.span_cells (P := PY)] at this
    exact this.symm
  have hspE : span (translate v PE.cells) = Prof.span PE := by
    rw [SkewGluing.span_translate]; exact Prof.span_cells
  have hspY : span (translate v' PY.cells) = Prof.span PY := by
    rw [SkewGluing.span_translate]; exact Prof.span_cells
  rw [hspE] at hw h2
  rw [hspY]
  have hh : ∀ (P : Profile (m + 1)) (u : ℤ × ℤ) (k : ℕ), k ≤ Prof.span P →
      heightB (translate u P.cells) k = heightB P.cells k := fun P u k hk =>
    heightB_translate P.isConnectedSkew_cells u (by rw [Prof.span_cells]; exact hk)
  rw [hh PE v w (by omega)] at h1
  rw [hh PE v _ (by omega)] at h2
  rw [hh PY v' w (by omega), hh PY v' _ (by omega), hsp]
  have c1 : IsCut (Prof.properPaddedInverse PE) (w + 1) :=
    Ribbon.isCut_properPadded PE (by omega) (by omega) (by simpa using h1)
  have c2 : IsCut (antiT (Prof.properPaddedInverse PE)) (w + 1) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    rw [show Prof.span PE + 1 - (w + 1) = (Prof.span PE - w - 1) + 1 by omega]
    exact Ribbon.isCut_properPadded PE (by omega) (by omega) (by simpa using h2)
  obtain ⟨d1, d2⟩ := Probes.mate_cuts_of_source_cuts PE PY hSch c1 c2
  refine ⟨heightB_of_isCut PY (by omega) d1, ?_⟩
  have d3 : IsCut (Prof.properPaddedInverse PY) (Prof.span PE - w - 1 + 1) := by
    have := Ribbon.isCut_antiT_of (antiT (Prof.properPaddedInverse PY))
      (d := Prof.span PY + 1 - (w + 1)) (by omega)
      (by rw [show Prof.span PY + 1 - (Prof.span PY + 1 - (w + 1)) = w + 1 by omega]; exact d2)
    rw [antiT_antiT] at this
    rw [show Prof.span PE - w - 1 + 1 = Prof.span PY + 1 - (w + 1) by omega]
    exact this
  exact heightB_of_isCut PY (by omega) d3

/-- **The cuts of `E` after `w` transfer to every connected `Y` with the same skew Schur function.**
`H_E(w) = 1` is the plain cut of `E` at `w + 1`; `H_E(span E - w - 1) = 1` is its cut in the turned
read. -/
theorem cell_heights_of_schur_eq {E Y : Diagram} {w : ℕ} (hE : IsConnectedSkew E)
    (hY : IsConnectedSkew Y) (hS : cellSchur Y = cellSchur E) (hw : w + 1 < span E)
    (h1 : heightB E w = 1) (h2 : heightB E (span E - w - 1) = 1) :
    heightB Y w = 1 ∧ heightB Y (span Y - w - 1) = 1 := by
  obtain ⟨m, PE, v, rfl⟩ := hE.exists_profile
  obtain ⟨m', PY, v', rfl⟩ := hY.exists_profile
  have hrows : numRows (translate v' PY.cells) = numRows (translate v PE.cells) :=
    numRows_eq_of_cellSchur_eq hY hE hS
  rw [numRows_translate_cells, numRows_translate_cells] at hrows
  obtain rfl : m' = m := by omega
  cases m' with
  | zero =>
    have hspY : span (translate v' PY.cells) = Prof.span PY := by
      rw [SkewGluing.span_translate]; exact Prof.span_cells
    have hspE : span (translate v PE.cells) = Prof.span PE := by
      rw [SkewGluing.span_translate]; exact Prof.span_cells
    have hsp : Prof.span PY = Prof.span PE := by
      have := span_eq_of_cellSchur_eq hE hY hS.symm
      rw [hspE, hspY] at this; exact this.symm
    have hh : ∀ (P : Profile 0) (u : ℤ × ℤ) (k : ℕ), k < Prof.span P →
        heightB (translate u P.cells) k = 1 := fun P u k hk => by
      rw [heightB_translate P.isConnectedSkew_cells u (by rw [Prof.span_cells]; exact hk.le)]
      exact heightB_eq_one_of_profile_zero P hk
    rw [hspE] at hw
    refine ⟨hh PY v' w (by omega), hh PY v' _ (by omega)⟩
  | succ r => exact cell_heights_of_schur_eq_succ hE hY hS hw h1 h2

/-- **The heights of a cell component at `w` and `p - 1`.**  A connected `Y` with the skew Schur
function of the inner `E` of a legal mark has the cuts of `E` after `w` and before `p`. -/
theorem cell_component_heights {ω : MarkedInner} {Y : Diagram} {p : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hY : IsConnectedSkew Y)
    (hS : cellSchur Y = cellSchur ω.E) :
    heightB Y ω.width = 1 ∧ heightB Y (p - 1) = 1 := by
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at this
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := heightB_inner_ends hω hp
  have hwp : ω.width < p := Strip.width_lt_of_legal hω hp
  have := cell_heights_of_schur_eq hE hY hS (by omega) h1
    (by rw [hspE]; simpa [show p + ω.width - ω.width - 1 = p - 1 by omega] using h2)
  have hsY : span Y = p + ω.width := by
    rw [← hspE]; exact (span_eq_of_cellSchur_eq hE hY hS.symm).symm
  rw [hsY, show p + ω.width - ω.width - 1 = p - 1 by omega] at this
  exact this

/-- **The diagonal `w` of a cell component is a single cell.** -/
theorem cell_component_singleCell {ω : MarkedInner} {Y : Diagram} {p : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hY : IsConnectedSkew Y)
    (hS : cellSchur Y = cellSchur ω.E) :
    diagLo Y (minContent Y + ω.width) = diagHi Y (minContent Y + ω.width) := by
  have hwp : ω.width < p := Strip.width_lt_of_legal hω hp
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at this
    exact_mod_cast this
  have hsY : span Y = p + ω.width := ((span_eq_of_cellSchur_eq hω.1.1 hY hS.symm).symm).trans hspE
  have h := (cell_component_heights hω hp hf hY hS).1
  rw [heightB_eq_height hY (by omega)] at h
  unfold height at h
  omega

/-- **A cell component that agrees in its windows with `H` and has the skew Schur function of `E` is
a translate of `ω.E`.**  The single cell on the diagonal `w` of `cell_translate_of_windows` is
`cell_component_singleCell`. -/
theorem cell_translate_of_schur {ω : MarkedInner} {D Y₁ Y H : Diagram} {p : ℕ} {u : ℤ × ℤ}
    (h : ω.IsLegalNonempty) (hf : 2 ≤ p) (hD : IsConnectedSkew D) (hp : ω.period = p)
    (hY₁ : Y₁ = translate u (ω.compose D)) (hA₁ : WindowsAgree p Y₁ H) (hYc : IsConnectedSkew Y)
    (hS : cellSchur Y = cellSchur ω.E) (hAY : WindowsAgree p Y H) : ∃ δ, Y = translate δ ω.E := by
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = ω.period + ω.width := h.1.1.span_eq
    rw [hp] at this
    exact_mod_cast this
  have hsY : span Y = p + ω.width :=
    ((span_eq_of_cellSchur_eq h.1.1.1 hYc hS.symm).symm).trans hspE
  exact cell_translate_of_windows h hD hp hY₁ hA₁ hYc hsY
    (cell_component_singleCell h.1 hp hf hYc hS) hAY

/-- **The cell component `[9, 14]` of the `N = 20` mate has the heights `1` at `w = 2` and
`p - 1 = 2`** (a check of the conclusion of `cell_component_heights` on the held pair). -/
theorem b20Mate_cell_height_two :
    heightB (compProfile Cell.b20Mate_comp).cells 2 = 1 := by
  rw [Cell.heightB_compProfile Cell.b20Mate (h := Cell.b20Mate_comp)
    (by rw [Cell.b20Mate_span]; norm_num) (by norm_num)]
  have : heightB Cell.b20Mate.cells (9 + 2) = 2 := by decide +kernel
  omega

end SkewRestorationClock.Windows
