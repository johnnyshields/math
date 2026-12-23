/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsGridLen.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsGrid

/-!
# Components of span `t p + w` of a composite start on the grid

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`) and «Compensated inputs and the last column» (`lem:strip`).

`posComp_start_on_grid_len` (in `WordsGrid`) is `posComp_start_on_grid` for a positive component
`[a, a + t p + w]`, `t ≥ 1`: under `GridBase (ω ∘ A) p w M` it starts at `a = i p` with `1 ≤ i` and
`i + t < M`.  `occOnGrid_of_gridBase_len` gives the grid positions of the occurrence starts of a
prime of span `t p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **The occurrence starts of a composite source are grid positions (span `t p + w`).** -/
theorem occOnGrid_of_gridBase_len {n t : ℕ} {PF : Profile n} {A : Diagram} {M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hPF : ∃ v, ω.compose A = translate v PF.cells)
    (hNB : GridBase (ω.compose A) p ω.width M) (ht : 1 ≤ t) {f : Lambda} {s : ℕ}
    (hs : s = t * p + ω.width) (O : ProfileOcc PF f s) :
    ∀ j, 1 ≤ j → j ≤ O.r → ∃ c, O.a j = c * p ∧ 1 ≤ c ∧ c + t < M := by
  intro j hj1 hjr
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi' : i < O.r := by omega
  have hc := O.flags.comp i hi'
  have ei := O.e_eq i hi'
  have hlt : O.e i < O.e O.r := O.flags.e_lt hi' le_rfl
  have hel : O.e O.r = Prof.span PF := O.flags.e_last
  have h0c : 0 ∉ profCols PF := fun h => by
    have := O.flags.cols_pos 0 h; omega
  have hmem := (O.flags.a_mem hi').1
  have hapos := O.flags.cols_pos _ hmem
  have hc' : IsPosComp (profRows PF, profCols PF) (O.a (i + 1))
      (O.a (i + 1) + (t * p + ω.width)) := by
    rw [← hs, ← ei]; exact hc
  obtain ⟨a, ha, ha1, ha2⟩ := posComp_start_on_grid_len hω hp hf hA hspA hPF h0c hNB ht hapos
    (by omega) hc'
  exact ⟨a, ha, ha1, ha2⟩

end SkewRestorationClock.Strip
