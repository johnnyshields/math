/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CopyEnds
import SkewRestorationClock.Windows.BordersWinSelLink

/-!
# The cell-selection link from the full board of a mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `eq:free-first`).

`CellSelLink.of_fullBoard`: a board `(C, I)` whose selection is that of the full board of the mate
`D` shifted by `t` (`z ∈ C ↔ t + z ∈ Q_c ∪ {a_i}`, `z ∈ I ↔ t + z ∈ Q_r ∪ {e_i}`) satisfies
`CellSelLink D k C I g y` at the cell `[g, g + s]` with `t + g = a_{k+1}`
(`MateData.selection_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Windows Finset

theorem CellSelLink.of_fullBoard {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ} (hk : k < D.r)
    {n : ℕ} {C I : Finset (Fin n)} {g y : Fin n} (t : ℕ) (hg : t + (g : ℕ) = D.a (k + 1))
    (hy : (y : ℕ) = g + s)
    (hC : ∀ z : Fin n, z ∈ C ↔ t + (z : ℕ) ∈ D.Qc ∪ (range (D.r + 1)).image D.a)
    (hI : ∀ z : Fin n, z ∈ I ↔ t + (z : ℕ) ∈ D.Qr ∪ (range (D.r + 1)).image D.e) :
    CellSelLink D k C I g y :=
  ⟨hk, hy, t, D.selection_window hk t hg hy hC hI⟩

end SkewRestorationClock.Cell
