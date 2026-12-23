/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.CellSandwichNoncell
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Cell.PairN17

/-!
# The sandwich of the cell at the four held profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, clause 3) and «Admitting a mark on a single copy» (`prop:admission`).

A diagram that is itself a translate of a composite `ω ∘ D` of a legal mark of pitch `p` and width
`w` agrees in its end windows with `ω.E`; so every connected diagram of span `p + w` agreeing with
it in its windows is a translate of `ω.E` (windows uniqueness), and `Cell.TerminalInInitial` of the
inner of a legal mark gives the sandwich (`cellSandwich_of_noncell_component` with `Y₁ = H`).

`cellSandwich_of_composite_profile`: `CellSandwich E PH.cells 3 2` for every profile `PH` of a
translate of a diagram `Q` with `normalize Q = normalize (pairMark ∘ D)`, `D` connected, and every
`E`.  The four held profiles `b20Mate`, `b20Partner` (`D = b20OuterM`, `b20OuterP`) and `n17Mate`,
`n17Partner` (`D = n17OuterM`, `n17OuterP`) have this form, with the mark `pairMark` (`p = 3`,
`w = 2`).  No hypothesis on the cell components of the mate is used: the sandwich at these profiles
is the windows uniqueness for the composite itself.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Strip

/-- **The sandwich of every profile of a translate of a composite of `pairMark`.** -/
theorem cellSandwich_of_composite_profile {n r : ℕ} {Q : Profile n} {D : Diagram}
    (hD : IsConnectedSkew D) (hQ : normalize Q.cells = normalize (pairMark.compose D))
    (PH : Profile (r + 1)) (v : ℤ × ℤ) (hH : Q.cells = translate v PH.cells) (E : Diagram) :
    CellSandwich E PH.cells 3 2 := by
  obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq hQ
  have hPH : PH.cells = translate (-v + u) (pairMark.compose D) := by
    rw [eq_translate_symm hH, hu, translate_translate_eq]
  have hrefl : WindowsAgree 3 PH.cells PH.cells :=
    ⟨⟨0, by rw [translate_zero]⟩, ⟨0, by rw [translate_zero]⟩⟩
  exact cellSandwich_of_noncell_component pairMark_legal hD pairMark_period pairMark_width
    (by norm_num) hPH hrefl E

theorem b20Mate_cellSandwich {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : Cell.b20Mate.cells = translate v PH.cells) (E : Diagram) : CellSandwich E PH.cells 3 2 :=
  cellSandwich_of_composite_profile Cell.b20OuterM_connected Cell.b20Mate_composite PH v hH E

theorem b20Partner_cellSandwich {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : Cell.b20Partner.cells = translate v PH.cells) (E : Diagram) :
    CellSandwich E PH.cells 3 2 :=
  cellSandwich_of_composite_profile Cell.b20OuterP_connected Cell.b20Partner_composite PH v hH E

theorem n17Mate_cellSandwich {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : Cell.n17Mate.cells = translate v PH.cells) (E : Diagram) : CellSandwich E PH.cells 3 2 :=
  cellSandwich_of_composite_profile Cell.n17OuterM_connected Cell.n17Mate_composite PH v hH E

theorem n17Partner_cellSandwich {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hH : Cell.n17Partner.cells = translate v PH.cells) (E : Diagram) :
    CellSandwich E PH.cells 3 2 :=
  cellSandwich_of_composite_profile Cell.n17OuterP_connected Cell.n17Partner_composite PH v hH E

end SkewRestorationClock.Domino
