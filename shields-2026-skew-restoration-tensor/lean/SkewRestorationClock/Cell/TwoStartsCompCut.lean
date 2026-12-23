/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsCompCut.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsFixed

/-!
# The private cuts of a component from the flag counts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`): "The proper part has the two private cuts"; "The cuts after
`w` and before `p` in the cell".

`isCut_compInv_of_count`: for a component `[g, y]` of a padded inverse `L` of the Toeplitz square of
`jtSeries` (`CompData`), the proper inverse `compInv L g y` has the cut at `g + d` (`1 ≤ d`) as soon
as the selection of the proper part, `((I ∩ [g, y]) \ {y}, (C ∩ [g, y]) \ {g})`, has equally many
rows and columns in `[g, g + d - 1]`.  This is the cut condition `H_K(d - 1) = 1` of the cell
(`cut_iff_heightB`) stated on the flags of the component; `compInv_cuts_of_counts` gives the two
cuts of `startVariation_of_cells` (`hcA`, `hcT`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix PowerSeries
  Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

/-- **A cut of the proper inverse of a component from the flag counts.** -/
theorem isCut_compInv_of_count
    (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {d : ℕ} (hd1 : 1 ≤ d)
    (hcount : (((I ∩ Icc g y).erase y).filter fun i : Fin (m + 1) => (i : ℕ) ≤ g + d - 1).card =
      (((C ∩ Icc g y).erase g).filter fun c : Fin (m + 1) => (c : ℕ) ≤ g + d - 1).card) :
    IsCut (compInv L g y) (g + d) := by
  intro k l hk hl
  unfold Operators.ext
  by_cases hkl : k < m + 1 ∧ l < m + 1
  · simp only [hkl, and_self, ↓reduceDIte]
    have hP := hcomp.compInv_isPaddedInverse
    by_cases hkC : (⟨k, hkl.1⟩ : Fin (m + 1)) ∈ (C ∩ Icc g y).erase g
    · by_cases hlI : (⟨l, hkl.2⟩ : Fin (m + 1)) ∈ (I ∩ Icc g y).erase y
      · exact padded_inverse_cut hP hcomp.lower hcount hkC (by simp only; omega) hlI
          (by simp only; omega)
      · exact hP.col_eq_zero _ _ hlI
    · exact hP.row_eq_zero _ hkC _
  · simp only [hkl, ↓reduceDIte]

/-- **The two private cuts of `startVariation_of_cells`**: the cuts of the proper inverse of the
component at `g + w + 1` and `g + p` from the flag counts of the proper part in `[g, g + w]` and
`[g, g + p - 1]`. -/
theorem compInv_cuts_of_counts
    (hcomp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y) {p w : ℕ} (hp : 1 ≤ p)
    (hA : (((I ∩ Icc g y).erase y).filter fun i : Fin (m + 1) => (i : ℕ) ≤ g + w).card =
      (((C ∩ Icc g y).erase g).filter fun c : Fin (m + 1) => (c : ℕ) ≤ g + w).card)
    (hT : (((I ∩ Icc g y).erase y).filter fun i : Fin (m + 1) => (i : ℕ) ≤ g + p - 1).card =
      (((C ∩ Icc g y).erase g).filter fun c : Fin (m + 1) => (c : ℕ) ≤ g + p - 1).card) :
    IsCut (compInv L g y) (g + (w + 1)) ∧ IsCut (compInv L g y) (g + p) :=
  ⟨isCut_compInv_of_count hcomp (by omega) (by simpa using hA),
    isCut_compInv_of_count hcomp hp hT⟩

end SkewRestorationClock.Cell
