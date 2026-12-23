-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/MarkedFloor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/MarkedFloor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/MarkedFloor.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Fin

/-!
# The marked floor of a band-structured matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`).

Index the rows and columns of a square matrix by a finite type `ι`, with a band number
`band : ι → Fin (L + 1)`: the private residues sit in the bands `0, …, L - 1` and the marked
residues in the top band `L`.  If the marked-to-private block vanishes and the private block is
band triangular (no entry from a later band to an earlier one), then the determinant is the
determinant of the marked block times the product of the determinants of the diagonal private
blocks (`det_marked_floor`).  Since the top-degree part of the weighted determinant is this matrix
and the normalization `κ` is the same product with the marked block, the quotient
`Top_g Q_S / κ(S) = Q_M / G_M` is the quotient of the marked block alone (`marked_floor_ratio`).

Differs from the paper's route.  The paper states the zero marked-to-private block and the band
triangular private block in words; here both are the single hypothesis that no entry runs from a
row of one band to a column of a strictly lower band, and the factorization is the block-triangular
determinant of Mathlib.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix vanishing from a row of a band to a column of a strictly lower band has determinant
the product of the determinants of its diagonal band blocks. -/
theorem det_band_triangular {L : ℕ} (M : Matrix ι ι R) (band : ι → Fin (L + 1))
    (h : ∀ i j, band j < band i → M i j = 0) :
    M.det = ∏ k : Fin (L + 1), (M.toSquareBlock band k).det :=
  BlockTriangular.det_fintype (b := band) h

/-- `eq:marked-floor`, determinant form: the top band carries the marked block, and the product of
the private diagonal blocks factors out. -/
theorem det_marked_floor {L : ℕ} (M : Matrix ι ι R) (band : ι → Fin (L + 1))
    (h : ∀ i j, band j < band i → M i j = 0) :
    M.det = (M.toSquareBlock band (Fin.last L)).det *
      ∏ k : Fin L, (M.toSquareBlock band k.castSucc).det := by
  rw [det_band_triangular M band h, Fin.prod_univ_castSucc, mul_comm]

/-- The quotient by the normalization `κ = G_private · G_M`, with `G_M` the marked diagonal
determinant of the same matrix with its masked entries at their own values: the private factor
cancels. -/
theorem marked_floor_ratio {L : ℕ} (M : Matrix ι ι R) (band : ι → Fin (L + 1))
    (h : ∀ i j, band j < band i → M i j = 0) (G : R) :
    M.det * G = (∏ k : Fin L, (M.toSquareBlock band k.castSucc).det) *
      ((M.toSquareBlock band (Fin.last L)).det * G) := by
  rw [det_marked_floor M band h]; ring

end SkewRibbonPeriod
