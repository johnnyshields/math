/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/CoframeBridge.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Operators.WordLink
import SkewCoframeRigidity.Coframe.Atlas

/-!
# The coframe coordinate lemma for the diagrams of this paper

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "the available coefficients of `U_B`, `V_B` at `1, …, m-1` recover all
`m-1` letters by division, so are independent; this is the coframe coordinate lemma of
`[Shields2026SkewCoframeRigidity]`".

`toBeta P` is the strict beta diagram of the profile `P` (rows `ξ`, columns `ζ`).  Its interior
positions are the selected columns and rows of the proper square: `colSet (toBeta P)` is the set
of degrees `ζ_j` (`j < n`) and `rowSet (toBeta P)` the set of degrees `ξ_{i+1}` (`properCol`,
`properRow`), and its span is `ξ_0 = m`.  The coframe `G` is the series `U_B` (`1` plus its native
coefficients on the columns) and the numerator `P = [H G]_{< m}` is `V_B` below `m`.  The theorems
`coframe_ne_zero_iff` and `numerator_eq_zero_iff` (supports exactly `Y_B` and the complement of
`X_B`) and `atlas_algebraicIndependent` are the statements of the coframe library for `toBeta P`;
they are stated in its coherent model, whose letters are `ϑ, H_1, H_2, …` with `ϑ` the coherent
unit.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe

namespace Prof

variable {n : ℕ} (P : Profile n)

/-- The strict beta diagram of a profile: rows `ξ`, columns `ζ`. -/
def toBeta : BetaDiagram (n + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty i := by
    have := P.xi_sub_zeta i
    have := P.r_pos i
    omega

theorem toBeta_connected : (toBeta P).Connected :=
  ⟨Nat.succ_pos n, fun i hi => by
    have := P.zeta_le_xi_succ ⟨i, by omega⟩
    simpa [toBeta] using this⟩

/-- The span of `toBeta P` is `m = ξ_0`. -/
theorem span_toBeta : SkewCoframeRigidity.Coframe.span (toBeta P) = Prof.span P := by
  unfold SkewCoframeRigidity.Coframe.span BetaDiagram.largestLabel Prof.span
  simp [toBeta, P.zeta_last]

/-- The interior column positions are the selected columns `ζ_j` of the proper square. -/
theorem mem_colSet_toBeta (k : ℕ) :
    k ∈ SkewCoframeRigidity.Coframe.colSet (toBeta P) ↔ ∃ j : Fin n, ((properCol P j : Fin (Prof.span P + 1)) : ℕ) = k := by
  unfold SkewCoframeRigidity.Coframe.colSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine exists_congr fun j => ?_
  simp [colPos, toBeta, properCol, colIdx, P.zeta_last]

/-- The interior row positions are the selected rows `ξ_{i+1}` of the proper square. -/
theorem mem_rowSet_toBeta (k : ℕ) :
    k ∈ SkewCoframeRigidity.Coframe.rowSet (toBeta P) ↔ ∃ i : Fin n, ((properRow P i : Fin (Prof.span P + 1)) : ℕ) = k := by
  unfold SkewCoframeRigidity.Coframe.rowSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  simp [rowPos, toBeta, properRow, rowIdx, P.zeta_last]

/-- **Support of `U_B`**: the coframe coefficient at `s > 0` is nonzero exactly at the selected
columns `Y_B`. -/
theorem coframe_ne_zero_iff_properCol {s : ℕ} (hs : 0 < s) :
    (coframe (toBeta P)).coeff s ≠ 0 ↔ ∃ j : Fin n, ((properCol P j : Fin (Prof.span P + 1)) : ℕ) = s := by
  rw [coframe_coeff_ne_zero_iff (toBeta_connected P) hs, mem_colSet_toBeta]

/-- **Support of `V_B`**: the numerator coefficient at `0 < i < m` vanishes exactly at the selected
rows `X_B` (`1 - X_B`-support of the signal `V_B`). -/
theorem numerator_eq_zero_iff_properRow {i : ℕ} (h0 : 0 < i) (hM : i < Prof.span P) :
    (numerator (toBeta P)).coeff i = 0 ↔
      ∃ j : Fin n, ((properRow P j : Fin (Prof.span P + 1)) : ℕ) = i := by
  rw [numerator_coeff_eq_zero_iff (toBeta_connected P) h0 (by rw [span_toBeta]; exact hM),
    mem_rowSet_toBeta]

/-- **The coframe coordinate lemma for the diagram of `P`**: the native coefficients of `U_B`, the
available numerator coefficients of `V_B` at `1, …, m-1` and the coherent unit are algebraically
independent over `ℚ`. -/
theorem atlas_algebraicIndependent : AlgebraicIndependent ℚ (atlasCoords (toBeta P)) :=
  atlasCoords_algebraicIndependent (toBeta_connected P)

end Prof

end SkewRestorationClock.Operators
