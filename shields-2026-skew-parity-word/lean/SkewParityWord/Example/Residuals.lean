/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Degree
import SkewParityWord.Example.OfLists

/-!
# The two eight-cell diagrams and their four residuals

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), from "Consider the two eight-cell diagrams" through `eq:four-residuals` and
the sign and difference claims that follow it, everything that does not use `thm:parity`.

The diagrams are `cellF` (row starts `(0, 2, 4, 6)`, row ends `(3, 4, 6, 7)`) and `cellZ` (row ends
`(2, 5, 6, 7)`) in the frame `N = 7`, built by `FlagPair.ofLists`.  Proved here:

* the two displayed expansions of `s_F` and `s_Z`, and `s_F = s_Z` (`cellF_s_eq_cellZ_s`);
* the last-even cuts at `k = 0` (`cuts_cellF`, `cuts_cellZ`) with their heights (`height_cellF`,
  `height_cellZ`), and that the four residual flag pairs are the stated deletions (`residuals`);
* the four residual determinants `P, Q, R, S` of `eq:four-residuals` (`resP_s`, `resQ_s`,
  `resR_s`, `resS_s`) with `h_{abc} = h_a h_b h_c`, the differences `P - R = Q - S = h₂ h₅ - h₃ h₄`
  and `P - Q = R - S`, that `h₂ h₅ - h₃ h₄ ≠ 0`, and that no residual of `cellF` equals a residual
  of `cellZ` (`no_common_summand`);
* the areas (`area_cellF`, `area_cellZ`, `area_res`) and the connectedness claims: `cellF`,
  `cellZ`, `P`, `R` are nonempty connected diagrams in their unpadded frame `N = 7`
  (`cellF_connected`, `cellZ_connected`,
  `resP_connected`, `resR_connected`).  The residuals `Q` and `S` have last row end `6`, so they
  are connected but **not** in an unpadded frame at `N = 7` (`resQ_not_unpadded`,
  `resS_not_unpadded`); the same row lists in their own frame `N = 6` are unpadded connected
  (`resQ6_connected`, `resS6_connected`) with the same determinant (`resQ6_s`, `resS6_s`);
* the residual signs `+, -, +, -` of `eq:height-sign` (`heightSign_res`), the common source sign
  (`heightSign_source`), and the equality of the signed sums at `k = 0` (`signed_sums_eq`).

Sorry-free.
-/

namespace SkewParityWord.Example

open MvPolynomial Finset

/-- Expansion of a `4 × 4` determinant along its first row. -/
theorem det4 {R : Type*} [CommRing R] (a b c d e f g h i j k l m n o p : R) :
    (Matrix.of ![![a,b,c,d],![e,f,g,h],![i,j,k,l],![m,n,o,p]]).det =
      a * (f * (k * p - l * o) - g * (j * p - l * n) + h * (j * o - k * n))
      - b * (e * (k * p - l * o) - g * (i * p - l * m) + h * (i * o - k * m))
      + c * (e * (j * p - l * n) - f * (i * p - l * m) + h * (i * n - j * m))
      - d * (e * (j * o - k * n) - f * (i * o - k * m) + g * (i * n - j * m)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : (Matrix.of ![![a,b,c,d],![e,f,g,h],![i,j,k,l],![m,n,o,p]]).submatrix Fin.succ
      (Fin.succAbove 0) = Matrix.of ![![f,g,h],![j,k,l],![n,o,p]] := by
    ext x y; fin_cases x <;> fin_cases y <;> rfl
  have h1 : (Matrix.of ![![a,b,c,d],![e,f,g,h],![i,j,k,l],![m,n,o,p]]).submatrix Fin.succ
      (Fin.succAbove 1) = Matrix.of ![![e,g,h],![i,k,l],![m,o,p]] := by
    ext x y; fin_cases x <;> fin_cases y <;> rfl
  have h2 : (Matrix.of ![![a,b,c,d],![e,f,g,h],![i,j,k,l],![m,n,o,p]]).submatrix Fin.succ
      (Fin.succAbove 2) = Matrix.of ![![e,f,h],![i,j,l],![m,n,p]] := by
    ext x y; fin_cases x <;> fin_cases y <;> rfl
  have h3 : (Matrix.of ![![a,b,c,d],![e,f,g,h],![i,j,k,l],![m,n,o,p]]).submatrix Fin.succ
      (Fin.succAbove 3) = Matrix.of ![![e,f,g],![i,j,k],![m,n,o]] := by
    ext x y; fin_cases x <;> fin_cases y <;> rfl
  rw [h0, h1, h2, h3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  simp
  ring

/-- The determinant of a four-row pair given by lists, as an explicit matrix. -/
theorem s_ofLists_four (N a b c d e f g h : ℕ)
    (hd : FlagPair.ListData N [a, b, c, d] [e, f, g, h]) :
    (FlagPair.ofLists N [a, b, c, d] [e, f, g, h] hd).s =
      (Matrix.of ![![hh ((a : ℤ) - e), hh ((a : ℤ) - f), hh ((a : ℤ) - g), hh ((a : ℤ) - h)],
                   ![hh ((b : ℤ) - e), hh ((b : ℤ) - f), hh ((b : ℤ) - g), hh ((b : ℤ) - h)],
                   ![hh ((c : ℤ) - e), hh ((c : ℤ) - f), hh ((c : ℤ) - g), hh ((c : ℤ) - h)],
                   ![hh ((d : ℤ) - e), hh ((d : ℤ) - f), hh ((d : ℤ) - g),
                     hh ((d : ℤ) - h)]]).det := by
  rw [FlagPair.s_eq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FlagPair.ofLists_x hd, FlagPair.ofLists_y hd]

/-- The determinant of a three-row pair given by lists, as an explicit matrix. -/
theorem s_ofLists_three (N a b c e f g : ℕ) (hd : FlagPair.ListData N [a, b, c] [e, f, g]) :
    (FlagPair.ofLists N [a, b, c] [e, f, g] hd).s =
      (Matrix.of ![![hh ((a : ℤ) - e), hh ((a : ℤ) - f), hh ((a : ℤ) - g)],
                   ![hh ((b : ℤ) - e), hh ((b : ℤ) - f), hh ((b : ℤ) - g)],
                   ![hh ((c : ℤ) - e), hh ((c : ℤ) - f), hh ((c : ℤ) - g)]]).det := by
  rw [FlagPair.s_eq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FlagPair.ofLists_x hd, FlagPair.ofLists_y hd]


/-! ## The eight-cell pair

**No consumer here:** the values `hh_m5` and `hh_m6` of the complete homogeneous symbols and the
identity `cellF_s_sub_cellZ_s` are data for the displayed expansions of `eq:four-residuals`; they
instantiate the example and no later declaration uses them. -/

theorem hh_zero' : hh 0 = 1 := by simp [hh]
theorem hh_one : hh 1 = X 1 := by simp [hh]
theorem hh_two : hh 2 = X 2 := by simp [hh]
theorem hh_three : hh 3 = X 3 := by simp [hh]
theorem hh_four : hh 4 = X 4 := by simp [hh]
theorem hh_five : hh 5 = X 5 := by simp [hh]
theorem hh_six : hh 6 = X 6 := by simp [hh]
theorem hh_seven : hh 7 = X 7 := by simp [hh]
theorem hh_m1 : hh (-1) = 0 := by simp [hh]
theorem hh_m2 : hh (-2) = 0 := by simp [hh]
theorem hh_m3 : hh (-3) = 0 := by simp [hh]
theorem hh_m4 : hh (-4) = 0 := by simp [hh]
/-- **No consumer here:** a computed value `h₋₅ = 0` entering the eight-cell example of
`eq:four-residuals`. -/
theorem hh_m5 : hh (-5) = 0 := by simp [hh]
/-- **No consumer here:** a computed value `h₋₆ = 0` entering the eight-cell example of
`eq:four-residuals`. -/
theorem hh_m6 : hh (-6) = 0 := by simp [hh]

attribute [local simp] hh_zero' hh_one hh_two hh_three hh_four hh_five hh_six hh_seven hh_m1 hh_m2
  hh_m3 hh_m4 hh_m5 hh_m6

theorem cellFData : FlagPair.ListData 7 [3, 4, 6, 7] [0, 2, 4, 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
theorem cellZData : FlagPair.ListData 7 [2, 5, 6, 7] [0, 2, 4, 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The diagram `cellF`: row ends `(3, 4, 6, 7)`, row starts `(0, 2, 4, 6)`, `N = 7`. -/
def cellF : FlagPair 7 4 := FlagPair.ofLists 7 [3, 4, 6, 7] [0, 2, 4, 6] cellFData
/-- The diagram `cellZ`: row ends `(2, 5, 6, 7)`, row starts `(0, 2, 4, 6)`, `N = 7`. -/
def cellZ : FlagPair 7 4 := FlagPair.ofLists 7 [2, 5, 6, 7] [0, 2, 4, 6] cellZData

/-- `L = h₁ h₄ - h₅`. -/
noncomputable def polyL : Lam := X 1 * X 4 - X 5
/-- `M₁ = h₁ h₂ - h₃`. -/
noncomputable def polyM1 : Lam := X 1 * X 2 - X 3

theorem cellF_s :
    cellF.s = (X 3 * X 2 - X 1 * X 4) * polyM1 - X 3 * polyL + X 1 * (X 1 * X 6 - X 7) := by
  have := s_ofLists_four 7 3 4 6 7 0 2 4 6 cellFData
  change (FlagPair.ofLists 7 [3, 4, 6, 7] [0, 2, 4, 6] cellFData).s = _
  rw [this, det4]
  simp [polyM1, polyL]
  ring

theorem cellZ_s :
    cellZ.s = (X 2 * X 3 - X 5) * polyM1 - X 1 * X 2 * polyL + X 1 * (X 1 * X 6 - X 7) := by
  have := s_ofLists_four 7 2 5 6 7 0 2 4 6 cellZData
  change (FlagPair.ofLists 7 [2, 5, 6, 7] [0, 2, 4, 6] cellZData).s = _
  rw [this, det4]
  simp [polyM1, polyL]
  ring


theorem cellF_s_eq_cellZ_s : cellF.s = cellZ.s := by
  rw [cellF_s, cellZ_s]
  simp only [polyL, polyM1]
  ring

/-- The difference of the two displayed expansions is `-L M₁ + M₁ L`, which is zero.

**No consumer here:** a computed check of the eight-cell example of `eq:four-residuals`. -/
theorem cellF_s_sub_cellZ_s : cellF.s - cellZ.s = -polyL * polyM1 + polyM1 * polyL := by
  rw [cellF_s, cellZ_s]
  simp only [polyL, polyM1]
  ring

/-! ## The four residual diagrams

**No consumer here:** the difference identities `resP_sub_resR` and `resQ_sub_resS` state the
displayed relations among the four residual determinants of `eq:four-residuals`; no later
declaration uses them. -/

theorem resPData : FlagPair.ListData 7 [4, 6, 7] [0, 4, 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
theorem resQData : FlagPair.ListData 7 [3, 4, 6] [0, 2, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
theorem resRData : FlagPair.ListData 7 [2, 6, 7] [0, 2, 6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
theorem resSData : FlagPair.ListData 7 [2, 5, 6] [0, 2, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Residual of `cellF` at the cut `j = 2`: row ends `(4, 6, 7)`, row starts `(0, 4, 6)`. -/
def resP : FlagPair 7 3 := FlagPair.ofLists 7 [4, 6, 7] [0, 4, 6] resPData
/-- Residual of `cellF` at the cut `j = 6`: row ends `(3, 4, 6)`, row starts `(0, 2, 4)`. -/
def resQ : FlagPair 7 3 := FlagPair.ofLists 7 [3, 4, 6] [0, 2, 4] resQData
/-- Residual of `cellZ` at the cut `j = 4`: row ends `(2, 6, 7)`, row starts `(0, 2, 6)`. -/
def resR : FlagPair 7 3 := FlagPair.ofLists 7 [2, 6, 7] [0, 2, 6] resRData
/-- Residual of `cellZ` at the cut `j = 6`: row ends `(2, 5, 6)`, row starts `(0, 2, 4)`. -/
def resS : FlagPair 7 3 := FlagPair.ofLists 7 [2, 5, 6] [0, 2, 4] resSData

/-- `P = h₁₂₄ - h₁₆ - h₃₄ + h₇`, with `h_{abc} = h_a h_b h_c`. -/
theorem resP_s : resP.s = X 1 * X 2 * X 4 - X 1 * X 6 - X 3 * X 4 + X 7 := by
  have := s_ofLists_three 7 4 6 7 0 4 6 resPData
  change (FlagPair.ofLists 7 [4, 6, 7] [0, 4, 6] resPData).s = _
  rw [this, Matrix.det_fin_three]
  simp
  ring

/-- `Q = -h₁₂₄ + h₁₆ + h₂₂₃ - h₃₄`. -/
theorem resQ_s : resQ.s = -(X 1 * X 2 * X 4) + X 1 * X 6 + X 2 * X 2 * X 3 - X 3 * X 4 := by
  have := s_ofLists_three 7 3 4 6 0 2 4 resQData
  change (FlagPair.ofLists 7 [3, 4, 6] [0, 2, 4] resQData).s = _
  rw [this, Matrix.det_fin_three]
  simp
  ring

/-- `R = h₁₂₄ - h₁₆ - h₂₅ + h₇`. -/
theorem resR_s : resR.s = X 1 * X 2 * X 4 - X 1 * X 6 - X 2 * X 5 + X 7 := by
  have := s_ofLists_three 7 2 6 7 0 2 6 resRData
  change (FlagPair.ofLists 7 [2, 6, 7] [0, 2, 6] resRData).s = _
  rw [this, Matrix.det_fin_three]
  simp
  ring

/-- `S = -h₁₂₄ + h₁₆ + h₂₂₃ - h₂₅`. -/
theorem resS_s : resS.s = -(X 1 * X 2 * X 4) + X 1 * X 6 + X 2 * X 2 * X 3 - X 2 * X 5 := by
  have := s_ofLists_three 7 2 5 6 0 2 4 resSData
  change (FlagPair.ofLists 7 [2, 5, 6] [0, 2, 4] resSData).s = _
  rw [this, Matrix.det_fin_three]
  simp
  ring

/-- `P - R = h₂ h₅ - h₃ h₄`.

**No consumer here:** a computed check of the eight-cell example of `eq:four-residuals`. -/
theorem resP_sub_resR : resP.s - resR.s = X 2 * X 5 - X 3 * X 4 := by
  rw [resP_s, resR_s]; ring

/-- `Q - S = h₂ h₅ - h₃ h₄`.

**No consumer here:** a computed check of the eight-cell example of `eq:four-residuals`. -/
theorem resQ_sub_resS : resQ.s - resS.s = X 2 * X 5 - X 3 * X 4 := by
  rw [resQ_s, resS_s]; ring

/-- `P - Q = R - S`. -/
theorem resP_sub_resQ : resP.s - resQ.s = resR.s - resS.s := by
  rw [resP_s, resQ_s, resR_s, resS_s]; ring


/-! ## Cuts, heights, areas, connectedness, signs

**No consumer here:** `height_cellF`, `height_cellZ`, `area_res`, `residuals`, the coordinate and
frame-change lemmas `resQ_y`, `resS_y`, `resQ6_s`, `resS6_s`, the `*_connected` lemmas,
`heightSign_source`, `signed_sums_eq`, `no_common_summand` and `h2h5_sub_h3h4_ne` state the
claims of the example of `sec:reduction`, a non-vacuity witness for `prop:last-even` and
`prop:signed-last-even`; no later declaration uses them. -/

open Finset

/-- The last-even cuts at `k = 0`: `0 ≤ j < N`, `j ∈ Y`, `j + 1 ∈ X`, `H(j) > 0`. -/
def cuts {N r : ℕ} (G : FlagPair N r) : Finset ℕ :=
  (range N).filter fun j ↦ j ∈ G.Y ∧ j + 1 ∈ G.X ∧ 0 < G.height j

theorem cuts_cellF : cuts cellF = {2, 6} := by decide
theorem cuts_cellZ : cuts cellZ = {4, 6} := by decide

/-- **No consumer here:** a computed check of the heights of the last-even cuts of the eight-cell
example of `eq:four-residuals`. -/
theorem height_cellF : cellF.height 2 = 2 ∧ cellF.height 6 = 1 := by decide
/-- **No consumer here:** a computed check of the heights of the last-even cuts of the eight-cell
example of `eq:four-residuals`. -/
theorem height_cellZ : cellZ.height 4 = 2 ∧ cellZ.height 6 = 1 := by decide

/-- Removing `j + 1` from `X` and `j` from `Y` gives the four residual flag pairs. -/
theorem residuals :
    (resP.X = cellF.X.erase (2 + 1) ∧ resP.Y = cellF.Y.erase 2) ∧
    (resQ.X = cellF.X.erase (6 + 1) ∧ resQ.Y = cellF.Y.erase 6) ∧
    (resR.X = cellZ.X.erase (4 + 1) ∧ resR.Y = cellZ.Y.erase 4) ∧
    (resS.X = cellZ.X.erase (6 + 1) ∧ resS.Y = cellZ.Y.erase 6) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

theorem area_cellF : cellF.area = 8 := by
  simp [FlagPair.area, Fin.sum_univ_four, cellF, FlagPair.ofLists_x cellFData,
    FlagPair.ofLists_y cellFData]


theorem area_cellZ : cellZ.area = 8 := by
  simp [FlagPair.area, Fin.sum_univ_four, cellZ, FlagPair.ofLists_x cellZData,
    FlagPair.ofLists_y cellZData]

/-- **No consumer here:** a computed check of the areas of the four residuals of the eight-cell
example of `eq:four-residuals`. -/
theorem area_res : resP.area = 7 ∧ resQ.area = 7 ∧ resR.area = 7 ∧ resS.area = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [FlagPair.area, Fin.sum_univ_three, resP, resQ, resR, resS, FlagPair.ofLists_x resPData,
      FlagPair.ofLists_x resQData, FlagPair.ofLists_x resRData, FlagPair.ofLists_x resSData,
      FlagPair.ofLists_y resPData, FlagPair.ofLists_y resQData, FlagPair.ofLists_y resRData,
      FlagPair.ofLists_y resSData]

/-- A flag pair whose rows are given by vectors satisfying the unpadded-connected conditions. -/
theorem unpaddedConnected_of_vec {N r : ℕ} (G : FlagPair N r) (xs ys : Fin r → ℕ)
    (hx : ∀ i, G.x i = xs i) (hy : ∀ i, G.y i = ys i)
    (h : 0 < r ∧ (∀ i : Fin r, i.val = 0 → ys i = 0) ∧ (∀ i : Fin r, i.val + 1 = r → xs i = N) ∧
      (∀ i : Fin r, ys i < xs i) ∧ ∀ i j : Fin r, i.val + 1 = j.val → ys j ≤ xs i) :
    G.UnpaddedConnected := by
  simp only [FlagPair.UnpaddedConnected, hx, hy]
  exact h

theorem cellF_x (i : Fin 4) : cellF.x i = ![3, 4, 6, 7] i := by
  fin_cases i <;> exact FlagPair.ofLists_x cellFData _
theorem cellF_y (i : Fin 4) : cellF.y i = ![0, 2, 4, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_y cellFData _
theorem cellZ_x (i : Fin 4) : cellZ.x i = ![2, 5, 6, 7] i := by
  fin_cases i <;> exact FlagPair.ofLists_x cellZData _
theorem cellZ_y (i : Fin 4) : cellZ.y i = ![0, 2, 4, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_y cellZData _
theorem resP_x (i : Fin 3) : resP.x i = ![4, 6, 7] i := by
  fin_cases i <;> exact FlagPair.ofLists_x resPData _
theorem resP_y (i : Fin 3) : resP.y i = ![0, 4, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_y resPData _
theorem resQ_x (i : Fin 3) : resQ.x i = ![3, 4, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_x resQData _
/-- **No consumer here:** coordinate data for the eight-cell example of `eq:four-residuals`. -/
theorem resQ_y (i : Fin 3) : resQ.y i = ![0, 2, 4] i := by
  fin_cases i <;> exact FlagPair.ofLists_y resQData _
theorem resR_x (i : Fin 3) : resR.x i = ![2, 6, 7] i := by
  fin_cases i <;> exact FlagPair.ofLists_x resRData _
theorem resR_y (i : Fin 3) : resR.y i = ![0, 2, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_y resRData _
theorem resS_x (i : Fin 3) : resS.x i = ![2, 5, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_x resSData _
/-- **No consumer here:** coordinate data for the eight-cell example of `eq:four-residuals`. -/
theorem resS_y (i : Fin 3) : resS.y i = ![0, 2, 4] i := by
  fin_cases i <;> exact FlagPair.ofLists_y resSData _

/-- **No consumer here:** a computed check that the source `cellF` of the eight-cell example of
`eq:four-residuals` is unpadded connected. -/
theorem cellF_connected : cellF.UnpaddedConnected :=
  unpaddedConnected_of_vec cellF _ _ cellF_x cellF_y (by decide)
/-- **No consumer here:** a computed check that the source `cellZ` of the eight-cell example of
`eq:four-residuals` is unpadded connected. -/
theorem cellZ_connected : cellZ.UnpaddedConnected :=
  unpaddedConnected_of_vec cellZ _ _ cellZ_x cellZ_y (by decide)
/-- **No consumer here:** a computed check that the residual `P` of the eight-cell example of
`eq:four-residuals` is unpadded connected. -/
theorem resP_connected : resP.UnpaddedConnected :=
  unpaddedConnected_of_vec resP _ _ resP_x resP_y (by decide)
/-- **No consumer here:** a computed check that the residual `R` of the eight-cell example of
`eq:four-residuals` is unpadded connected. -/
theorem resR_connected : resR.UnpaddedConnected :=
  unpaddedConnected_of_vec resR _ _ resR_x resR_y (by decide)


/-- **No consumer here:** states that the residual `Q` of the example of `sec:reduction` is not
in an unpadded frame at `N = 7`; nothing builds on it. -/
theorem resQ_not_unpadded : ¬ resQ.UnpaddedConnected := by
  intro h
  have := h.2.2.1 ⟨2, by decide⟩ rfl
  rw [resQ_x] at this
  simp at this

/-- **No consumer here:** a companion form of `resQ_not_unpadded` for the residual `S`. -/
theorem resS_not_unpadded : ¬ resS.UnpaddedConnected := by
  intro h
  have := h.2.2.1 ⟨2, by decide⟩ rfl
  rw [resS_x] at this
  simp at this

theorem resQ6Data : FlagPair.ListData 6 [3, 4, 6] [0, 2, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
theorem resS6Data : FlagPair.ListData 6 [2, 5, 6] [0, 2, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The same row lists as `resQ`, in their own unpadded frame `N = 6`. -/
def resQ6 : FlagPair 6 3 := FlagPair.ofLists 6 [3, 4, 6] [0, 2, 4] resQ6Data
/-- The same row lists as `resS`, in their own unpadded frame `N = 6`. -/
def resS6 : FlagPair 6 3 := FlagPair.ofLists 6 [2, 5, 6] [0, 2, 4] resS6Data

/-- **No consumer here:** a computed check that `Q` of the eight-cell example of
`eq:four-residuals` has the same determinant in its own unpadded frame `N = 6`. -/
theorem resQ6_s : resQ6.s = resQ.s :=
  (s_ofLists_three 6 3 4 6 0 2 4 resQ6Data).trans (s_ofLists_three 7 3 4 6 0 2 4 resQData).symm
/-- **No consumer here:** a computed check that `S` of the eight-cell example of
`eq:four-residuals` has the same determinant in its own unpadded frame `N = 6`. -/
theorem resS6_s : resS6.s = resS.s :=
  (s_ofLists_three 6 2 5 6 0 2 4 resS6Data).trans (s_ofLists_three 7 2 5 6 0 2 4 resSData).symm

theorem resQ6_x (i : Fin 3) : resQ6.x i = ![3, 4, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_x resQ6Data _
theorem resQ6_y (i : Fin 3) : resQ6.y i = ![0, 2, 4] i := by
  fin_cases i <;> exact FlagPair.ofLists_y resQ6Data _
theorem resS6_x (i : Fin 3) : resS6.x i = ![2, 5, 6] i := by
  fin_cases i <;> exact FlagPair.ofLists_x resS6Data _
theorem resS6_y (i : Fin 3) : resS6.y i = ![0, 2, 4] i := by
  fin_cases i <;> exact FlagPair.ofLists_y resS6Data _

/-- **No consumer here:** a computed check that `Q` of the eight-cell example of
`eq:four-residuals` is unpadded connected in its own frame `N = 6`. -/
theorem resQ6_connected : resQ6.UnpaddedConnected :=
  unpaddedConnected_of_vec resQ6 _ _ resQ6_x resQ6_y (by decide)
/-- **No consumer here:** a computed check that `S` of the eight-cell example of
`eq:four-residuals` is unpadded connected in its own frame `N = 6`. -/
theorem resS6_connected : resS6.UnpaddedConnected :=
  unpaddedConnected_of_vec resS6 _ _ resS6_x resS6_y (by decide)

/-- The sign `ε(B) = (-1)^{∑_{t ∈ I ∖ Y} H(t)}` of the target. -/
def heightSign {N r : ℕ} (G : FlagPair N r) : ℤ :=
  (-1) ^ (∑ t ∈ range (N + 1) \ G.Y, (G.height t).toNat)

/-- **No consumer here:** a computed check of the signs of the two sources of the eight-cell
example of `eq:four-residuals`. -/
theorem heightSign_source : heightSign cellF = -1 ∧ heightSign cellZ = -1 := by decide

theorem heightSign_res :
    heightSign resP = 1 ∧ heightSign resQ = -1 ∧ heightSign resR = 1 ∧ heightSign resS = -1 := by
  decide

/-- Equality of the full signed sums at `k = 0`: each residual weighted by its sign. -/
theorem signed_sums_eq :
    (heightSign resP : Lam) * resP.s + (heightSign resQ : Lam) * resQ.s =
      (heightSign resR : Lam) * resR.s + (heightSign resS : Lam) * resS.s := by
  obtain ⟨h1, h2, h3, h4⟩ := heightSign_res
  rw [h1, h2, h3, h4]
  have := resP_sub_resQ
  push_cast
  linear_combination this

/-- The evaluation `h_i ↦ i`. -/
noncomputable def evalId : Lam →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) fun i ↦ (i : ℚ)

theorem evalId_res :
    evalId resP.s = -3 ∧ evalId resQ.s = -2 ∧ evalId resR.s = -1 ∧ evalId resS.s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [resP_s, evalId]; norm_num
  · simp [resQ_s, evalId]; norm_num
  · simp [resR_s, evalId]; norm_num
  · simp [resS_s, evalId]; norm_num

/-- No summand on one side equals any summand on the other. -/
theorem no_common_summand :
    resP.s ≠ resR.s ∧ resP.s ≠ resS.s ∧ resQ.s ≠ resR.s ∧ resQ.s ≠ resS.s := by
  obtain ⟨h1, h2, h3, h4⟩ := evalId_res
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at h1; rw [h1] at h3; norm_num at h3
  · rw [h] at h1; rw [h1] at h4; norm_num at h4
  · rw [h] at h2; rw [h2] at h3; norm_num at h3
  · rw [h] at h2; rw [h2] at h4; norm_num at h4

/-- **No consumer here:** a computed check that `h₂ h₅ - h₃ h₄` of the eight-cell example of
`eq:four-residuals` is nonzero. -/
theorem h2h5_sub_h3h4_ne : (X 2 * X 5 - X 3 * X 4 : Lam) ≠ 0 := by
  intro h
  have := congrArg evalId h
  simp [evalId] at this
  norm_num at this

end SkewParityWord.Example
