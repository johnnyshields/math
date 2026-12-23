/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstDefect
import SkewRestorationBash.Exit.CellsSameIndexZero
import SkewRestorationBash.Exit.CellsFirstHeadResidue

/-!
# The first-grid and grid-zero inputs of a run, from rank-one defects

A column times the defect row `ρ` (with `ρ_w = 1`) vanishes on every tangent `t_d`, so each first-grid
statement on tangents follows from the corresponding window statement:

* `first_grid_diff_lt_one_of_defect` is the mate-minus-source input at the grid `1` from a window
  difference `u ρ` (the terminal first defect);
* `first_grid_cal_lt_one_of_native` is the half-turn calibration at the grid `1` from source windows
  equal to the native zero models up to a column times `ρ` (the native gap `δ e_0 ρ`, or no
  difference at all);
* `nativeContactAt_of_zero_rows` is the native contact identity at the first node of a run from the
  zero source windows there and the positive-index rows of the grid-`0` windows being the native zero
  values.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- A column times the defect row annihilates every tangent. -/
theorem vecMulVec_gapRow_mulVec_td {w : ℕ} (T : PowerSeries CohField)
    (hT : PowerSeries.coeff 0 T = 1) (u : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) :
    Matrix.vecMulVec u (gapRow w T) *ᵥ tdVec w d hd (gapRow w T) = 0 := by
  have h := row_sum_td_zero (gapRow w T) (gapRow_last T hT) (gapRow w T) 1
    (fun l => by rw [one_mul]) d hd
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
  have : ∀ l : Fin (w + 1), u i * gapRow w T l * tdVec w d hd (gapRow w T) l =
      u i * (gapRow w T l * tdVec w d hd (gapRow w T) l) := fun l => by ring
  simp only [this, ← Finset.mul_sum, h, mul_zero]

theorem centralInfinity_zero_lt_one (S : ℕ) : centralInfinity S (0 : CohField) < 1 := by
  rw [map_zero]; exact zero_lt_one

/-- **The mate-minus-source input at the grid `1`, from the terminal first defect.** -/
theorem first_grid_diff_lt_one_of_defect {F H : Diagram} {n p w S : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (T : PowerSeries CohField)
    (hT : PowerSeries.coeff 0 T = 1)
    (hdef : ∃ u : Fin (w + 1) → CohField,
      headWin hHT p w 1 - headWin hFT p w 1 = Matrix.vecMulVec u (gapRow w T))
    (d : ℕ) (hd : d < w + 1) :
    ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1 := by
  intro i
  obtain ⟨u, hu⟩ := hdef
  rw [hu, vecMulVec_gapRow_mulVec_td T hT u hd, Pi.zero_apply]
  exact centralInfinity_zero_lt_one S

/-- **The half-turn calibration at the grid `1`, from native source windows.**  The source windows at
the grid `1` equal the native zero models up to a column times `ρ`: no difference when the source bit
is zero and the grid is free, the native gap `δ e_0 ρ` otherwise. -/
theorem first_grid_cal_lt_one_of_native {F : Diagram} {n p w S : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead w)
    (T : PowerSeries CohField) (hT : PowerSeries.coeff 0 T = 1)
    (hN : ∃ c : Fin (w + 1) → CohField,
      headWin hFT p w 1 = N.zeroModel + Matrix.vecMulVec c (gapRow w T))
    (hO : ∃ c : Fin (w + 1) → CohField,
      headWin hFrT p w 1 = O.zeroModel + Matrix.vecMulVec c (gapRow w T))
    (d : ℕ) (hd : d < w + 1) :
    ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd (gapRow w T)) i) < 1 := by
  intro i
  obtain ⟨c, hc⟩ := hN
  obtain ⟨c', hc'⟩ := hO
  have e : (N.zeroModel - O.zeroModel) - (headWin hFT p w 1 - headWin hFrT p w 1) =
      Matrix.vecMulVec c' (gapRow w T) - Matrix.vecMulVec c (gapRow w T) := by
    rw [hc, hc']; abel
  rw [e, Matrix.sub_mulVec, vecMulVec_gapRow_mulVec_td T hT c' hd,
    vecMulVec_gapRow_mulVec_td T hT c hd, sub_zero, Pi.zero_apply]
  exact centralInfinity_zero_lt_one S

/-- **The native contact identity at a node of a run.**  The source windows at the node `s` are the
native zero models, and the positive-index rows of the grid-`0` source windows are the native zero
values. -/
theorem nativeContactAt_of_zero_rows {F : Diagram} {n p w s : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead w)
    (hs : headWin hFT p w s = N.zeroModel) (hsr : headWin hFrT p w s = O.zeroModel)
    (h0 : ∀ i j : Fin (w + 1), i ≠ 0 → headWin hFT p w 0 i j = N.zeroModel i j)
    (h0r : ∀ i j : Fin (w + 1), i ≠ 0 → headWin hFrT p w 0 i j = O.zeroModel i j) :
    NativeContactAt hFT hFrT p w s :=
  ⟨fun i j hi => by rw [hs, h0 i j hi], fun i j hi => by rw [hsr, h0r i j hi]⟩

/-- **The positive-index rows of the source's grid-`0` windows are the native zero values.**  This is
the one grid-`0` input of the native contact identity.  It holds with equality of the whole window when
the grid-`0` window of the source is the native zero model; the `q = 0` analog of
`free_head_window_eq_model` that would give this is not in the tree. -/
def Grid0Rows {F : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w : ℕ)
    (N O : H8NativeRead w) : Prop :=
  (∀ i j : Fin (w + 1), i ≠ 0 → headWin hFT p w 0 i j = N.zeroModel i j) ∧
    ∀ i j : Fin (w + 1), i ≠ 0 → headWin hFrT p w 0 i j = O.zeroModel i j

/-- **The native contact identity at a zero node, from `Grid0Rows`.** -/
theorem nativeContactAt_of_grid0Rows {F : Diagram} {n p w s : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead w)
    (hs : headWin hFT p w s = N.zeroModel) (hsr : headWin hFrT p w s = O.zeroModel)
    (h0 : Grid0Rows hFT hFrT p w N O) : NativeContactAt hFT hFrT p w s :=
  nativeContactAt_of_zero_rows hFT hFrT N O hs hsr h0.1 h0.2

end SkewRestorationBash
