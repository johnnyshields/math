/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Cell.SourceFunction
import SkewRestorationClock.Grid.FreeActionPairedAuto
import SkewRestorationClock.Grid.ChartCompare
import SkewRestorationClock.Grid.PosCompReflect

/-!
# The entries of `P_+ + P_-` at the corners of the cells

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, proof): "Each full cell corner contributes `1/χ` per occurrence, proving the
assertion about starts."

For a positive component `[g, y]` of the flags of a profile `P`, the proper board has the cuts at `g`
and at `y + 1`, and the entry `(g, y)` of its projection is the entry `L(g, y)` of the board
(`projOp_corner_of_cuts`, `projOp_corner_of_comp`): the corner of the cell.  When every positive
component of span at least `p` is a cell of span `s = p + w` (`hcells`), the entry `(a, a + s)` of the
projection vanishes unless `[a, a + s]` is a positive component (`projOp_entry_zero_of_cells`), and the
same holds for the turned board with the component `[m - a - s, m - a]`
(`projOp_antiT_entry_zero_of_cells`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries

/-- **The corner of a block between two cuts.**  The entry `(g, y)` of the projection of a board `L`
with the cuts at `g` and `y + 1` is `L(g, y)`. -/
theorem projOp_corner_of_cuts {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g y : Fin (m + 1)) (hgy : (g : ℕ) ≤ y) (c1 : IsCut L g) (c2 : IsCut L (y + 1))
    (hU : constantCoeff (unitU m L jtSeries) = 1) :
    projOp m L jtSeries g y = L g y := by
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) = 1 := constantCoeff_jtSeries
  have hUi : constantCoeff (unitU m L jtSeries)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hU]; simp
  have hV : constantCoeff (valueV m L jtSeries) = 1 := by
    unfold valueV; rw [map_mul, hU, hH, one_mul]
  rw [projOp_eq]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single g]
    · rw [mulMat_apply, mulMat_apply, if_pos le_rfl, if_pos le_rfl]
      simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
      rw [hUi, hV]
      ring
    · intro k _ hk
      by_cases hkg : (k : ℕ) ≤ g
      · have hlt : (k : ℕ) < g := lt_of_le_of_ne hkg (fun h => hk (Fin.ext h))
        have := c1 k y hlt hgy
        rw [Operators.ext_fin] at this
        rw [this, mul_zero]
      · rw [mulMat_apply, if_neg hkg, zero_mul]
    · intro h; exact absurd (Finset.mem_univ g) h
  · intro l _ hl
    by_cases hyl : (y : ℕ) ≤ l
    · have hlt : (y : ℕ) < l := lt_of_le_of_ne hyl (fun h => hl (Fin.ext h.symm))
      have : ∑ k, mulMat m (unitU m L jtSeries)⁻¹ g k * L k l = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkg : (k : ℕ) ≤ g
        · have := c2 k l (by omega) (by omega)
          rw [Operators.ext_fin] at this
          rw [this, mul_zero]
        · rw [mulMat_apply, if_neg hkg, zero_mul]
      rw [this, zero_mul]
    · rw [mulMat_apply (valueV m L jtSeries) l y, if_neg hyl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- **The corner of a positive component of a profile**: the entry `(g, y)` of the projection of the
proper board is `L(g, y)`. -/
theorem projOp_corner_of_comp {n : ℕ} (P : Profile n) {g y : ℕ}
    (h : IsPosComp (profRows P, profCols P) g y) :
    projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
        ⟨g, by have := rows_lt_span P (posComp_b h).1; have := h.1; omega⟩
        ⟨y, by have := rows_lt_span P (posComp_b h).1; have := h.1; omega⟩ =
      Prof.properPaddedInverse P ⟨g, by have := rows_lt_span P (posComp_b h).1; have := h.1; omega⟩
        ⟨y, by have := rows_lt_span P (posComp_b h).1; have := h.1; omega⟩ := by
  have hyl := rows_lt_span P (posComp_b h).1
  have hgy := h.1
  have hg1 : 1 ≤ g := by have := cols_pos _ (posComp_a h).1; omega
  have c1 : IsCut (Prof.properPaddedInverse P) g :=
    isCut_of_hAt_zero P hg1 (by omega) h.2.1
  have c2 : IsCut (Prof.properPaddedInverse P) (y + 1) :=
    isCut_of_hAt_zero P (by omega) (by omega) h.2.2.2
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have h0 := Prof.properPadded_zero_notMem P
  exact projOp_corner_of_cuts _ _ _ (show g ≤ y from hgy.le) c1 c2 (Domino.constantCoeff_unitU hL h0)

/-- **A nonzero entry of reach `s = p + w` of the projection lies at a cell** when every positive
component of span at least `p` has span `s`. -/
theorem projOp_entry_zero_of_cells {n p s : ℕ} (P : Profile n) (hp0 : 0 < p) (hp : p ≤ s)
    (hcells : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A → B = A + s)
    (a b : Fin (Prof.span P + 1)) (hab : (b : ℕ) = a + s)
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries a b ≠ 0) :
    IsPosComp (profRows P, profCols P) a b := by
  have hs : (a : ℕ) < b := by omega
  obtain ⟨A, B, hc, hA, hB⟩ := posComp_of_projOp_ne_zero P a b hs hne
  have := hcells A B hc (by omega)
  have e1 : A = a := by omega
  have e2 : B = b := by omega
  rw [← e1, ← e2]; exact hc

/-- **The corner of a positive component in the turned reading**: the entry `(m - y, m - g)` of the
projection of the turned board is `L(g, y)`. -/
theorem projOp_antiT_corner_of_comp {n : ℕ} (P : Profile n) {g y : ℕ}
    (h : IsPosComp (profRows P, profCols P) g y) :
    projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries
        ⟨Prof.span P - y, by have := rows_lt_span P (posComp_b h).1; omega⟩
        ⟨Prof.span P - g, by have := h.1; omega⟩ =
      Prof.properPaddedInverse P ⟨g, by have := rows_lt_span P (posComp_b h).1; have := h.1; omega⟩
        ⟨y, by have := rows_lt_span P (posComp_b h).1; have := h.1; omega⟩ := by
  have hyl := rows_lt_span P (posComp_b h).1
  have hgy := h.1
  have hg1 : 1 ≤ g := by have := cols_pos _ (posComp_a h).1; omega
  have c1 : IsCut (antiT (Prof.properPaddedInverse P)) (Prof.span P - y) :=
    isCut_antiT_of_hAt P (by omega) (by omega)
      (by rw [show Prof.span P + 1 - (Prof.span P - y) = y + 1 by omega]; exact h.2.2.2)
  have c2 : IsCut (antiT (Prof.properPaddedInverse P)) (Prof.span P - g + 1) :=
    isCut_antiT_of_hAt P (by omega) (by omega)
      (by rw [show Prof.span P + 1 - (Prof.span P - g + 1) = g by omega]; exact h.2.1)
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have h0 := Prof.properPadded_zero_notMem P
  have hl := Prof.properPadded_last_notMem P
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hl
  rw [projOp_corner_of_cuts _ _ _ (show Prof.span P - y ≤ Prof.span P - g by omega) c1 c2
    (Domino.constantCoeff_unitU hL' h0'), antiT_apply]
  congr 1 <;> ext <;> simp [Fin.val_rev] <;> omega

/-- **A nonzero entry of reach `s` of the turned projection lies at the reflection of a cell.** -/
theorem projOp_antiT_entry_zero_of_cells {n p s : ℕ} (P : Profile n) (hp0 : 0 < p) (hp : p ≤ s)
    (hcells : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A → B = A + s)
    (a b : Fin (Prof.span P + 1)) (hab : (b : ℕ) = a + s)
    (hne : projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries a b ≠ 0) :
    IsPosComp (profRows P, profCols P) (Prof.span P - b) (Prof.span P - a) := by
  have hs : (a : ℕ) < b := by omega
  obtain ⟨A, B, hc, hA, hB⟩ := posComp_of_projOp_antiT_ne_zero P a b hs hne
  have := hcells A B hc (by omega)
  have e1 : A = Prof.span P - b := by omega
  have e2 : B = Prof.span P - a := by omega
  rw [← e1, ← e2]; exact hc

open Classical in
/-- **The plain entry of reach `s` at `a`**: `κ` at a cell, `0` elsewhere. -/
theorem entry_plain {n p s : ℕ} (P : Profile n) (hp0 : 0 < p) (hp : p ≤ s)
    (hcells : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A → B = A + s) (κ : LambdaField)
    (hκ : ∀ g y, IsPosComp (profRows P, profCols P) g y → y = g + s →
      Operators.ext (Prof.properPaddedInverse P) g y = κ) (a : ℕ) :
    Operators.ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + s) =
      if IsPosComp (profRows P, profCols P) a (a + s) then κ else 0 := by
  by_cases h : IsPosComp (profRows P, profCols P) a (a + s)
  · rw [if_pos h]
    have hyl := rows_lt_span P (posComp_b h).1
    have hge := h.1
    have hlt1 : a < Prof.span P + 1 := by omega
    have hlt2 : a + s < Prof.span P + 1 := by omega
    have hc := projOp_corner_of_comp P h
    have e1 : Operators.ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + s) =
        projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries ⟨a, hlt1⟩ ⟨a + s, hlt2⟩ := by
      simp [Operators.ext, hlt1, hlt2]
    have e2 : Operators.ext (Prof.properPaddedInverse P) a (a + s) =
        Prof.properPaddedInverse P ⟨a, hlt1⟩ ⟨a + s, hlt2⟩ := by
      simp [Operators.ext, hlt1, hlt2]
    rw [e1, hc, ← e2]
    exact hκ a (a + s) h rfl
  · rw [if_neg h]
    unfold Operators.ext
    split_ifs with hin
    · by_contra hne
      exact h (projOp_entry_zero_of_cells P hp0 hp hcells ⟨a, hin.1⟩ ⟨a + s, hin.2⟩ rfl hne)
    · rfl

open Classical in
/-- **The turned entry of reach `s` at `a`**: `κ` at the reflection of a cell, `0` elsewhere. -/
theorem entry_turn {n p s : ℕ} (P : Profile n) (hp0 : 0 < p) (hp : p ≤ s)
    (hcells : ∀ A B, IsPosComp (profRows P, profCols P) A B → p ≤ B - A → B = A + s) (κ : LambdaField)
    (hκ : ∀ g y, IsPosComp (profRows P, profCols P) g y → y = g + s →
      Operators.ext (Prof.properPaddedInverse P) g y = κ) (a : ℕ) :
    Operators.ext (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) a (a + s) =
      if IsPosComp (profRows P, profCols P) (Prof.span P - (a + s)) (Prof.span P - a) then κ
      else 0 := by
  by_cases h : IsPosComp (profRows P, profCols P) (Prof.span P - (a + s)) (Prof.span P - a)
  · rw [if_pos h]
    have hyl := rows_lt_span P (posComp_b h).1
    have hge := h.1
    have hga := cols_pos _ (posComp_a h).1
    have hlt1 : a < Prof.span P + 1 := by omega
    have hlt2 : a + s < Prof.span P + 1 := by omega
    have hc := projOp_antiT_corner_of_comp P h
    have e1 : Operators.ext (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) a
        (a + s) = projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries ⟨a, hlt1⟩
          ⟨a + s, hlt2⟩ := by simp [Operators.ext, hlt1, hlt2]
    have e2 : Operators.ext (Prof.properPaddedInverse P) (Prof.span P - (a + s)) (Prof.span P - a) =
        Prof.properPaddedInverse P ⟨Prof.span P - (a + s), by omega⟩ ⟨Prof.span P - a, by omega⟩ := by
      simp [Operators.ext]
    rw [e1]
    have e5 : projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries ⟨a, hlt1⟩
        ⟨a + s, hlt2⟩ = projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries
        ⟨Prof.span P - (Prof.span P - a), by omega⟩
        ⟨Prof.span P - (Prof.span P - (a + s)), by omega⟩ := by
      congr 1 <;> exact Fin.ext (by simp only; omega)
    rw [e5, hc, ← e2]
    exact hκ _ _ h (by omega)
  · rw [if_neg h]
    unfold Operators.ext
    split_ifs with hin
    · by_contra hne
      exact h (by
        have := projOp_antiT_entry_zero_of_cells P hp0 hp hcells ⟨a, hin.1⟩ ⟨a + s, hin.2⟩ rfl hne
        exact this)
    · rfl

end SkewRestorationClock.Cell
