/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsLargeBridge.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPairP4Check
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Strip.WordsEqualCells
import SkewRestorationClock.Grid.LargeOnGridComposite

/-!
# Grid positions of positive components from the heights, without `GridBase`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`LargeHeights B p w N` (`WordsPairsNew`) says that a stretch `[a, e)` of height at least `2`,
bounded by height `1` and of length at least `p`, starts at a multiple of `p` and ends at residue
`w`.  For a profile `PF` whose cells are a translate of `B`:
* `posComp_grid_of_largeHeights`: a positive component of span at least `p` starts at a multiple
  of `p` (at least `p`) and ends at residue `w`;
* `largeOnGrid_of_largeHeights`: `LargeOnGrid PF p w`;
* `occOnGrid_of_largeHeights_len`, `occOnGrid_of_largeHeights`: the occurrence starts of a prime of
  span `t p + w`, `t ≥ 1`, are grid positions (the conclusion of `occOnGrid_of_gridBase_len`,
  `occOnGrid_of_gridBase`, with `LargeHeights` in place of `GridBase`).

The seven composites of `WordsPairsNew` and the pair of `Cell.PairP4W1` satisfy the hypotheses, so
their profiles are `LargeOnGrid` (`*_largeOnGrid`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- **A positive component of span at least `p` is on the grid** (from `LargeHeights`). -/
theorem posComp_grid_of_largeHeights {n p w : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) (hLH : LargeHeights B p w (Prof.span PF)) {a b : ℕ}
    (h : IsPosComp (profRows PF, profCols PF) a b) (hs : p ≤ b - a) :
    1 ≤ a ∧ b < Prof.span PF ∧ a % p = 0 ∧ b % p = w := by
  have ha1 : 1 ≤ a := cols_pos PF (posComp_a h).1
  have hb : b < Prof.span PF := rows_lt_span PF (posComp_b h).1
  have hab : a < b := h.1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp PF hv ha1 hb h
  obtain ⟨x, y⟩ := hLH a b ha1 (by omega) hb.le h0 hend hpos
  exact ⟨ha1, hb, x, y⟩

/-- **`LargeOnGrid` from `LargeHeights`.** -/
theorem largeOnGrid_of_largeHeights {n p w : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) (hLH : LargeHeights B p w (Prof.span PF)) :
    LargeOnGrid PF p w := by
  intro A B' hAB hs
  obtain ⟨-, -, h1, h2⟩ := posComp_grid_of_largeHeights hv hLH hAB hs
  have hle : A / p ≤ B' / p := Nat.div_le_div_right (by have := hAB.1; omega)
  have hsum : A / p + (B' / p - A / p) = B' / p := by omega
  refine ⟨A / p, B' / p - A / p, ?_, ?_⟩
  · exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)).symm
  · rw [hsum]
    have := Nat.div_add_mod B' p
    rw [Nat.mul_comm] at this
    omega

/-- **The occurrence starts of a prime of span `t p + w` are grid positions** (from
`LargeHeights`). -/
theorem occOnGrid_of_largeHeights_len {n t p w M : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) (hsp : Prof.span PF = M * p + w)
    (hLH : LargeHeights B p w (Prof.span PF)) (ht : 1 ≤ t) {f : Lambda} {s : ℕ}
    (hs : s = t * p + w) (O : ProfileOcc PF f s) :
    ∀ j, 1 ≤ j → j ≤ O.r → ∃ c, O.a j = c * p ∧ 1 ≤ c ∧ c + t < M := by
  intro j hj1 hjr
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi' : i < O.r := by omega
  have hc := O.flags.comp i hi'
  have ei := O.e_eq i hi'
  have hc' : IsPosComp (profRows PF, profCols PF) (O.a (i + 1))
      (O.a (i + 1) + (t * p + w)) := by
    rw [← hs, ← ei]; exact hc
  have htp : p ≤ t * p := Nat.le_mul_of_pos_left p ht
  obtain ⟨ha1, hb, hmod, -⟩ := posComp_grid_of_largeHeights hv hLH hc' (by omega)
  obtain ⟨c, hcc⟩ : ∃ c, O.a (i + 1) = c * p := ⟨O.a (i + 1) / p, (Nat.div_mul_cancel
    (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
  refine ⟨c, hcc, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hcc; omega
    · exact h
  · have h1 : (c + t) * p < M * p := by
      have : (c + t) * p = c * p + t * p := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1

/-- **`OccOnGrid` from `LargeHeights`** (primes of span `p + w`). -/
theorem occOnGrid_of_largeHeights {n p w M : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) (hsp : Prof.span PF = M * p + w)
    (hLH : LargeHeights B p w (Prof.span PF)) {f : Lambda} {s : ℕ} (hs : s = p + w)
    (O : ProfileOcc PF f s) : OccOnGrid O p M := by
  intro j hj1 hjr
  obtain ⟨c, hc, hc1, hc2⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by omega) O j hj1 hjr
  exact ⟨c, hc1, by omega, hc⟩

/-- `LargeOnGrid` of the cell profile of a connected diagram from `LargeHeights`. -/
theorem largeOnGrid_cell_of_largeHeights {B : Diagram} {p w : ℕ}
    (hB : IsConnectedSkew B) (hLH : LargeHeights B p w (span B)) :
    LargeOnGrid (cellProfile B).2 p w := by
  have hv := hB.exists_translate_cells
  have hsp := span_cells_of_translate hv
  exact largeOnGrid_of_largeHeights hv (by rw [← hsp]; exact hLH)

theorem p4w1_src_largeOnGrid : LargeOnGrid (cellProfile (markP4W1.compose srcP4)).2 4 1 :=
  largeOnGrid_cell_of_largeHeights
    (markP4W1_legal.isConnectedSkew_compose (D := srcP4) outers_connected.1)
    (by rw [p4w1_src_words.1]; exact p4w1_src_largeHeights)

theorem p4w1_mat_largeOnGrid : LargeOnGrid (cellProfile (markP4W1.compose matP4)).2 4 1 :=
  largeOnGrid_cell_of_largeHeights
    (markP4W1_legal.isConnectedSkew_compose (D := matP4) outers_connected.2.1)
    (by rw [p4w1_mat_words.1]; exact p4w1_mat_largeHeights)

theorem p4w2_src_largeOnGrid : LargeOnGrid (cellProfile (markP4W2.compose srcP4)).2 4 2 :=
  largeOnGrid_cell_of_largeHeights
    (markP4W2_legal.isConnectedSkew_compose (D := srcP4) outers_connected.1)
    (by rw [p4w2_src_words.1]; exact p4w2_src_largeHeights)

theorem p4w2_mat_largeOnGrid : LargeOnGrid (cellProfile (markP4W2.compose matP4)).2 4 2 :=
  largeOnGrid_cell_of_largeHeights
    (markP4W2_legal.isConnectedSkew_compose (D := matP4) outers_connected.2.1)
    (by rw [p4w2_mat_words.1]; exact p4w2_mat_largeHeights)

theorem p3w1_src_largeOnGrid : LargeOnGrid (cellProfile (markP3W1.compose srcP3)).2 3 1 :=
  largeOnGrid_cell_of_largeHeights
    (markP3W1_legal.isConnectedSkew_compose (D := srcP3) outers_connected.2.2.1)
    (by rw [p3w1_src_words.1]; exact p3w1_src_largeHeights)

theorem p3w1_matA_largeOnGrid : LargeOnGrid (cellProfile (markP3W1.compose matP3A)).2 3 1 :=
  largeOnGrid_cell_of_largeHeights
    (markP3W1_legal.isConnectedSkew_compose (D := matP3A) outers_connected.2.2.2.1)
    (by rw [p3w1_matA_words.1]; exact p3w1_matA_largeHeights)

theorem p3w1_matB_largeOnGrid : LargeOnGrid (cellProfile (markP3W1.compose matP3B)).2 3 1 :=
  largeOnGrid_cell_of_largeHeights
    (markP3W1_legal.isConnectedSkew_compose (D := matP3B) outers_connected.2.2.2.2)
    (by rw [p3w1_matB_words.1]; exact p3w1_matB_largeHeights)

theorem p4Src_largeOnGrid : LargeOnGrid p4Src 4 1 :=
  largeOnGrid_of_largeHeights (B := p4Mark'.compose p4OuterS)
    ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩
    (by rw [p4Src_span]; exact p4Src_largeHeights)

theorem p4Mate_largeOnGrid : LargeOnGrid p4Mate 4 1 :=
  largeOnGrid_of_largeHeights (B := p4Mark'.compose p4OuterM)
    ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩
    (by rw [p4Mate_span]; exact p4Mate_largeHeights)

end SkewRestorationClock.Strip
