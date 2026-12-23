/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsLargeUnique.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsLargeSource

/-!
# One occurrence of span `p + w` in the new pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

A `ProfileOcc` of span `s` lists positive components `[a (i + 1), a (i + 1) + s]` with increasing
starts.  If the heights of the profile admit one start only, then `O.r ≤ 1`
(`occ_r_le_one_of_unique`).  This holds for the seven composites of `WordsPairsNew` and for the pair
of `Cell.PairP4W1` at `s = p + w`: each source and each mate has exactly one positive component of
span `p + w`.  So `k + 1 < O.r` never holds, and the equality of consecutive child boards
(`equalSourceCells`) has no instance at these pairs.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- The bounded form of "only the start `a₀` carries a window of span `s`", decidable. -/
def UniqueKey (B : Diagram) (s N a₀ : ℕ) : Prop :=
  ∀ a < N, (1 ≤ a ∧ heightB B (a - 1) = 1 ∧ heightB B (a + s) = 1 ∧
    ∀ j < a + s, a ≤ j → 2 ≤ heightB B j) → a = a₀

noncomputable instance (B : Diagram) (s N a₀ : ℕ) : Decidable (UniqueKey B s N a₀) := by
  unfold UniqueKey; infer_instance

/-- **At most one occurrence** when the heights admit one window of span `s`. -/
theorem occ_r_le_one_of_unique {n : ℕ} {PF : Profile n} {B : Diagram}
    (hv : ∃ v, B = translate v PF.cells) {s a₀ : ℕ} (hU : UniqueKey B s (Prof.span PF) a₀)
    {f : Lambda} (O : ProfileOcc PF f s) : O.r ≤ 1 := by
  by_contra hr
  have hr2 : 1 < O.r := by omega
  have key : ∀ i, i < O.r → O.a (i + 1) = a₀ := by
    intro i hi
    have hc := O.flags.comp i hi
    have ei := O.e_eq i hi
    have ha1 : 1 ≤ O.a (i + 1) := cols_pos PF (O.flags.a_mem hi).1
    have hb : O.e i < Prof.span PF := rows_lt_span PF (posComp_b hc).1
    obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp PF hv ha1 hb hc
    rw [ei] at hb hend hpos
    exact hU _ (by omega) ⟨ha1, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩
  have h1 : O.a 1 = a₀ := key 0 (by omega)
  have h2 : O.a 2 = a₀ := key 1 hr2
  have h3 : O.a 1 < O.a 2 := O.flags.a_inc 0 (by omega)
  omega

/-- The cell profile of a connected diagram: at most one occurrence. -/
theorem occ_r_le_one_cell {B : Diagram} (hB : IsConnectedSkew B) {s a₀ : ℕ}
    (hU : UniqueKey B s (span B) a₀) {f : Lambda} (O : ProfileOcc (cellProfile B).2 f s) :
    O.r ≤ 1 := by
  have hv := hB.exists_translate_cells
  have hsp := span_cells_of_translate hv
  exact occ_r_le_one_of_unique hv (by rw [← hsp]; exact hU) O

/-- A `ProfileOcc` of span `5` of the profile of `p4w1_src` has `r ≤ 1`. -/
theorem p4w1_src_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W1.compose srcP4)).2 f 5) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP4W1_legal.isConnectedSkew_compose (D := srcP4) outers_connected.1)
    (a₀ := 8) (by rw [p4w1_src_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `5` of the profile of `p4w1_mat` has `r ≤ 1`. -/
theorem p4w1_mat_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W1.compose matP4)).2 f 5) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP4W1_legal.isConnectedSkew_compose (D := matP4) outers_connected.2.1)
    (a₀ := 4) (by rw [p4w1_mat_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `6` of the profile of `p4w2_src` has `r ≤ 1`. -/
theorem p4w2_src_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W2.compose srcP4)).2 f 6) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP4W2_legal.isConnectedSkew_compose (D := srcP4) outers_connected.1)
    (a₀ := 8) (by rw [p4w2_src_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `6` of the profile of `p4w2_mat` has `r ≤ 1`. -/
theorem p4w2_mat_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W2.compose matP4)).2 f 6) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP4W2_legal.isConnectedSkew_compose (D := matP4) outers_connected.2.1)
    (a₀ := 4) (by rw [p4w2_mat_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `4` of the profile of `p3w1_src` has `r ≤ 1`. -/
theorem p3w1_src_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP3W1.compose srcP3)).2 f 4) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP3W1_legal.isConnectedSkew_compose (D := srcP3) outers_connected.2.2.1)
    (a₀ := 6) (by rw [p3w1_src_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `4` of the profile of `p3w1_matA` has `r ≤ 1`. -/
theorem p3w1_matA_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP3W1.compose matP3A)).2 f 4) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP3W1_legal.isConnectedSkew_compose (D := matP3A) outers_connected.2.2.2.1)
    (a₀ := 12) (by rw [p3w1_matA_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `4` of the profile of `p3w1_matB` has `r ≤ 1`. -/
theorem p3w1_matB_occ_r_le_one {f : Lambda}
    (O : ProfileOcc (cellProfile (markP3W1.compose matP3B)).2 f 4) : O.r ≤ 1 :=
  occ_r_le_one_cell (markP3W1_legal.isConnectedSkew_compose (D := matP3B) outers_connected.2.2.2.2)
    (a₀ := 6) (by rw [p3w1_matB_words.1]; decide +kernel) O

/-- A `ProfileOcc` of span `5` of `p4Src` has `r ≤ 1`. -/
theorem p4Src_occ_r_le_one {f : Lambda} (O : ProfileOcc p4Src f 5) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := p4Mark'.compose p4OuterS) (a₀ := 8)
    ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩
    (by rw [p4Src_span]; decide +kernel) O

/-- A `ProfileOcc` of span `5` of `p4Mate` has `r ≤ 1`. -/
theorem p4Mate_occ_r_le_one {f : Lambda} (O : ProfileOcc p4Mate f 5) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := p4Mark'.compose p4OuterM) (a₀ := 4)
    ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩
    (by rw [p4Mate_span]; decide +kernel) O

end SkewRestorationClock.Strip
