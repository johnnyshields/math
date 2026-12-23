/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsPairP3Setting
import SkewRestorationClock.Cell.CoveredHeadP
import SkewRestorationClock.Cell.FirstHeadDirectSweep
import SkewRestorationClock.Cell.HeadLayoutP

/-!
# A pair of span `22` whose first internal head starts a cell in both reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`: "If both first heads start cells") and «Whole components and the two end
windows» (`lem:windows`).

`tsA`, `tsB` are profiles with `19` rows, `p = 3`, `w = 1`, `M = 7`, span `22`: the composites of
`markP3W1` with the outers `tsO2`, `tsO1` (half-turns of one another).  `tsB` is a Schur mate of
`tsA` (`tsSchur`).  Both have the positive components `[3, 7]` and `[15, 19]` of span
`4 = p + w`, which start at the first internal head `3` in the plain read and, reflected, in the
turned read, and a component of span `1`.  This is the smallest family of held-style pairs in which
the hypothesis of `lem:two-starts` holds (a census of composition boards finds none with `M <= 6`).

* `tsA_comp1`, `tsA_comp2`, `tsB_comp1`, `tsB_comp2`: the components;
* `tsSchur`: `tsA.schur = tsB.schur` by the composition theorem and the half-turn of the outers;
* `ts*_comp*_coveredHeadAtP`: `CoveredHeadAtP` at the heads `1, 2` and `5, 6` for `E = markP3W1.E`
  (the function of each cell is that of `E`: `ts*_cell_schur_comp*`, `tsE_schur`);
* `tsA_headLayoutP`, `tsB_headLayoutP`: the head layout at the chart `(outer, markP3W1)`: the heads
  `1, 2` and `5, 6` covered, the heads `3, 4` free (`fhb_ts*_9`, `fhb_ts*_12`).

The deviations `X_j` (rows `>= 1` of `B_j - A_0`) vanish at every head of `tsA` (exact rationals,
`scripts/find_two_starts.py`), so the pair gives no free run with `X_1 != 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

def tsA : Profile 18 where
  r := ![1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1]
  g := ![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def tsB : Profile 18 where
  r := ![1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1]
  g := ![0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def tsO1 : Profile 3 where
  r := ![2, 2, 3, 2]
  g := ![1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def tsO2 : Profile 3 where
  r := ![2, 3, 2, 2]
  g := ![1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem tsA_span : Prof.span tsA = 22 := by decide +kernel
theorem tsB_span : Prof.span tsB = 22 := by decide +kernel
theorem tsA_rows :
    profRows tsA = {1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21} := by
  decide +kernel
theorem tsA_cols :
    profCols tsA = {1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21} := by
  decide +kernel
theorem tsB_rows :
    profRows tsB = {1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21} := by
  decide +kernel
theorem tsB_cols :
    profCols tsB = {1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21} := by
  decide +kernel

theorem tsA_comp1 : IsPosComp (profRows tsA, profCols tsA) 3 7 := by
  rw [tsA_rows, tsA_cols, isPosComp_iff_bdd]; decide +kernel
theorem tsA_comp2 : IsPosComp (profRows tsA, profCols tsA) 15 19 := by
  rw [tsA_rows, tsA_cols, isPosComp_iff_bdd]; decide +kernel
theorem tsB_comp1 : IsPosComp (profRows tsB, profCols tsB) 3 7 := by
  rw [tsB_rows, tsB_cols, isPosComp_iff_bdd]; decide +kernel
theorem tsB_comp2 : IsPosComp (profRows tsB, profCols tsB) 15 19 := by
  rw [tsB_rows, tsB_cols, isPosComp_iff_bdd]; decide +kernel

theorem tsA_composite :
    normalize tsA.cells = normalize (markP3W1.compose tsO2.cells) := by decide +kernel
theorem tsB_composite :
    normalize tsB.cells = normalize (markP3W1.compose tsO1.cells) := by decide +kernel
theorem tsO_rotate : normalize (rotate tsO1.cells) = normalize tsO2.cells := by decide +kernel
theorem tsO1_connected : IsConnectedSkew tsO1.cells := Profile.isConnectedSkew_cells _
theorem tsO2_connected : IsConnectedSkew tsO2.cells := Profile.isConnectedSkew_cells _

theorem ts_outer_cellSchur : cellSchur tsO1.cells = cellSchur tsO2.cells := by
  rw [← cellSchur_normalize tsO2.cells, ← tsO_rotate, cellSchur_normalize, cellSchur_rotate]

/-- **`tsB` is a Schur mate of `tsA`.** -/
theorem tsSchur : tsA.schur = tsB.schur := by
  have h1 : cellSchur tsA.cells = cellSchur (markP3W1.compose tsO2.cells) := by
    rw [← cellSchur_normalize tsA.cells, tsA_composite, cellSchur_normalize]
  have h2 : cellSchur tsB.cells = cellSchur (markP3W1.compose tsO1.cells) := by
    rw [← cellSchur_normalize tsB.cells, tsB_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq markP3W1_legal tsO2_connected tsO1_connected
    ts_outer_cellSchur.symm
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

/-- The column profile of the inner of `markP3W1`. -/
def tsCol : Profile 3 where
  r := ![1, 1, 1, 1]
  g := ![0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem tsE_translate : ∃ v ∈ ([(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (0, 2), (0, -2), (1, 1),
    (-1, -1), (1, -1), (-1, 1), (3, 0), (-3, 0), (2, 0), (-2, 0), (0, 3), (0, -3), (4, 0),
    (-4, 0)] :
    List (ℤ × ℤ)), markP3W1.E = translate v tsCol.cells := by decide

theorem tsE_schur : cellSchur markP3W1.E = bd toep ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} := by
  obtain ⟨v, -, hv⟩ := tsE_translate
  rw [hv, cellSchur_translate, cellSchur_cells, ← bd_profile_full]
  have e1 : (Finset.univ.image fun i : Fin (3 + 1) => (tsCol.xi i).toNat) = {1, 2, 3, 4} := by
    decide +kernel
  have e2 : (Finset.univ.image fun i : Fin (3 + 1) => (tsCol.zeta i).toNat) = {0, 1, 2, 3} := by
    decide +kernel
  rw [e1, e2]

theorem tsA_cell_schur_comp1 :
    cellSchur (compProfile tsA_comp1).cells = bd toep ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} := by
  rw [cellSchur_cells, compProfile_schur]
  have hr : window (profRows tsA) 3 (7 + 1) = {4, 5, 6, 7} := by rw [tsA_rows]; decide +kernel
  have hc : window (profCols tsA) 3 (7 + 1) = {3, 4, 5, 6} := by rw [tsA_cols]; decide +kernel
  rw [hr, hc]
  have := Grid.bd_toep_shift ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} (by decide) 3
  rw [← this]; congr 1

theorem tsA_comp1_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsA.cells (3 + k) = wordX tsA.cells k ∧ wordY tsA.cells (3 + k) = wordY tsA.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsA.cells (7 - k) = wordX tsA.cells (22 - k) ∧
        wordY tsA.cells (7 - k) = wordY tsA.cells (22 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 1 →
      support (wordX tsA.cells) (wordY tsA.cells) ℓ (3 + (3 + r)) = 1 →
        support (wordX tsA.cells) (wordY tsA.cells) ℓ (3 + r) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsA_rows,
        tsA_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsA_rows,
        tsA_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, Ribbon.wordX_flag, Ribbon.wordY_flag, tsA_rows,
        tsA_cols] <;> decide

theorem tsA_comp1_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) :
    Ribbon.CoveredHeadAtP n markP3W1.E tsA.cells 3 1 j := by
  obtain ⟨hF, hL, hT⟩ := tsA_comp1_checks
  exact Ribbon.coveredHeadAtP_of_component_one tsA (a := 1) (p := 3) (w := 1) (b := 7) n
    tsA_comp1 (by norm_num) (by rw [tsA_span]; omega)
    ((tsA_cell_schur_comp1).trans tsE_schur.symm) hF (by rw [tsA_span]; exact hL) hT h1 h2

theorem tsA_cell_schur_comp2 :
    cellSchur (compProfile tsA_comp2).cells = bd toep ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} := by
  rw [cellSchur_cells, compProfile_schur]
  have hr : window (profRows tsA) 15 (19 + 1) = {16, 17, 18, 19} := by
    rw [tsA_rows]; decide +kernel
  have hc : window (profCols tsA) 15 (19 + 1) = {15, 16, 17, 18} := by
    rw [tsA_cols]; decide +kernel
  rw [hr, hc]
  have := Grid.bd_toep_shift ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} (by decide) 15
  rw [← this]; congr 1

theorem tsA_comp2_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsA.cells (15 + k) = wordX tsA.cells k ∧ wordY tsA.cells (15 + k) = wordY tsA.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsA.cells (19 - k) = wordX tsA.cells (22 - k) ∧
        wordY tsA.cells (19 - k) = wordY tsA.cells (22 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 1 →
      support (wordX tsA.cells) (wordY tsA.cells) ℓ (15 + (3 + r)) = 1 →
        support (wordX tsA.cells) (wordY tsA.cells) ℓ (15 + r) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsA_rows,
        tsA_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsA_rows,
        tsA_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, Ribbon.wordX_flag, Ribbon.wordY_flag, tsA_rows,
        tsA_cols] <;> decide

theorem tsA_comp2_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 5 ≤ j) (h2 : j ≤ 6) :
    Ribbon.CoveredHeadAtP n markP3W1.E tsA.cells 3 1 j := by
  obtain ⟨hF, hL, hT⟩ := tsA_comp2_checks
  exact Ribbon.coveredHeadAtP_of_component_one tsA (a := 5) (p := 3) (w := 1) (b := 19) n
    tsA_comp2 (by norm_num) (by rw [tsA_span]; omega)
    ((tsA_cell_schur_comp2).trans tsE_schur.symm) hF (by rw [tsA_span]; exact hL) hT h1 h2

theorem tsB_cell_schur_comp1 :
    cellSchur (compProfile tsB_comp1).cells = bd toep ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} := by
  rw [cellSchur_cells, compProfile_schur]
  have hr : window (profRows tsB) 3 (7 + 1) = {4, 5, 6, 7} := by
    rw [tsB_rows]; decide +kernel
  have hc : window (profCols tsB) 3 (7 + 1) = {3, 4, 5, 6} := by
    rw [tsB_cols]; decide +kernel
  rw [hr, hc]
  have := Grid.bd_toep_shift ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} (by decide) 3
  rw [← this]; congr 1

theorem tsB_comp1_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsB.cells (3 + k) = wordX tsB.cells k ∧ wordY tsB.cells (3 + k) = wordY tsB.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsB.cells (7 - k) = wordX tsB.cells (22 - k) ∧
        wordY tsB.cells (7 - k) = wordY tsB.cells (22 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 1 →
      support (wordX tsB.cells) (wordY tsB.cells) ℓ (3 + (3 + r)) = 1 →
        support (wordX tsB.cells) (wordY tsB.cells) ℓ (3 + r) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsB_rows,
        tsB_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsB_rows,
        tsB_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, Ribbon.wordX_flag, Ribbon.wordY_flag, tsB_rows,
        tsB_cols] <;> decide

theorem tsB_comp1_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) :
    Ribbon.CoveredHeadAtP n markP3W1.E tsB.cells 3 1 j := by
  obtain ⟨hF, hL, hT⟩ := tsB_comp1_checks
  exact Ribbon.coveredHeadAtP_of_component_one tsB (a := 1) (p := 3) (w := 1) (b := 7) n
    tsB_comp1 (by norm_num) (by rw [tsB_span]; omega)
    ((tsB_cell_schur_comp1).trans tsE_schur.symm) hF (by rw [tsB_span]; exact hL) hT h1 h2

theorem tsB_cell_schur_comp2 :
    cellSchur (compProfile tsB_comp2).cells = bd toep ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} := by
  rw [cellSchur_cells, compProfile_schur]
  have hr : window (profRows tsB) 15 (19 + 1) = {16, 17, 18, 19} := by
    rw [tsB_rows]; decide +kernel
  have hc : window (profCols tsB) 15 (19 + 1) = {15, 16, 17, 18} := by
    rw [tsB_cols]; decide +kernel
  rw [hr, hc]
  have := Grid.bd_toep_shift ({1, 2, 3, 4} : Finset ℕ) {0, 1, 2, 3} (by decide) 15
  rw [← this]; congr 1

theorem tsB_comp2_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsB.cells (15 + k) = wordX tsB.cells k ∧ wordY tsB.cells (15 + k) = wordY tsB.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX tsB.cells (19 - k) = wordX tsB.cells (22 - k) ∧
        wordY tsB.cells (19 - k) = wordY tsB.cells (22 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 1 →
      support (wordX tsB.cells) (wordY tsB.cells) ℓ (15 + (3 + r)) = 1 →
        support (wordX tsB.cells) (wordY tsB.cells) ℓ (15 + r) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsB_rows,
        tsB_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [Ribbon.wordX_flag, Ribbon.wordY_flag, tsB_rows,
        tsB_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, Ribbon.wordX_flag, Ribbon.wordY_flag, tsB_rows,
        tsB_cols] <;> decide

theorem tsB_comp2_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 5 ≤ j) (h2 : j ≤ 6) :
    Ribbon.CoveredHeadAtP n markP3W1.E tsB.cells 3 1 j := by
  obtain ⟨hF, hL, hT⟩ := tsB_comp2_checks
  exact Ribbon.coveredHeadAtP_of_component_one tsB (a := 5) (p := 3) (w := 1) (b := 19) n
    tsB_comp2 (by norm_num) (by rw [tsB_span]; omega)
    ((tsB_cell_schur_comp2).trans tsE_schur.symm) hF (by rw [tsB_span]; exact hL) hT h1 h2


theorem tsO2_span : span tsO2.cells = 7 := by decide +kernel
theorem tsO1_span : span tsO1.cells = 7 := by decide +kernel

theorem fhb_tsA_9 :
    FirstHeadBetween (selC tsA) (selI tsA) 9 21 1 (by rw [tsA_span]) (by rw [tsA_span]; omega)
      (by rw [tsA_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_tsA_12 :
    FirstHeadBetween (selC tsA) (selI tsA) 12 21 1 (by rw [tsA_span]) (by rw [tsA_span]; omega)
      (by rw [tsA_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

/-- **The layout of the internal heads of `tsA`**: the cells `[3, 7]`, `[15, 19]` cover the heads
`1, 2` and `5, 6`; the heads `3, 4` are free. -/
theorem tsA_headLayoutP (n : ℕ) :
    Ribbon.HeadLayoutPAt n ⟨tsO2.cells, markP3W1⟩ 3 tsA := by
  have hw : (⟨tsO2.cells, markP3W1⟩ : Chart).ω.width = 1 := markP3W1_width
  have hsD : span (⟨tsO2.cells, markP3W1⟩ : Chart).D = 7 := tsO2_span
  refine ⟨fun a l => (a = 1 ∨ a = 5) ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha, rfl⟩ j h1 h2
    rw [hw]
    rcases ha with rfl | rfl
    · exact tsA_comp1_coveredHeadAtP n h1 h2
    · exact tsA_comp2_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 3 ∨ j = 4 := by
      by_contra hcon
      by_cases h : 1 ≤ j ∧ j ≤ 2
      · exact hfree 1 1 ⟨Or.inl rfl, rfl⟩ ⟨by omega, by omega⟩
      · exact hfree 5 1 ⟨Or.inr rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl | rfl
    · exact Ribbon.fhb_conv (by norm_num) (by rw [hsD]) hw fhb_tsA_9
    · exact Ribbon.fhb_conv (by norm_num) (by rw [hsD]) hw fhb_tsA_12

theorem fhb_tsB_9 :
    FirstHeadBetween (selC tsB) (selI tsB) 9 21 1 (by rw [tsB_span]) (by rw [tsB_span]; omega)
      (by rw [tsB_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_tsB_12 :
    FirstHeadBetween (selC tsB) (selI tsB) 12 21 1 (by rw [tsB_span]) (by rw [tsB_span]; omega)
      (by rw [tsB_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

/-- **The layout of the internal heads of `tsB`**: the cells `[3, 7]`, `[15, 19]` cover the heads
`1, 2` and `5, 6`; the heads `3, 4` are free. -/
theorem tsB_headLayoutP (n : ℕ) :
    Ribbon.HeadLayoutPAt n ⟨tsO1.cells, markP3W1⟩ 3 tsB := by
  have hw : (⟨tsO1.cells, markP3W1⟩ : Chart).ω.width = 1 := markP3W1_width
  have hsD : span (⟨tsO1.cells, markP3W1⟩ : Chart).D = 7 := tsO1_span
  refine ⟨fun a l => (a = 1 ∨ a = 5) ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha, rfl⟩ j h1 h2
    rw [hw]
    rcases ha with rfl | rfl
    · exact tsB_comp1_coveredHeadAtP n h1 h2
    · exact tsB_comp2_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 3 ∨ j = 4 := by
      by_contra hcon
      by_cases h : 1 ≤ j ∧ j ≤ 2
      · exact hfree 1 1 ⟨Or.inl rfl, rfl⟩ ⟨by omega, by omega⟩
      · exact hfree 5 1 ⟨Or.inr rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl | rfl
    · exact Ribbon.fhb_conv (by norm_num) (by rw [hsD]) hw fhb_tsB_9
    · exact Ribbon.fhb_conv (by norm_num) (by rw [hsD]) hw fhb_tsB_12

end SkewRestorationClock.Strip
