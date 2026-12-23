/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopM5
import SkewRestorationClock.Cell.PairP4W1

/-!
# A third held pair with `w + 2 ≤ p`: `p = 4`, `w = 1`, `M = 5`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

The source `q5Partner` is `p4Mark' ∘ m5OuterP` and the mate `q5Mate` is `p4Mark' ∘ m5OuterM` (the outers of the
`p = 3` pair of `FreeStopM5`: rotations of each other, `m5OuterP` of height `1, 1, 2, 1, 1`).  The mate has the
plain cuts at the ends of the heads `0, 1, 4, 5` (`2, 4, 6, 16, 18, 20`, from the vanishing of `hAt`), so
`FreeHeadCuts` holds with the heads `2, 3` covered, and `enterBoardData_of_chart_at` gives the board data at the
first head, with `w + 2 = 3 ≤ 4 = p`.

Profile data `(r; g)` computed by `scripts-b/second_pair_search.py` and `scripts-b/pair_m5_data.py`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Grid
  SkewRestorationClock.Strip

set_option synthInstance.maxHeartbeats 1000000

def q5Mate : Profile 13 where
  r := ![1, 2, 1, 1, 2, 2, 3, 3, 2, 3, 2, 3, 1, 1]
  g := ![0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def q5Partner : Profile 13 where
  r := ![1, 2, 2, 3, 2, 3, 3, 2, 3, 1, 1, 2, 1, 1]
  g := ![0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem q5Mate_span : Prof.span q5Mate = 21 := by decide +kernel
theorem q5Partner_span : Prof.span q5Partner = 21 := by decide +kernel

theorem q5Mate_composite :
    normalize q5Mate.cells = normalize (p4Mark'.compose m5OuterM) := by decide +kernel

theorem q5Partner_composite :
    normalize q5Partner.cells = normalize (p4Mark'.compose m5OuterP) := by decide +kernel

/-- **The skew Schur functions of the mate and of the partner are equal.** -/
theorem q5Schur : q5Mate.schur = q5Partner.schur := by
  have h1 : cellSchur q5Mate.cells = cellSchur (p4Mark'.compose m5OuterM) := by
    rw [← cellSchur_normalize q5Mate.cells, q5Mate_composite, cellSchur_normalize]
  have h2 : cellSchur q5Partner.cells = cellSchur (p4Mark'.compose m5OuterP) := by
    rw [← cellSchur_normalize q5Partner.cells, q5Partner_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq p4Mark'_legal m5OuterM_connected m5OuterP_connected
    m5_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem q5Mate_span_eq : Prof.span q5Mate = Prof.span q5Partner := by
  rw [q5Mate_span, q5Partner_span]

/-- The chart of the partner. -/
def q5ChartP : Chart := ⟨m5OuterP, p4Mark'⟩

theorem q5ChartP_proper : IsProperLegalOfPitch q5ChartP 4 :=
  ⟨⟨m5OuterP_connected, by decide +kernel, by decide +kernel, p4Mark'_legal⟩, p4Mark'_period⟩

theorem q5Partner_chartOf : q5ChartP.IsChartOf q5Partner.cells := by
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq q5Partner_composite
  exact ⟨v, hv⟩

theorem q5Mate_rows : profRows q5Mate = {1, 2, 5, 6, 9, 10, 12, 13, 14, 16, 17, 18, 20} := by
  decide +kernel
theorem q5Mate_cols : profCols q5Mate = {1, 2, 4, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20} := by
  decide +kernel

theorem q5_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 21) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 21) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem q5Mate_hAt : hAt (profRows q5Mate, profCols q5Mate) 2 = 0 ∧
    hAt (profRows q5Mate, profCols q5Mate) 4 = 0 ∧ hAt (profRows q5Mate, profCols q5Mate) 6 = 0 ∧
    hAt (profRows q5Mate, profCols q5Mate) 16 = 0 ∧ hAt (profRows q5Mate, profCols q5Mate) 18 = 0 ∧
    hAt (profRows q5Mate, profCols q5Mate) 20 = 0 := by
  rw [q5Mate_rows, q5Mate_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem q5Mate_free_cuts (hm : Prof.span q5Mate = Prof.span q5Partner) :
    IsCut (castBoard q5Mate hm) 2 ∧ IsCut (castBoard q5Mate hm) 4 ∧
      IsCut (castBoard q5Mate hm) 6 ∧ IsCut (castBoard q5Mate hm) 16 ∧
      IsCut (castBoard q5Mate hm) 18 ∧ IsCut (castBoard q5Mate hm) 20 := by
  obtain ⟨h2, h4, h6, h16, h18, h20⟩ := q5Mate_hAt
  have c := fun (d : ℕ) (h1 : 1 ≤ d) (h2' : d ≤ 21)
    (h : hAt (profRows q5Mate, profCols q5Mate) d = 0) =>
    n17_cast_cut q5Mate hm (q5_cut q5Mate q5Mate_span d h1 h2' h)
  exact ⟨c 2 (by norm_num) (by norm_num) h2, c 4 (by norm_num) (by norm_num) h4,
    c 6 (by norm_num) (by norm_num) h6, c 16 (by norm_num) (by norm_num) h16,
    c 18 (by norm_num) (by norm_num) h18, c 20 (by norm_num) (by norm_num) h20⟩

theorem q5ChartP_width : q5ChartP.ω.width = 1 := p4Mark'_width
theorem q5ChartP_span : span q5ChartP.D = 5 := m5OuterP_span

theorem q5_f4 : ¬ m5Cov (span q5ChartP.D - 1) := fun h => h (Or.inr (Or.inr (Or.inl (by
  rw [q5ChartP_span]))))
theorem q5_f5 : ¬ m5Cov (span q5ChartP.D) := fun h => h (Or.inr (Or.inr (Or.inr (by
  rw [q5ChartP_span]))))

/-- **`FreeHeadCuts` of the mate** with the heads `2, 3` covered. -/
theorem q5Mate_freeHeadCuts (hm : Prof.span q5Mate = Prof.span q5Partner) :
    FreeHeadCuts (castBoard q5Mate hm) 4 q5ChartP.ω.width (span q5ChartP.D) m5Cov := by
  obtain ⟨k2, k4, k6, k16, k18, k20⟩ := q5Mate_free_cuts hm
  intro i hi hn
  unfold m5Cov at hn
  rw [q5ChartP_width]
  have hi' : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 := by
    by_contra h; exact hn h
  rcases hi' with rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ hk _ => absurd hk (Nat.not_lt_zero _), by simpa using k2⟩
  · exact ⟨by simpa using k4, by simpa using k6⟩
  · exact ⟨by simpa using k16, by simpa using k18⟩
  · exact ⟨by simpa using k20, by
      have : (5 * 4 + (1 + 1)) = Prof.span q5Partner + 1 := by rw [q5Partner_span]
      rw [this]; exact isCut_top _⟩

/-- **The board data at the first head of the nonribbon chart source `q5Partner`** (`w + 2 ≤ p`). -/
theorem q5_chart_boardData :
    ∃ D : EnterBoardData (Prof.span q5Partner) q5ChartP.ω.width (1 * 4),
      D.LF = Prof.properPaddedInverse q5Partner ∧ D.LH = castBoard q5Mate q5Mate_span_eq :=
  enterBoardData_of_chart_at q5ChartP_proper q5Partner_chartOf q5Partner q5Mate 0
    SkewGluing.translate_zero.symm q5Schur.symm q5Mate_span_eq (p := 4)
    (q5Mate_freeHeadCuts q5Mate_span_eq) (j := 1) le_rfl (by rw [q5ChartP_span]; norm_num)
    m5_f0 m5_f1 q5_f4 q5_f5

end SkewRestorationClock.Cell
