/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopB20Chart
import SkewRestorationClock.Cell.FreeStopChart

/-!
# A second held pair: a nonribbon chart source with free heads `0, 1, 4, 5` (`p = 3`, `w = 2`, `M = 5`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

The source `m5Partner` is `pairMark ∘ m5OuterP` and the mate `m5Mate` is `pairMark ∘ m5OuterM`, the outers
`m5OuterP`, `m5OuterM` (span `5`) being rotations of each other as in the `N = 20`b pair.  The outer
`m5OuterP` has heights `1, 1, 2, 1, 1` at `0..4`: it is not a ribbon.  The mate has the plain cuts at the ends
of the heads `0, 1, 4, 5` (`3, 6, 12, 15`, from the vanishing of `hAt`), so `FreeHeadCuts` holds with the heads
`2, 3` covered, and `enterBoardData_of_chart_at` gives the board data at the first head.

Profile data `(r; g)` computed by `scripts-b/pair_m5_data.py` from the search `second_pair_search.py`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Grid
  SkewRestorationClock.Strip

set_option synthInstance.maxHeartbeats 1000000

def m5Mate : Profile 8 where
  r := ![2, 2, 2, 3, 4, 3, 5, 4, 2]
  g := ![0, 1, 0, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def m5Partner : Profile 8 where
  r := ![2, 3, 5, 4, 3, 4, 2, 2, 2]
  g := ![0, 2, 2, 2, 2, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def m5OutM : Profile 2 where
  r := ![1, 2, 3]
  g := ![0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def m5OutP : Profile 2 where
  r := ![3, 2, 1]
  g := ![1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem m5Mate_span : Prof.span m5Mate = 17 := by decide +kernel
theorem m5Partner_span : Prof.span m5Partner = 17 := by decide +kernel

def m5OuterM : Diagram := rotate (transpose m5OutM.cells)
def m5OuterP : Diagram := rotate (transpose m5OutP.cells)

theorem m5OuterM_connected : IsConnectedSkew m5OuterM := by decide +kernel
theorem m5OuterP_connected : IsConnectedSkew m5OuterP := by decide +kernel
theorem m5OuterP_span : span m5OuterP = 5 := by decide +kernel
theorem m5OuterP_height_two_ne : heightB m5OuterP 2 ≠ 1 := by decide +kernel

theorem m5Mate_composite : normalize m5Mate.cells = normalize (pairMark.compose m5OuterM) := by
  decide +kernel

theorem m5Partner_composite :
    normalize m5Partner.cells = normalize (pairMark.compose m5OuterP) := by
  decide +kernel

theorem m5OuterP_eq_rotate : normalize (rotate m5OuterM) = normalize m5OuterP := by
  decide +kernel

theorem m5_cellSchur_outers : cellSchur m5OuterM = cellSchur m5OuterP := by
  rw [← cellSchur_normalize m5OuterP, ← m5OuterP_eq_rotate, cellSchur_normalize,
    cellSchur_rotate]

/-- **The skew Schur functions of the mate and of the partner are equal.** -/
theorem m5Schur : m5Mate.schur = m5Partner.schur := by
  have h1 : cellSchur m5Mate.cells = cellSchur (pairMark.compose m5OuterM) := by
    rw [← cellSchur_normalize m5Mate.cells, m5Mate_composite, cellSchur_normalize]
  have h2 : cellSchur m5Partner.cells = cellSchur (pairMark.compose m5OuterP) := by
    rw [← cellSchur_normalize m5Partner.cells, m5Partner_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq pairMark_legal m5OuterM_connected m5OuterP_connected
    m5_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem m5Mate_span_eq : Prof.span m5Mate = Prof.span m5Partner := by
  rw [m5Mate_span, m5Partner_span]

/-- The chart of the partner. -/
def m5ChartP : Chart := ⟨m5OuterP, pairMark⟩

theorem m5ChartP_proper : IsProperLegalOfPitch m5ChartP 3 :=
  ⟨⟨m5OuterP_connected, by decide +kernel, by decide +kernel, pairMark_legal⟩, by
    show pairMark.period = ((3 : ℕ) : ℤ)
    exact pairMark_period⟩

theorem m5Partner_chartOf : m5ChartP.IsChartOf m5Partner.cells := by
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq m5Partner_composite
  exact ⟨v, hv⟩

theorem m5Mate_rows : profRows m5Mate = {2, 5, 8, 9, 11, 12, 14, 15} := by decide +kernel
theorem m5Mate_cols : profCols m5Mate = {1, 3, 6, 7, 9, 12, 13, 15} := by decide +kernel

theorem m5_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 17) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 17) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem m5Mate_hAt : hAt (profRows m5Mate, profCols m5Mate) 3 = 0 ∧
    hAt (profRows m5Mate, profCols m5Mate) 6 = 0 ∧ hAt (profRows m5Mate, profCols m5Mate) 12 = 0 ∧
    hAt (profRows m5Mate, profCols m5Mate) 15 = 0 := by
  rw [m5Mate_rows, m5Mate_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem m5Mate_free_cuts (hm : Prof.span m5Mate = Prof.span m5Partner) :
    IsCut (castBoard m5Mate hm) 3 ∧ IsCut (castBoard m5Mate hm) 6 ∧ IsCut (castBoard m5Mate hm) 12 ∧
      IsCut (castBoard m5Mate hm) 15 := by
  obtain ⟨h3, h6, h12, h15⟩ := m5Mate_hAt
  exact ⟨n17_cast_cut m5Mate hm (m5_cut m5Mate m5Mate_span 3 (by norm_num) (by norm_num) h3),
    n17_cast_cut m5Mate hm (m5_cut m5Mate m5Mate_span 6 (by norm_num) (by norm_num) h6),
    n17_cast_cut m5Mate hm (m5_cut m5Mate m5Mate_span 12 (by norm_num) (by norm_num) h12),
    n17_cast_cut m5Mate hm (m5_cut m5Mate m5Mate_span 15 (by norm_num) (by norm_num) h15)⟩

theorem m5ChartP_width : m5ChartP.ω.width = 2 := pairMark_width
theorem m5ChartP_span : span m5ChartP.D = 5 := m5OuterP_span

/-- The heads covered by a large interval of the mate: `2, 3`. -/
def m5Cov (i : ℕ) : Prop := ¬ (i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5)

theorem m5_f0 : ¬ m5Cov 0 := fun h => h (Or.inl rfl)
theorem m5_f1 : ¬ m5Cov 1 := fun h => h (Or.inr (Or.inl rfl))
theorem m5_f4 : ¬ m5Cov (span m5ChartP.D - 1) := fun h => h (Or.inr (Or.inr (Or.inl (by
  rw [m5ChartP_span]))))
theorem m5_f5 : ¬ m5Cov (span m5ChartP.D) := fun h => h (Or.inr (Or.inr (Or.inr (by
  rw [m5ChartP_span]))))

/-- **`FreeHeadCuts` of the mate** with the heads `2, 3` covered. -/
theorem m5Mate_freeHeadCuts (hm : Prof.span m5Mate = Prof.span m5Partner) :
    FreeHeadCuts (castBoard m5Mate hm) 3 m5ChartP.ω.width (span m5ChartP.D) m5Cov := by
  obtain ⟨k3, k6, k12, k15⟩ := m5Mate_free_cuts hm
  intro i hi hn
  unfold m5Cov at hn
  rw [m5ChartP_width]
  have hi' : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 := by
    by_contra h; exact hn h
  rcases hi' with rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ hk _ => absurd hk (Nat.not_lt_zero _), by simpa using k3⟩
  · exact ⟨by simpa using k3, by simpa using k6⟩
  · exact ⟨by simpa using k12, by simpa using k15⟩
  · exact ⟨by simpa using k15, by
      have : (5 * 3 + (2 + 1)) = Prof.span m5Partner + 1 := by rw [m5Partner_span]
      rw [this]; exact isCut_top _⟩

/-- **The board data at the first head of the nonribbon chart source `m5Partner`**, from `FreeHeadCuts`
of the mate. -/
theorem m5_chart_boardData :
    ∃ D : EnterBoardData (Prof.span m5Partner) m5ChartP.ω.width (1 * 3),
      D.LF = Prof.properPaddedInverse m5Partner ∧ D.LH = castBoard m5Mate m5Mate_span_eq :=
  enterBoardData_of_chart_at m5ChartP_proper m5Partner_chartOf m5Partner m5Mate 0
    SkewGluing.translate_zero.symm m5Schur.symm m5Mate_span_eq (p := 3)
    (m5Mate_freeHeadCuts m5Mate_span_eq) (j := 1) le_rfl (by rw [m5ChartP_span]; norm_num)
    m5_f0 m5_f1 m5_f4 m5_f5

end SkewRestorationClock.Cell
