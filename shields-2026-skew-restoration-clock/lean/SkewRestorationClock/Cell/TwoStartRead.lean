/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartCuts
import SkewRestorationClock.Cell.CellBlocksCross
import SkewRestorationClock.Cell.CellShape

/-!
# The selections of the two cells of the two-starts pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `lem:two-starts`).

For the proper padded inverse of `tsA` with the cells `[3, 7]` and `[15, 19]` (`p = 3`, `w = 1`):
the four selection equalities of `cross_of_shapes` (`tsA_hCY`, `tsA_hIY`, `tsA_hCYt`,
`tsA_hIYt`): the plain selections of the two cells are translates of each other by `12`, and so are
the selections of their reflections in the turned read.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

/-- The selected columns of the proper board of `tsA`. -/
abbrev tsAC : Finset (Fin (Prof.span tsA + 1)) := Finset.univ.image (Prof.properCol tsA)

/-- The selected rows of the proper board of `tsA`. -/
abbrev tsAI : Finset (Fin (Prof.span tsA + 1)) := Finset.univ.image (Prof.properRow tsA)

theorem tsA_memC (k : Fin (Prof.span tsA + 1)) : k ∈ tsAC ↔ (k : ℕ) ∈ profCols tsA :=
  (mem_image_col tsA k).trans (mem_profCols_iff tsA k).symm

theorem tsA_memR (k : Fin (Prof.span tsA + 1)) : k ∈ tsAI ↔ (k : ℕ) ∈ profRows tsA :=
  (mem_image_row tsA k).trans (mem_profRows_iff tsA k).symm

/-- Membership in the reflected selection. -/
theorem mem_map_rev {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    k ∈ S.map Fin.revPerm.toEmbedding ↔ k.rev ∈ S := by
  rw [Finset.mem_map_equiv]
  simp [Fin.revPerm]

theorem tsA_hCY (x : Fin (3 + 1 + 1)) (h1 : 3 + (x : ℕ) < Prof.span tsA + 1)
    (h2 : 15 + (x : ℕ) < Prof.span tsA + 1) :
    (⟨3 + x, h1⟩ : Fin (Prof.span tsA + 1)) ∈
        (tsAC ∩ Finset.Icc (⟨3, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1))
          ⟨7, by rw [tsA_span]; norm_num⟩).erase ⟨3, by rw [tsA_span]; norm_num⟩ ↔
      (⟨15 + x, h2⟩ : Fin (Prof.span tsA + 1)) ∈
        (tsAC ∩ Finset.Icc (⟨15, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1))
          ⟨19, by rw [tsA_span]; norm_num⟩).erase ⟨15, by rw [tsA_span]; norm_num⟩ := by
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, tsA_memC, ne_eq, Fin.mk.injEq,
    Fin.mk_le_mk, tsA_cols]
  obtain ⟨x, hx⟩ := x
  interval_cases x <;> simp


theorem tsA_hIY (x : Fin (3 + 1 + 1)) (h1 : 3 + (x : ℕ) < Prof.span tsA + 1)
    (h2 : 15 + (x : ℕ) < Prof.span tsA + 1) :
    (⟨3 + x, h1⟩ : Fin (Prof.span tsA + 1)) ∈
        (tsAI ∩ Finset.Icc (⟨3, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1))
          ⟨7, by rw [tsA_span]; norm_num⟩).erase ⟨7, by rw [tsA_span]; norm_num⟩ ↔
      (⟨15 + x, h2⟩ : Fin (Prof.span tsA + 1)) ∈
        (tsAI ∩ Finset.Icc (⟨15, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1))
          ⟨19, by rw [tsA_span]; norm_num⟩).erase ⟨19, by rw [tsA_span]; norm_num⟩ := by
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, tsA_memR, ne_eq, Fin.mk.injEq,
    Fin.mk_le_mk, tsA_rows]
  obtain ⟨x, hx⟩ := x
  interval_cases x <;> simp

theorem tsA_hCYt (x : Fin (3 + 1 + 1))
    (h1 : (Fin.rev (⟨7, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x <
      Prof.span tsA + 1)
    (h2 : (Fin.rev (⟨19, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x <
      Prof.span tsA + 1) :
    (⟨(Fin.rev (⟨7, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x, h1⟩ :
        Fin (Prof.span tsA + 1)) ∈
        ((tsAI.map Fin.revPerm.toEmbedding) ∩
          Finset.Icc (Fin.rev (⟨7, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)))
            (Fin.rev ⟨3, by rw [tsA_span]; norm_num⟩)).erase
          (Fin.rev ⟨7, by rw [tsA_span]; norm_num⟩) ↔
      (⟨(Fin.rev (⟨19, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x, h2⟩ :
        Fin (Prof.span tsA + 1)) ∈
        ((tsAI.map Fin.revPerm.toEmbedding) ∩
          Finset.Icc (Fin.rev (⟨19, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)))
            (Fin.rev ⟨15, by rw [tsA_span]; norm_num⟩)).erase
          (Fin.rev ⟨19, by rw [tsA_span]; norm_num⟩) := by
  have hs : Prof.span tsA = 22 := tsA_span
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, mem_map_rev, tsA_memR, ne_eq,
    Fin.ext_iff, Fin.le_def, Fin.val_rev, hs, tsA_rows]
  obtain ⟨x, hx⟩ := x
  interval_cases x <;> simp

theorem tsA_hIYt (x : Fin (3 + 1 + 1))
    (h1 : (Fin.rev (⟨7, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x <
      Prof.span tsA + 1)
    (h2 : (Fin.rev (⟨19, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x <
      Prof.span tsA + 1) :
    (⟨(Fin.rev (⟨7, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x, h1⟩ :
        Fin (Prof.span tsA + 1)) ∈
        ((tsAC.map Fin.revPerm.toEmbedding) ∩
          Finset.Icc (Fin.rev (⟨7, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)))
            (Fin.rev ⟨3, by rw [tsA_span]; norm_num⟩)).erase
          (Fin.rev ⟨3, by rw [tsA_span]; norm_num⟩) ↔
      (⟨(Fin.rev (⟨19, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)) : ℕ) + x, h2⟩ :
        Fin (Prof.span tsA + 1)) ∈
        ((tsAC.map Fin.revPerm.toEmbedding) ∩
          Finset.Icc (Fin.rev (⟨19, by rw [tsA_span]; norm_num⟩ : Fin (Prof.span tsA + 1)))
            (Fin.rev ⟨15, by rw [tsA_span]; norm_num⟩)).erase
          (Fin.rev ⟨15, by rw [tsA_span]; norm_num⟩) := by
  have hs : Prof.span tsA = 22 := tsA_span
  simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, mem_map_rev, tsA_memC, ne_eq,
    Fin.ext_iff, Fin.le_def, Fin.val_rev, hs, tsA_cols]
  obtain ⟨x, hx⟩ := x
  interval_cases x <;> simp

/-- The proper padded inverse of `tsA`. -/
noncomputable abbrev tsAL :
    Matrix (Fin (Prof.span tsA + 1)) (Fin (Prof.span tsA + 1)) LambdaField :=
  Prof.properPaddedInverse tsA

theorem tsA_inv : IsPaddedInverse (mulMat (Prof.span tsA) jtSeries) tsAL tsAC tsAI :=
  Prof.isPaddedInverse_properPaddedInverse tsA

theorem tsA_h0 : coeff 0 (jtSeries : PowerSeries LambdaField) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_jtSeries]

theorem tsA_win_plain (gn : ℕ) (hg : gn = 3 ∨ gn = 15) (hc : IsCut tsAL gn)
    (hc' : IsCut tsAL (gn + 5)) : WinShape tsAL tsAC tsAI gn where
  hs := by rw [tsA_span]; omega
  cutL := hc
  cutR := hc'
  hC i hi x hx := by
    rw [tsA_memC, hx, tsA_cols]
    rcases hg with rfl | rfl <;> interval_cases i <;> decide
  hI i h1 h4 x hx := by
    rw [tsA_memR, hx, tsA_rows]
    rcases hg with rfl | rfl <;> interval_cases i <;> decide
  hI0 x hx := by
    rw [tsA_memR, hx, tsA_rows]
    rcases hg with rfl | rfl <;> decide
  hC4 x hx := by
    rw [tsA_memC, hx, tsA_cols]
    rcases hg with rfl | rfl <;> decide

theorem tsA_memIt (x : Fin (Prof.span tsA + 1)) :
    x ∈ tsAI.map Fin.revPerm.toEmbedding ↔ Prof.span tsA + 1 - ((x : ℕ) + 1) ∈ profRows tsA := by
  rw [mem_map_rev, tsA_memR, Fin.val_rev]

theorem tsA_memCt (x : Fin (Prof.span tsA + 1)) :
    x ∈ tsAC.map Fin.revPerm.toEmbedding ↔ Prof.span tsA + 1 - ((x : ℕ) + 1) ∈ profCols tsA := by
  rw [mem_map_rev, tsA_memC, Fin.val_rev]

theorem tsA_win_turn (gn : ℕ) (hg : gn = 3 ∨ gn = 15) (hc : IsCut (antiT tsAL) gn)
    (hc' : IsCut (antiT tsAL) (gn + 5)) :
    WinShape (antiT tsAL) (tsAI.map Fin.revPerm.toEmbedding) (tsAC.map Fin.revPerm.toEmbedding)
      gn where
  hs := by rw [tsA_span]; omega
  cutL := hc
  cutR := hc'
  hC i hi x hx := by
    rw [tsA_memIt, hx, tsA_span, tsA_rows]
    rcases hg with rfl | rfl <;> interval_cases i <;> decide
  hI i h1 h4 x hx := by
    rw [tsA_memCt, hx, tsA_span, tsA_cols]
    rcases hg with rfl | rfl <;> interval_cases i <;> decide
  hI0 x hx := by
    rw [tsA_memCt, hx, tsA_span, tsA_cols]
    rcases hg with rfl | rfl <;> decide
  hC4 x hx := by
    rw [tsA_memIt, hx, tsA_span, tsA_rows]
    rcases hg with rfl | rfl <;> decide

theorem tsA_pre_plain : PreShape tsAL tsAC tsAI where
  hs := by rw [tsA_span]; omega
  cut3 := tsA_cuts.1 3 (by simp)
  C1 x hx := by rw [tsA_memC, hx, tsA_cols]; decide
  C2 x hx := by rw [tsA_memC, hx, tsA_cols]; decide
  C0 x hx := by rw [tsA_memC, hx, tsA_cols]; decide
  I1 x hx := by rw [tsA_memR, hx, tsA_rows]; decide
  I2 x hx := by rw [tsA_memR, hx, tsA_rows]; decide
  I0 x hx := by rw [tsA_memR, hx, tsA_rows]; decide

theorem tsA_pre_turn :
    PreShape (antiT tsAL) (tsAI.map Fin.revPerm.toEmbedding) (tsAC.map Fin.revPerm.toEmbedding)
      where
  hs := by rw [tsA_span]; omega
  cut3 := tsA_cuts.2 3 (by simp)
  C1 x hx := by rw [tsA_memIt, hx, tsA_span, tsA_rows]; decide
  C2 x hx := by rw [tsA_memIt, hx, tsA_span, tsA_rows]; decide
  C0 x hx := by rw [tsA_memIt, hx, tsA_span, tsA_rows]; decide
  I1 x hx := by rw [tsA_memCt, hx, tsA_span, tsA_cols]; decide
  I2 x hx := by rw [tsA_memCt, hx, tsA_span, tsA_cols]; decide
  I0 x hx := by rw [tsA_memCt, hx, tsA_span, tsA_cols]; decide

/-- The start `3` of the first cell of `tsA`. -/
def tsG1 : Fin (Prof.span tsA + 1) := ⟨3, by rw [tsA_span]; norm_num⟩

/-- The end `7` of the first cell of `tsA`. -/
def tsY1 : Fin (Prof.span tsA + 1) := ⟨7, by rw [tsA_span]; norm_num⟩

/-- The start `15` of the second cell of `tsA`. -/
def tsG2 : Fin (Prof.span tsA + 1) := ⟨15, by rw [tsA_span]; norm_num⟩

/-- The end `19` of the second cell of `tsA`. -/
def tsY2 : Fin (Prof.span tsA + 1) := ⟨19, by rw [tsA_span]; norm_num⟩

theorem tsA_lastNotRow : Fin.rev (0 : Fin (Prof.span tsA + 1)) ∉ tsAI := by
  rw [tsA_memR, Fin.val_rev, tsA_span, tsA_rows]; decide

/-- **The first cell `[3, 7]` of `tsA` as a `CellRead`** (`p = 3`, `w = 1`). -/
theorem tsA_cellRead1 : CellRead jtSeries tsAL tsAC tsAI tsG1 tsY1 3 1
    (jtSeries * uSer jtSeries tsAL * uSer jtSeries (antiT tsAL)) := by
  have hv : (tsY1.rev : ℕ) = 15 := by simp only [Fin.val_rev, tsY1]; rw [tsA_span]
  have c := tsA_cuts
  refine cellRead_five tsA_inv tsA_h0 (Prof.properPadded_zero_notMem tsA) tsA_lastNotRow
    (by simp [tsG1, tsY1])
    (tsA_win_plain 3 (Or.inl rfl) (c.1 3 (by simp)) (c.1 8 (by simp))) ?_ tsA_pre_plain
    tsA_pre_turn
  rw [hv]
  exact tsA_win_turn 15 (Or.inr rfl) (c.2 15 (by simp)) (c.2 20 (by simp))

/-- **The second cell `[15, 19]` of `tsA` as a `CellRead`** (`p = 3`, `w = 1`). -/
theorem tsA_cellRead2 : CellRead jtSeries tsAL tsAC tsAI tsG2 tsY2 3 1
    (jtSeries * uSer jtSeries tsAL * uSer jtSeries (antiT tsAL)) := by
  have hv : (tsY2.rev : ℕ) = 3 := by simp only [Fin.val_rev, tsY2]; rw [tsA_span]
  have c := tsA_cuts
  refine cellRead_five tsA_inv tsA_h0 (Prof.properPadded_zero_notMem tsA) tsA_lastNotRow
    (by simp [tsG2, tsY2])
    (tsA_win_plain 15 (Or.inr rfl) (c.1 15 (by simp)) (c.1 20 (by simp))) ?_ tsA_pre_plain
    tsA_pre_turn
  rw [hv]
  exact tsA_win_turn 3 (Or.inl rfl) (c.2 3 (by simp)) (c.2 8 (by simp))

end SkewRestorationClock.Strip
