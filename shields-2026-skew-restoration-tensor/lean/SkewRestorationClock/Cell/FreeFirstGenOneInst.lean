/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstGenOneInst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeFirstGenOne
import SkewRestorationClock.Cell.CompUnitBlocksPair
import SkewRestorationClock.Cell.Pair20Hfree

/-!
# `oneStartCase_minus_of_board` at the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, one start).  The turned read of the mate starts a cell at the first internal
head (the half-turn of `[12, 17]`); the plus read is free.  Every hypothesis of
`oneStartCase_minus_of_board` is discharged except the opposite nonfirst differences `hopp` of the
two first heads, which is an input.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Domino Matrix
  PowerSeries

theorem pairMate_cut18 : IsCut (Prof.properPaddedInverse pairMate) 18 := by
  obtain ⟨-, -, -, h18⟩ := pairG_hAt
  refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
  have := pairG_height 17 (by norm_num)
  show heightB pairMate.cells 17 = 1
  omega

/-- **The cell `[12, 17]` of the mate as a `CellRead`**, the half-turn of the cell `[3, 8]`. -/
theorem pairMate_cellRead_flags' : CellRead jtSeries (Prof.properPaddedInverse pairMate)
    (Finset.univ.image (Prof.properCol pairMate)) (Finset.univ.image (Prof.properRow pairMate))
    (⟨12, by rw [pairMate_span]; norm_num⟩ : Fin (Prof.span pairMate + 1))
    (⟨17, by rw [pairMate_span]; norm_num⟩ : Fin (Prof.span pairMate + 1)) 3 2
    (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
      uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  refine cellRead_of_profile pairMate (g := 12) (y := 17) (by norm_num) (by omega) ?_
    pairMate_cut12 pairMate_cut18 (by norm_num) (by norm_num) pairMate_cut3 pairG_boardCuts.2
    ?_ ?_ ?_ ?_
  · rw [pairMate_rows, pairMate_cols, isPosComp_iff_bdd]
    decide +kernel
  · intro c h1 hc
    rw [pairMate_cols]
    interval_cases c <;> decide
  · intro c hc
    rw [pairMate_rows]
    interval_cases c <;> decide
  · intro c h1 hc
    rw [hsp, pairMate_rows]
    interval_cases c <;> decide
  · intro c hc
    rw [hsp, pairMate_cols]
    interval_cases c <;> decide

/-- **`OneStartCase` at the mate, the turned read starting the cell at the first head**, for the end
heads of the cell board `K`.  The only input beyond the pair data is `hopp`, the opposite nonfirst
differences of the two first heads. -/
theorem pairMate_oneStartCase_minus (O₂ : ProfileOcc pairMate pairF 5)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x))
    (hopp : ∀ (i : Fin (2 + 1)), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries (antiT (Prof.properPaddedInverse pairMate))) 3
          (by rw [pairMate_span]; norm_num : 3 + 2 < Prof.span pairMate + 1) -
        (pairE K hpaired).A (-1)) i j +
      (blk (bigP jtSeries (Prof.properPaddedInverse pairMate)) 3
          (by rw [pairMate_span]; norm_num : 3 + 2 < Prof.span pairMate + 1) -
        (pairE K hpaired).A 1) i j = 0) :
    OneStartCase (pairE K hpaired) := by
  have hspm : Prof.span pairMate = 20 := pairMate_span
  obtain ⟨e1, e2⟩ := pairG_childSel O₂ O₂.r_pos hK
  have hcut := pairG_childCuts O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  obtain ⟨hhead, hgram⟩ := pairG_window_heads O₂ O₂.r_pos hK
  obtain ⟨hT1, -⟩ := pairE_T hK hpaired
  have hR : CellRead jtSeries (Prof.properPaddedInverse pairMate)
      (Finset.univ.image (Prof.properCol pairMate)) (Finset.univ.image (Prof.properRow pairMate))
      (⟨12, by rw [hspm]; norm_num⟩ : Fin (Prof.span pairMate + 1))
      (⟨17, by rw [hspm]; norm_num⟩ : Fin (Prof.span pairMate + 1)) 3 2 pairW := by
    refine { pairMate_cellRead_flags' with hW := fun k hk => ?_ }
    show coeff k (boardW _ _ jtSeries) = _
    unfold boardW wOf
    rw [uSer_eq_unitU, uSer_eq_unitU, mul_assoc]
  have hLY : ∀ x z : Fin (3 + 2 + 1), K x z =
      compInv (Prof.properPaddedInverse pairMate)
        (⟨12, by rw [hspm]; norm_num⟩ : Fin (Prof.span pairMate + 1))
        (⟨17, by rw [hspm]; norm_num⟩ : Fin (Prof.span pairMate + 1))
      ⟨12 + x, by have := x.2; omega⟩ ⟨12 + z, by have := z.2; omega⟩ := by
    refine board_eq_blk_compInv hR.comp (S := 3 + 2) (by simp) hK.1 ?_ ?_
    · intro x
      rw [e1, Finset.mem_erase, Finset.mem_inter, pairMate_memC, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_cols, Fin.le_def]
      fin_cases x <;> simp
    · intro x
      rw [e2, Finset.mem_erase, Finset.mem_inter, pairMate_memR, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_rows, Fin.le_def]
      fin_cases x <;> simp
  refine oneStartCase_minus_of_board hR (by simp [hspm]) (pairE K hpaired) hLY hK.1 h0Y hlY hcut
    hcut (fun i hi => hgram i hi) (by simp [pairE]) hT1 (by simp [hspm]) (by rw [hspm]; norm_num)
    ?_ hopp
  intro x hx
  rw [cblk_eq_blk, bigP_eq_projOp, hT1, ← pairG_T_plus O₂ O₂.r_pos hK]
  exact pair_hfree x hx

end SkewRestorationClock.Cell
