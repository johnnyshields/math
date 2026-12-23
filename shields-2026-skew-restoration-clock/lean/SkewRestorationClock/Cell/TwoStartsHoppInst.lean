/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsHoppSrc
import SkewRestorationClock.Cell.TwoStartsSrcRowsInst
import SkewRestorationClock.Cell.TwoStartsEdgeInst

/-!
# `hopp_of_source_rows` at the pair `tsA` with the composite source `tsB`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`).

`tsA_hopp_src`: the opposite nonfirst differences of the two reads of `tsA` at the window `6` (the
last head of the cell `[3, 7]`), from the source `tsB`: the source has no cut at `6`, and the
positive rows of its head at `6` are those at `0` by `tsB_rows_initial`, `tsB_rows_initial_turn`
(`lem:strip`, the neutral inclusion).  The initial blocks of the two reads of the mate enter as the
named hypotheses `hA0`, `hA0'` (the identification of the end heads with the board heads at `0`,
the first window of `lem:windows`; `[[0, 0], [0, 1]]` at `tsA`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

theorem cast_blk_projOp {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') (a l : ℕ) :
    Operators.blk (projOp m' (h ▸ Prof.properPaddedInverse P) jtSeries) a a l =
      Operators.blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a l := by
  subst h; rfl

theorem cast_blk_projOp_turn {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') (a l : ℕ) :
    Operators.blk (projOp m' (antiT (h ▸ Prof.properPaddedInverse P)) jtSeries) a a l =
      Operators.blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) a a l := by
  subst h; rfl

theorem tsA_hopp_src (hs : Prof.span tsB = Prof.span tsA) (E : EndHeads LambdaField 1 tsW)
    (hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1)
    (hs2' : (Fin.rev tsY2 : ℕ) + 3 + 1 < Prof.span tsA + 1)
    (hA0 : E.A 1 = Operators.blk (projOp (Prof.span tsA) tsAL jtSeries) 0 0 (1 + 1))
    (hA0' : E.A (-1) = Operators.blk (projOp (Prof.span tsA) (antiT tsAL) jtSeries) 0 0 (1 + 1)) :
    ∀ i : Fin (1 + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries tsAL) (tsG1 + 3) hs2 - E.A 1) i j +
        (blk (bigP jtSeries (antiT tsAL)) (Fin.rev tsY2 + 3) hs2' - E.A (-1)) i j = 0 := by
  obtain ⟨CF, IF, hF, h0F, hlast⟩ := cast_board_data tsB hs
  have hχ : coeff (Prof.span tsA) (valueV (Prof.span tsA) (hs ▸ Prof.properPaddedInverse tsB)
      jtSeries) = coeff (Prof.span tsA) (valueV (Prof.span tsA) tsAL jtSeries) :=
    chi_eq_of_schur_eq tsB tsA hs rfl tsSchur.symm (by rw [tsA_span]; norm_num)
  exact hopp_of_source_rows tsA_cellRead1 E hs2 hs2' (a := 6) (by change 3 + 3 = 6; rfl)
    (by rw [tsY2_rev]) hA0 hA0' hF h0F hlast hχ
    (fun i hi j => by
      rw [cast_blk_projOp tsB hs, cast_blk_projOp tsB hs]
      exact tsB_rows_initial (j := 2) (by norm_num) (by norm_num) i hi j)
    (fun i hi j => by
      rw [cast_blk_projOp_turn tsB hs, cast_blk_projOp_turn tsB hs]
      exact tsB_rows_initial_turn (j := 2) (by norm_num) (by norm_num) i hi j)

end SkewRestorationClock.Strip
