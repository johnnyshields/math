/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsEdge
import SkewRestorationClock.Cell.TwoStartsGenInst

/-!
# `hcommon_of_source` at the pair `tsA`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`).

`tsA_hcommon`: the sum over the two reads of `tsA` of the edge expressions at the windows `6`, `3`,
`3` (`p = 3`, `w = 1`) equals the same sum for the Schur mate `tsB` as source, for every driver and
every input.  The hypotheses of `hcommon_of_source` are discharged at the pair: the cuts of the mate
at `3` and `8` come from the two components (none inside the cell, where the height at `5` is not
`1`), the cuts of `tsB` at `3`, `8` and of its turn at `3`, `8` are `tsB_cuts`, and the terminal
values agree by `chi_eq_of_schur_eq`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Cell Matrix
  PowerSeries

/-- The board of a profile, transported along an equality of spans. -/
theorem cast_board_data {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') :
    ∃ CF IF : Finset (Fin (m' + 1)),
      IsPaddedInverse (mulMat m' (jtSeries : LambdaField⟦X⟧)) (h ▸ Prof.properPaddedInverse P) CF IF ∧
        (0 : Fin (m' + 1)) ∉ CF ∧ Fin.last m' ∉ IF := by
  subst h
  exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse P, Prof.properPadded_zero_notMem P,
    Prof.properPadded_last_notMem P⟩

theorem cast_isCut {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') {d : ℕ}
    (hc : IsCut (Prof.properPaddedInverse P) d) : IsCut (h ▸ Prof.properPaddedInverse P) d := by
  subst h; exact hc

theorem cast_isCut_turn {n : ℕ} (P : Profile n) {m' : ℕ} (h : Prof.span P = m') {d : ℕ}
    (hc : IsCut (antiT (Prof.properPaddedInverse P)) d) :
    IsCut (antiT (h ▸ Prof.properPaddedInverse P)) d := by
  subst h; exact hc

theorem tsB_span_eq : Prof.span tsB = Prof.span tsA := by rw [tsB_span, tsA_span]

/-- **`hcommon` at `tsA`**, for any proof `hs` of the equality of the spans (`tsB_span_eq`); the source
board is the proper board of `tsB` transported along `hs`. -/
theorem tsA_hcommon (hs : Prof.span tsB = Prof.span tsA) (hs1 : (tsG1 : ℕ) + 1 < Prof.span tsA + 1)
    (hs2 : (tsG1 : ℕ) + 3 + 1 < Prof.span tsA + 1)
    (hs1' : (Fin.rev tsY2 : ℕ) + 1 < Prof.span tsA + 1)
    (hs2' : (Fin.rev tsY2 : ℕ) + 3 + 1 < Prof.span tsA + 1) (u x : Fin (1 + 1) → LambdaField) :
    edV (blk (bigP jtSeries tsAL) (tsG1 + 3) hs2) (blk (bigP jtSeries tsAL) tsG1 hs1)
          (blk (bigP jtSeries tsAL) tsG1 hs1) u x +
        edV (blk (bigP jtSeries (antiT tsAL)) (Fin.rev tsY2 + 3) hs2')
          (blk (bigP jtSeries (antiT tsAL)) (Fin.rev tsY2) hs1')
          (blk (bigP jtSeries (antiT tsAL)) (Fin.rev tsY2) hs1') u x =
      edV (Operators.blk (projOp (Prof.span tsA) (hs ▸ Prof.properPaddedInverse tsB) jtSeries)
            (3 + 3) (3 + 3) (1 + 1))
          (Operators.blk (projOp (Prof.span tsA) (hs ▸ Prof.properPaddedInverse tsB) jtSeries)
            3 3 (1 + 1))
          (Operators.blk (projOp (Prof.span tsA) (hs ▸ Prof.properPaddedInverse tsB) jtSeries)
            3 3 (1 + 1)) u x +
        edV (Operators.blk (projOp (Prof.span tsA) (antiT (hs ▸ Prof.properPaddedInverse tsB))
              jtSeries) (3 + 3) (3 + 3) (1 + 1))
          (Operators.blk (projOp (Prof.span tsA) (antiT (hs ▸ Prof.properPaddedInverse tsB))
            jtSeries) 3 3 (1 + 1))
          (Operators.blk (projOp (Prof.span tsA) (antiT (hs ▸ Prof.properPaddedInverse tsB))
            jtSeries) 3 3 (1 + 1)) u x := by
  obtain ⟨CF, IF, hF, h0F, hlast⟩ := cast_board_data tsB hs
  have hχ : coeff (Prof.span tsA) (valueV (Prof.span tsA) (hs ▸ Prof.properPaddedInverse tsB)
      jtSeries) = coeff (Prof.span tsA) (valueV (Prof.span tsA) tsAL jtSeries) :=
    chi_eq_of_schur_eq tsB tsA hs rfl tsSchur.symm (by rw [tsA_span]; norm_num)
  have cF : EdgeCutSet3 (hs ▸ Prof.properPaddedInverse tsB) 1 3 3 :=
    ⟨cast_isCut tsB hs (tsB_cuts.1 3 (by simp)), cast_isCut tsB hs (tsB_cuts.1 3 (by simp)),
      cast_isCut tsB hs (tsB_cuts.1 8 (by simp))⟩
  have cG : EdgeCutSet3 (antiT (hs ▸ Prof.properPaddedInverse tsB)) 1 3 3 :=
    ⟨cast_isCut_turn tsB hs (tsB_cuts.2 3 (by simp)),
      cast_isCut_turn tsB hs (tsB_cuts.2 3 (by simp)),
      cast_isCut_turn tsB hs (tsB_cuts.2 8 (by simp))⟩
  exact hcommon_of_source tsA_cellRead1 tsA_cellRead2 hs1 hs2 hs1' hs2' rfl tsY2_rev hF h0F hlast
    hχ cF cG (by norm_num) u x

end SkewRestorationClock.Strip
