/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2N17Hst
import SkewRestorationClock.Operators.SpanHeadInclLocal
import SkewRestorationClock.Operators.SpanHeadInclMinusLocal
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.Tied2RotCast
import SkewRestorationClock.Operators.Tied2TwoSig
import SkewRestorationClock.Cell.PairN17Incl
import SkewRestorationClock.Compensation.Comp2DiffGen

/-!
# The inclusions at the second and third internal heads of the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:neighbors`, third case): the inclusions of the mate `n17Partner` at a
spanning internal head, with the source `n17Mate` (`p = 3`, `w = 2`, `M = 5`, span `17`).

The proper board of the partner has columns `{1, 3, 4, 6, 9, 10, 12, 13, 15}` and rows
`{2, 3, 5, 8, 9, 11, 12, 14, 15}`.  At the window `t = 2` (positions `[6, 8]`) the plain read selects
the column `6` and the row `8` (the local entry `(0, 2)`), at the window `t = 3` (positions `[9, 11]`) the
turned read does (its half-turn has the column `9` and the row `11`); so the corner is nonzero at
`t = 2` in the plain reading and at `t = 3` in the turned reading (`n17Partner_corner6`,
`n17Partner_corner9T`).  The heights of the source at the six positions of `lem_span_head_incl_local`
are `1` there (`n17Mate_height_*`), the source inclusions are those of `n17Mate_incl` at `t = 3 j`
(`n17_hsrcIncl`), and `conjN` of both profiles is positive.  `n17_head_incl_plain` (`s = 6`) and
`n17_head_incl_minus` (`s = 9`) are `lem_span_head_incl_local` and `lem_span_head_incl_minus_local` at
these data: the mate board `hm ▸ properPaddedInverse n17Partner` has a selection with the inclusions `Incl` in both readings at `s`
and the two projection identities.  `n17_src_inclAt` restates the source inclusions at `s` as the four
subset hypotheses used on one board family with the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  Matrix PowerSeries

theorem n17Mate_heights :
    heightB n17Mate.cells 2 = 1 ∧ heightB n17Mate.cells 14 = 1 ∧ heightB n17Mate.cells 8 = 1 ∧
      heightB n17Mate.cells 11 = 1 ∧ heightB n17Mate.cells 5 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem n17Mate_conjN : ∃ s, conjN n17Mate = s + 1 := ⟨6, by decide +kernel⟩

theorem n17Partner_conjN : ∃ s, conjN n17Partner = s + 1 := ⟨6, by decide +kernel⟩

theorem n17OuterM_span : span n17OuterM = 5 := by decide +kernel

/-- **The source inclusions at the window `3 j` in the shape of `lem_span_head_incl_local`.** -/
theorem n17_hsrcIncl {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hw : t * 3 + (2 + 1) ≤ Prof.span n17Mate + 1) :
    ∀ CF IF : Finset (Fin (Prof.span n17Mate + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (Prof.properPaddedInverse n17Mate)
        CF IF →
      Incl 2 (t * 3) (by omega) hw CF IF ∧
      Incl 2 (Prof.span n17Mate + 1 - (t * 3 + (2 + 1))) (by omega) (by omega) CF IF ∧
      Incl 2 (t * 3) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl 2 (Prof.span n17Mate + 1 - (t * 3 + (2 + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hsel
  have hb : ∀ j, 1 ≤ j → j ≤ 4 → ∀ hws : j * 3 + (2 + 1) ≤ Prof.span n17Mate + 1,
      Incl 2 (j * 3) (by omega) hws CF IF ∧
        Incl 2 (j * 3) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
          (CF.map Fin.revPerm.toEmbedding) := fun j hj1 hj4 hws =>
    have h := n17Mate_incl CF IF hsel (j * 3) ⟨j, hj1, by rw [n17OuterM_span]; omega, rfl⟩ hws
    ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  have hrefl : Prof.span n17Mate + 1 - (t * 3 + (2 + 1)) = (5 - t) * 3 := by
    rw [n17Mate_span]; omega
  have h1 := hb t ht1 ht4 hw
  have h2 := hb (5 - t) (by omega) (by omega) (by rw [n17Mate_span]; omega)
  refine ⟨h1.1, ?_, h1.2, ?_⟩
  · have key : ∀ b, b = (5 - t) * 3 → ∀ (hb0 : 0 + (2 + 1) ≤ Prof.span n17Mate + 1)
        (hb1 : b + (2 + 1) ≤ Prof.span n17Mate + 1), Incl 2 b hb0 hb1 CF IF := by
      rintro b rfl hb0 hb1; exact (hb (5 - t) (by omega) (by omega) hb1).1
    exact key _ hrefl _ _
  · have key : ∀ b, b = (5 - t) * 3 → ∀ (hb0 : 0 + (2 + 1) ≤ Prof.span n17Mate + 1)
        (hb1 : b + (2 + 1) ≤ Prof.span n17Mate + 1),
        Incl 2 b hb0 hb1 (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
      rintro b rfl hb0 hb1; exact (hb (5 - t) (by omega) (by omega) hb1).2
    exact key _ hrefl _ _

/-- **The source inclusions at the window `s = 3 j`, as the four subset hypotheses of the head
theorems** (`InclAt`). -/
theorem n17_src_inclAt {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4)
    (hws : j * 3 + (2 + 1) ≤ Prof.span n17Mate + 1)
    {CF IF : Finset (Fin (Prof.span n17Mate + 1))}
    (hsel : IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries)
      (Prof.properPaddedInverse n17Mate) CF IF) :
    InclAt CF IF (j * 3) 2 hws :=
  n17Mate_incl CF IF hsel (j * 3) ⟨j, hj1, by rw [n17OuterM_span]; omega, rfl⟩ hws


theorem n17PartnerRot_span : Prof.span n17Partner.rotate = 17 := by decide +kernel

theorem n17PartnerRot_natC : natC n17Partner.rotate = {15, 14, 12, 9, 8, 6, 5, 3, 2} := by
  decide +kernel

theorem n17PartnerRot_natR : natR n17Partner.rotate = {16, 14, 13, 11, 8, 7, 5, 4, 2} := by
  decide +kernel

theorem n17Partner_cuts_at {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 17)
    (h1 : heightB n17Partner.cells (q - 1) = 1) (h2 : heightB n17Partner.cells (17 - q) = 1) :
    IsCut (Prof.properPaddedInverse n17Partner) q :=
  (four_cuts_of_heights n17Partner n17Partner rfl rfl hq1 (by rw [n17Partner_span]; exact hq) h1
    (by rw [n17Partner_span]; exact h2)).1.1

theorem n17PartnerRot_cuts_at {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 17)
    (h1 : heightB n17Partner.rotate.cells (q - 1) = 1)
    (h2 : heightB n17Partner.rotate.cells (17 - q) = 1) :
    IsCut (Prof.properPaddedInverse n17Partner.rotate) q :=
  (four_cuts_of_heights n17Partner.rotate n17Partner.rotate rfl rfl hq1
    (by rw [n17PartnerRot_span]; exact hq) h1 (by rw [n17PartnerRot_span]; exact h2)).1.1

theorem n17Partner_cut6 : IsCut (Prof.properPaddedInverse n17Partner) 6 :=
  n17Partner_cuts_at (q := 6) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem n17Partner_cut9 : IsCut (Prof.properPaddedInverse n17Partner) 9 :=
  n17Partner_cuts_at (q := 9) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem n17PartnerRot_cut9 : IsCut (Prof.properPaddedInverse n17Partner.rotate) 9 :=
  n17PartnerRot_cuts_at (q := 9) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem n17PartnerRot_cut12 : IsCut (Prof.properPaddedInverse n17Partner.rotate) 12 :=
  n17PartnerRot_cuts_at (q := 12) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- **The corner of the plain read of the partner at the window `6` is nonzero**: the local selection
is the column `0` and the row `2`. -/
theorem n17Partner_corner6 (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Operators.blk (hm ▸ Prof.properPaddedInverse n17Partner) (2 * 3) (2 * 3) (2 + 1) 0
      (Fin.last 2) ≠ 0 := by
  have hw : 6 + (2 + 1) ≤ Prof.span n17Partner + 1 := by rw [n17Partner_span]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse n17Partner) 6 := n17Partner_cut6
  have hc2 : IsCut (Prof.properPaddedInverse n17Partner) (6 + (2 + 1)) := n17Partner_cut9
  have e := window_corner_one (Prof.isPaddedInverse_properPaddedInverse n17Partner) hw hc1 hc2
    (by
      ext x
      rw [Operators.mem_winSel_iff, natSet_image_properCol, n17Partner_natC]
      fin_cases x <;> decide)
    (by
      ext x
      rw [Operators.mem_winSel_iff, natSet_image_properRow, n17Partner_natR]
      fin_cases x <;> decide)
  rw [blk_cast hm]
  intro h
  have h' : Operators.blk (Prof.properPaddedInverse n17Partner) 6 6 (2 + 1) 0 (Fin.last 2) = 0 := h
  rw [h', zero_mul] at e
  exact zero_ne_one e

/-- **The corner of the turned read of the partner at the window `9` is nonzero**: the half-turn has the
column `9` and the row `11` (local `(0, 2)`). -/
theorem n17Partner_corner9T (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Operators.blk (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) (3 * 3) (3 * 3) (2 + 1) 0
      (Fin.last 2) ≠ 0 := by
  have hw : 9 + (2 + 1) ≤ Prof.span n17Partner.rotate + 1 := by
    rw [n17PartnerRot_span]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse n17Partner.rotate) 9 := n17PartnerRot_cut9
  have hc2 : IsCut (Prof.properPaddedInverse n17Partner.rotate) (9 + (2 + 1)) := n17PartnerRot_cut12
  have e := window_corner_one (Prof.isPaddedInverse_properPaddedInverse n17Partner.rotate) hw hc1 hc2
    (by
      ext x
      rw [Operators.mem_winSel_iff, natSet_image_properCol, n17PartnerRot_natC]
      fin_cases x <;> decide)
    (by
      ext x
      rw [Operators.mem_winSel_iff, natSet_image_properRow, n17PartnerRot_natR]
      fin_cases x <;> decide)
  rw [antiT_cast hm, blk_cast hm, ← blk_rot]
  intro h
  have h' : Operators.blk (Prof.properPaddedInverse n17Partner.rotate) 9 9 (2 + 1) 0 (Fin.last 2) = 0 :=
    h
  rw [h', zero_mul] at e
  exact zero_ne_one e


set_option maxHeartbeats 2000000 in
/-- **The inclusions of both readings of the partner at the spanning head `s = 6`** (the plain read spans). -/
theorem n17_head_incl_plain (hm : Prof.span n17Partner = Prof.span n17Mate) :
    ∃ CH IH : Finset (Fin (Prof.span n17Mate + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (hm ▸ Prof.properPaddedInverse n17Partner) CH IH ∧
      Incl 2 6 n17_hw0 (by rw [n17Mate_span]; norm_num) CH IH ∧
      Incl 2 6 n17_hw0 (by rw [n17Mate_span]; norm_num) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (Operators.blk (projOp (Prof.span n17Mate) (hm ▸ Prof.properPaddedInverse n17Partner) jtSeries) 6 6 (2 + 1) -
        Operators.blk (projOp (Prof.span n17Mate) (hm ▸ Prof.properPaddedInverse n17Partner) jtSeries) 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp (Prof.span n17Mate) (hm ▸ Prof.properPaddedInverse n17Partner) jtSeries) 6 6 (2 + 1) 0)) ∧
      (Operators.blk (projOp (Prof.span n17Mate) (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) jtSeries) 6 6 (2 + 1) -
        Operators.blk (projOp (Prof.span n17Mate) (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) jtSeries) 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp (Prof.span n17Mate) (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) jtSeries) 6 6
            (2 + 1) 0)) := by
  have hw : 2 * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  obtain ⟨hA, hB, hC8, hC11, hC5⟩ := n17Mate_heights
  exact lem_span_head_incl_local n17Mate n17Partner n17Schur (M := 5) (p := 3) (w := 2) (t := 2) (by norm_num)
    (by rw [n17Mate_span]) hA hB hC5 hC8 hC11 hC8 (by norm_num) (by norm_num) hm (by norm_num) hw
    n17Mate_conjN n17Partner_conjN (n17Partner_corner6 hm) (n17_hsrcIncl (by norm_num) (by norm_num) hw)

set_option maxHeartbeats 2000000 in
/-- **The inclusions of both readings of the partner at the head `s = 9`** (the turned read spans). -/
theorem n17_head_incl_minus (hm : Prof.span n17Partner = Prof.span n17Mate) :
    ∃ CH IH : Finset (Fin (Prof.span n17Mate + 1)),
      IsPaddedInverse (mulMat (Prof.span n17Mate) jtSeries) (hm ▸ Prof.properPaddedInverse n17Partner) CH IH ∧
      Incl 2 9 n17_hw0 (by rw [n17Mate_span]; norm_num) CH IH ∧
      Incl 2 9 n17_hw0 (by rw [n17Mate_span]; norm_num) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (Operators.blk (projOp (Prof.span n17Mate) (hm ▸ Prof.properPaddedInverse n17Partner) jtSeries) 9 9 (2 + 1) -
        Operators.blk (projOp (Prof.span n17Mate) (hm ▸ Prof.properPaddedInverse n17Partner) jtSeries) 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp (Prof.span n17Mate) (hm ▸ Prof.properPaddedInverse n17Partner) jtSeries) 9 9 (2 + 1) 0)) ∧
      (Operators.blk (projOp (Prof.span n17Mate) (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) jtSeries) 9 9 (2 + 1) -
        Operators.blk (projOp (Prof.span n17Mate) (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) jtSeries) 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp (Prof.span n17Mate) (antiT (hm ▸ Prof.properPaddedInverse n17Partner)) jtSeries) 9 9
            (2 + 1) 0)) := by
  have hw : 3 * 3 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  obtain ⟨hA, hB, hC8, hC11, hC5⟩ := n17Mate_heights
  exact lem_span_head_incl_minus_local n17Mate n17Partner n17Schur (M := 5) (p := 3) (w := 2) (t := 3) (by norm_num)
    (by rw [n17Mate_span]) hA hB hC8 hC11 hC8 hC5 (by norm_num) (by norm_num) hm (by norm_num) hw
    n17Mate_conjN n17Partner_conjN (n17Partner_corner9T hm) (n17_hsrcIncl (by norm_num) (by norm_num) hw)

end SkewRestorationClock.Cell
