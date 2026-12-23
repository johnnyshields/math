/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.SpanHeadInclLocal
import SkewRestorationClock.Operators.SpanHeadInclMinusLocal
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Windows.BordersWinThinMate

/-!
# `lem:span-head` for a spanning member in either reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "At a common internal cut head with neutral source heads in both
readings, a spanning member on the mate has support contained in its initial support pair.
Inclusion in one mate read implies inclusion in the other."

`lem_span_head_either`: the six heights of the source word at the head (the cut head), the
inclusions of the neutral source heads (`hsrcIncl`), and a nonzero corner of the mate board or of
its turn at the window `t p` (a spanning member in the plus or in the minus reading).  The conjugate
conditions of `lem_span_head_incl_local` and `lem_span_head_incl_minus_local` are derived from the
corner (`conj_of_corner`; for the minus reading through the reflected window).  The conclusion is
that of both lemmas: the mate board has the window inclusion in both readings and the principal
block at `t p` differs from the initial one by `e ⊗ (first row)`, in both readings.

`thinParent_span_head_minus`: the instance at the chart `(rowFive, thinOuter)`, every Schur mate of
the composite, with the hypothesis on the corner taken in the minus reading.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **`lem:span-head`: a spanning member in the plus or in the minus reading.** -/
theorem lem_span_head_either {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
        (Fin.last w) ≠ 0)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      Incl w (t * p) (by omega) hw CH IH ∧
      Incl w (t * p) (by omega) hw (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p) (t * p)
          (w + 1) -
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p) (t * p)
            (w + 1) 0)) ∧
      (blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * p)
          (t * p) (w + 1) -
        blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
          (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
            (t * p) (t * p) (w + 1) 0)) := by
  rcases hcorner with hc | hc
  · obtain ⟨hconjF, hconjH⟩ := Operators.conj_of_corner PF PH hS hm hw0 hw hc
    exact lem_span_head_incl_local PF PH hS hp hspan hA hB hC hD hE hF ht1 htM hm hw0 hw hconjF
      hconjH hc hsrcIncl
  · have hmw : t * p + (w + 1) + (M - t) * p = Prof.span PF + 1 := by
      have : (M - t) * p + t * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hw' : (M - t) * p + (w + 1) ≤ Prof.span PF + 1 := by omega
    have hc' : blk (hm ▸ Prof.properPaddedInverse PH) ((M - t) * p) ((M - t) * p) (w + 1) 0
        (Fin.last w) ≠ 0 := by
      have e := corner_blk_antiT (w := w) (a := (M - t) * p) (a' := t * p)
        (by omega : (M - t) * p + (w + 1) + t * p = Prof.span PF + 1)
        (hm ▸ Prof.properPaddedInverse PH : Matrix (Fin (Prof.span PF + 1))
          (Fin (Prof.span PF + 1)) LambdaField)
      rw [← e]; exact hc
    obtain ⟨hconjF, hconjH⟩ := Operators.conj_of_corner PF PH hS hm hw0 hw' hc'
    exact lem_span_head_incl_minus_local PF PH hS hp hspan hA hB hC hD hE hF ht1 htM hm hw0 hw
      hconjF hconjH hc hsrcIncl

/-- **The instance with the corner taken in the minus reading.**  At the heads `1` and `4` of the
chart `(rowFive, thinOuter)`, for every Schur mate of the composite, the hypotheses of
`lem_span_head_either` hold with the nonzero corner of the turned board, and the principal blocks at
`4 t` differ from the initial ones by `e ⊗ (first row)` in both readings. -/
theorem thinParent_span_head_minus {PH : Profile 3} (hS : thinParentProfile.schur = PH.schur)
    (hm : Prof.span PH = Prof.span thinParentProfile) {t : ℕ} (ht : t = 1 ∨ t = 4) :
    blk (projOp (Prof.span thinParentProfile) (hm ▸ Prof.properPaddedInverse PH)
        jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile) (hm ▸ Prof.properPaddedInverse PH)
        jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile) (hm ▸ Prof.properPaddedInverse PH)
          jtSeries) (t * 4) (t * 4) (1 + 1) 0) ∧
    blk (projOp (Prof.span thinParentProfile)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * 4) (t * 4) (1 + 1) -
      blk (projOp (Prof.span thinParentProfile)
        (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0 (1 + 1) =
      Matrix.vecMulVec (coeffVec 1 (1 : LambdaField⟦X⟧))
        (blk (projOp (Prof.span thinParentProfile)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * 4) (t * 4)
          (1 + 1) 0) := by
  have hsp := thinParent_span
  obtain ⟨hm', -, hc'⟩ := thinParent_mate_corners hS ht
  have hc : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * 4) (t * 4) (1 + 1) 0
      (Fin.last 1) ≠ 0 := hc'
  have ht1 : 1 ≤ t := by omega
  have ht5 : t < 5 := by omega
  have hw : t * 4 + (1 + 1) ≤ Prof.span thinParentProfile + 1 := by omega
  have key : ∀ (hC : heightB thinParentProfile.cells (t * 4 - 1) = 1)
      (hD : heightB thinParentProfile.cells (t * 4 + 1) = 1)
      (hE : heightB thinParentProfile.cells ((5 - t) * 4 + 1) = 1)
      (hF : heightB thinParentProfile.cells ((5 - t) * 4 - 1) = 1), _ :=
    fun hC hD hE hF =>
      lem_span_head_either thinParentProfile PH hS (M := 5) (p := 4) (w := 1) (t := t)
        (by norm_num) hsp thinComp_height_one
        (show heightB thinParentProfile.cells (5 * 4 - 1) = 1 from thinComp_height_nineteen)
        hC hD hE hF ht1 ht5 hm (by norm_num) hw (Or.inr hc)
        (thinParent_hsrcIncl (j := t) ht1 ht5 hw)
  rcases ht with rfl | rfl
  · obtain ⟨CH, IH, -, -, -, e1, e2⟩ := key thinComp_height_three thinComp_height_five
      thinComp_height_seventeen thinComp_height_fifteen
    exact ⟨e1, e2⟩
  · obtain ⟨CH, IH, -, -, -, e1, e2⟩ := key thinComp_height_fifteen thinComp_height_seventeen
      thinComp_height_five thinComp_height_three
    exact ⟨e1, e2⟩

end SkewRestorationClock.Domino
