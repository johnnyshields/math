/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.CutHeight
import SkewRestorationClock.Domino.SpanHeadEither
import SkewRestorationClock.Domino.SpanHeadOneCorner

/-!
# `lem:span-head` stated with the cuts of the head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "At a common internal cut head with neutral source heads in both
readings, a spanning member on the mate has support contained in its initial support pair.
Inclusion in one mate read implies inclusion in the other."

`lem_span_head_cuts`: the head `t` is cut in both readings of the source board (the cuts of the
proper padded inverse `L` and of its turn at the window ends `t p`, `t p + w + 1`, and the cuts of
both readings at the end of the first window `w + 1`), the source heads at `t p` are neutral in both
readings (`hsrcIncl`: the four inclusions of the source selection at the window and at its
reflection), and a nonzero corner of the mate board or of its turn is the spanning member.  The six
heights of `lem_span_head_either` are derived from the cuts (`heightB_of_isCut`, and
`IsCut (antiT L) d ↔ IsCut L (m + 1 - d)`).  The conclusion is that of `lem_span_head_either`.

`oneCorner_span_head_one_cuts`, `oneCorner_span_head_four_cuts`: the instances of
`Domino/SpanHeadOneCorner` with every hypothesis in the form of the lemma.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- A cut of the turned board at `d` is a cut of the board at `m + 1 - d`. -/
theorem isCut_of_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {d : ℕ}
    (hd : d ≤ m + 1) (h : IsCut (antiT L) d) : IsCut L (m + 1 - d) := by
  have := isCut_antiT_of (antiT L) (d := m + 1 - d) (by omega)
    (by rwa [show m + 1 - (m + 1 - d) = d by omega])
  rwa [antiT_antiT] at this

/-- **`lem:span-head` with the cuts of the head as hypotheses.** -/
theorem lem_span_head_cuts {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (c1 : IsCut (Prof.properPaddedInverse PF) (t * p))
    (c2 : IsCut (Prof.properPaddedInverse PF) (t * p + (w + 1)))
    (c3 : IsCut (antiT (Prof.properPaddedInverse PF)) (t * p))
    (c4 : IsCut (antiT (Prof.properPaddedInverse PF)) (t * p + (w + 1)))
    (c5 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (c6 : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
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
  have hMt : (M - t) * p + t * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hMp : 1 ≤ M * p := Nat.mul_pos (by omega) hp
  have htp : 1 ≤ t * p := Nat.mul_pos ht1 hp
  have hMtp : 1 ≤ (M - t) * p := Nat.mul_pos (by omega) hp
  have hA : heightB PF.cells w = 1 := by
    have := heightB_of_isCut PF (d := w + 1) (by omega) (by omega) c5
    simpa using this
  have hB : heightB PF.cells (M * p - 1) = 1 := by
    have h := isCut_of_antiT _ (d := w + 1) (by omega) c6
    have e : Prof.span PF + 1 - (w + 1) = M * p := by omega
    rw [e] at h
    exact heightB_of_isCut PF hMp (by omega) h
  have hC : heightB PF.cells (t * p - 1) = 1 :=
    heightB_of_isCut PF htp (by omega) c1
  have hD : heightB PF.cells (t * p + w) = 1 := by
    have := heightB_of_isCut PF (d := t * p + (w + 1)) (by omega) (by omega) c2
    simpa [Nat.add_assoc] using this
  have hE : heightB PF.cells ((M - t) * p + w) = 1 := by
    have h := isCut_of_antiT _ (d := t * p) (by omega) c3
    have e : Prof.span PF + 1 - t * p = (M - t) * p + w + 1 := by omega
    rw [e] at h
    have := heightB_of_isCut PF (d := (M - t) * p + w + 1) (by omega) (by omega) h
    simpa using this
  have hF : heightB PF.cells ((M - t) * p - 1) = 1 := by
    have h := isCut_of_antiT _ (d := t * p + (w + 1)) (by omega) c4
    have e : Prof.span PF + 1 - (t * p + (w + 1)) = (M - t) * p := by omega
    rw [e] at h
    exact heightB_of_isCut PF hMtp (by omega) h
  exact lem_span_head_either PF PH hS hp hspan hA hB hC hD hE hF ht1 htM hm hw0 hw hcorner hsrcIncl

theorem pf216_cut_ten : IsCut (Prof.properPaddedInverse pf216) 10 :=
  Strip.isCut_properPadded_generic pf216 (by norm_num) (by rw [pf216_span]; norm_num)
    pf216_height_nine

theorem pf216_cut_two : IsCut (Prof.properPaddedInverse pf216) 2 := pf216_cuts.1.1
theorem pf216_cut_four : IsCut (Prof.properPaddedInverse pf216) 4 := by
  simpa using pf216_cuts.1.2
theorem pf216_cut_eight : IsCut (Prof.properPaddedInverse pf216) 8 := pf216_cuts.2.1.1

theorem pf216_turned_cut_two : IsCut (antiT (Prof.properPaddedInverse pf216)) 2 :=
  isCut_antiT_of (Prof.properPaddedInverse pf216) (by rw [pf216_span]; norm_num) pf216_cut_ten
theorem pf216_turned_cut_four : IsCut (antiT (Prof.properPaddedInverse pf216)) 4 :=
  isCut_antiT_of (Prof.properPaddedInverse pf216) (by rw [pf216_span]; norm_num) pf216_cut_eight
theorem pf216_turned_cut_eight : IsCut (antiT (Prof.properPaddedInverse pf216)) 8 :=
  isCut_antiT_of (Prof.properPaddedInverse pf216) (by rw [pf216_span]; norm_num) pf216_cut_four
theorem pf216_turned_cut_ten : IsCut (antiT (Prof.properPaddedInverse pf216)) 10 :=
  isCut_antiT_of (Prof.properPaddedInverse pf216) (by rw [pf216_span]; norm_num) pf216_cut_two

/-- **The head `1` of the chart `(colThree, stair321)` in the form of `lem:span-head`**: cuts of
both readings at the window ends and at the first window, neutral source heads in both readings
(from the chart), and the plain corner nonzero. -/
theorem oneCorner_span_head_one_cuts :
    ∃ CH IH : Finset (Fin (Prof.span pf216 + 1)),
      IsPaddedInverse (mulMat (Prof.span pf216) jtSeries) (Prof.properPaddedInverse pf216) CH IH ∧
      Incl 1 (1 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) CH IH ∧
      Incl 1 (1 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CH, IH, h1, h2, h3, -⟩ := lem_span_head_cuts pf216 pf216 rfl (M := 5) (p := 2)
    (w := 1) (t := 1) (by norm_num)
    (by rw [pf216_span]) (by norm_num) (by norm_num) rfl (by norm_num)
    (by rw [pf216_span]; norm_num) pf216_cut_two (by simpa using pf216_cut_four)
    (by simpa using pf216_turned_cut_two) (by simpa using pf216_turned_cut_four) pf216_cut_two
    pf216_turned_cut_two (Or.inl pf216_corner_two)
    (chart_hsrcIncl chart216_proper pf216_chartOf pf216 0 translate_zero.symm (t := 1)
      (by norm_num) (by rw [chart216_span]; norm_num) (by rw [pf216_span, chart216_span]; rfl)
      (by rw [pf216_span, chart216_width]; norm_num))
  exact ⟨CH, IH, h1, h2, h3⟩

/-- **The head `4` of the same chart: only the turned corner is nonzero.** -/
theorem oneCorner_span_head_four_cuts :
    ∃ CH IH : Finset (Fin (Prof.span pf216 + 1)),
      IsPaddedInverse (mulMat (Prof.span pf216) jtSeries) (Prof.properPaddedInverse pf216) CH IH ∧
      Incl 1 (4 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) CH IH ∧
      Incl 1 (4 * 2) pf216_hw0 (by rw [pf216_span]; norm_num) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CH, IH, h1, h2, h3, -⟩ := lem_span_head_cuts pf216 pf216 rfl (M := 5) (p := 2)
    (w := 1) (t := 4) (by norm_num)
    (by rw [pf216_span]) (by norm_num) (by norm_num) rfl (by norm_num)
    (by rw [pf216_span]; norm_num) (by simpa using pf216_cut_eight) (by simpa using pf216_cut_ten)
    (by simpa using pf216_turned_cut_eight) (by simpa using pf216_turned_cut_ten) pf216_cut_two
    pf216_turned_cut_two (Or.inr pf216_turned_corner_eight)
    (chart_hsrcIncl chart216_proper pf216_chartOf pf216 0 translate_zero.symm (t := 4)
      (by norm_num) (by rw [chart216_span]; norm_num) (by rw [pf216_span, chart216_span]; rfl)
      (by rw [pf216_span, chart216_width]; norm_num))
  exact ⟨CH, IH, h1, h2, h3⟩

end SkewRestorationClock.Domino
