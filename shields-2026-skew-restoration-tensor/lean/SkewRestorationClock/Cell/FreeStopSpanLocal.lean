/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopSpanLocal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSpan
import SkewRestorationClock.Operators.SpanHeadInclLocal
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Grid.BoardTransport

/-!
# A spanning internal head is a stop, from six heights

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads, `lem:span-head`): "A spanning pair is a stop by the residue
proof of `lem:span-head`."

`stopAt_of_spanning_local` is `stopAt_of_spanning` with the heights of every head window replaced by
the six heights the proof of `lem:span-head` uses (the sites `w`, `M p - 1`, `t p - 1`, `t p + w`,
`(M - t) p + w`, `(M - t) p - 1`).  The six heights hold for a nonribbon outer at a head `t` with
`heightB D (t - 1) = heightB D t = heightB D (M - t - 1) = heightB D (M - t) = 1` and `D`
of height one at `0` and `M - 1`, so the statement applies to a chart whose only free heads are the
first and last internal ones.

`stopAt_of_chart_corner` is the statement for a chart whose mate has a nonzero plain corner at the
head: the source inclusions are those of the chart (`Domino.chart_hsrcIncl`) and the conjugate
sums are derived from the corner (`Operators.conj_of_corner`).  `incl_of_chart_corner` is the
inclusion `Incl` of the board data at the first internal head, from the same inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

variable {m w s : ℕ}

/-- **A spanning internal head is a stop, from the six local heights** (`lem:span-head`). -/
theorem stopAt_of_spanning_local {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF' : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : Operators.blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0
      (Fin.last w) ≠ 0)
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    (D : EnterBoardData (Prof.span PF) w p) (hLH : D.LH = castBoard PH hm) :
    StopAt D t := by
  obtain ⟨CH, IH, -, -, -, hP, -⟩ := lem_span_head_incl_local PF PH hS hp hspan hA hB hC hD hE hF'
    ht1 htM hm hw0 hw hconjF hconjH hcorner hsrcIncl
  exact stopAt_of_rows D (by rw [hLH]; exact hP)

/-- **A head with a nonzero mate corner is a stop, for a chart** (`lem:span-head`).  The chart
`χ` has outer of span `M`, `F` is the source word of `PF`, and the board data `D` is that of the
pair at the window `p` with mate board `castBoard PH hm`; the head is the `t`-th internal head. -/
theorem stopAt_of_chart_corner {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t : ℕ}
    (hA : heightB PF.cells χ.ω.width = 1)
    (hB : heightB PF.cells (span χ.D * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + χ.ω.width) = 1)
    (hE : heightB PF.cells ((span χ.D - t) * p + χ.ω.width) = 1)
    (hF : heightB PF.cells ((span χ.D - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw0 : 0 < χ.ω.width)
    (hcorner : Operators.blk (castBoard PH hm) (t * p) (t * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0)
    (D : EnterBoardData (Prof.span PF) χ.ω.width p) (hLH : D.LH = castBoard PH hm) :
    StopAt D t := by
  have hcorner' : Operators.blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := hcorner
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hchart.span_data hF'
  have hspan : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hwin : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have : (t + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  obtain ⟨hconjF, hconjH⟩ := Operators.conj_of_corner PF PH hS hm hw0 hwin hcorner'
  exact stopAt_of_spanning_local PF PH hS (by omega) hspan hA hB hC hD hE hF ht1 htM hm hw0 hwin
    hconjF hconjH hcorner' (Domino.chart_hsrcIncl hchart hF' PF v hFeq ht1 htM hspan hwin) D hLH

/-- **The first internal head has the initial inclusion, for a chart with a nonzero mate corner**
(`lem:span-head`).  The inputs are those of `stopAt_of_chart_corner` at `t = 1`; the conclusion is
the inclusion `Incl` of the board data at the window `p`. -/
theorem incl_of_chart_corner {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t : ℕ} (ht : t = 1)
    (hA : heightB PF.cells χ.ω.width = 1)
    (hB : heightB PF.cells (span χ.D * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + χ.ω.width) = 1)
    (hE : heightB PF.cells ((span χ.D - t) * p + χ.ω.width) = 1)
    (hF : heightB PF.cells ((span χ.D - t) * p - 1) = 1)
    (htM : t < span χ.D) (hw0 : 0 < χ.ω.width)
    (hcorner : Operators.blk (castBoard PH hm) (t * p) (t * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0)
    (D : EnterBoardData (Prof.span PF) χ.ω.width p) (hLH : D.LH = castBoard PH hm)
    (hw00 : 0 + (χ.ω.width + 1) ≤ Prof.span PF + 1) :
    Incl χ.ω.width p hw00 D.hws D.CH D.IH := by
  subst ht
  have hcorner' : Operators.blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := hcorner
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hchart.span_data hF'
  have hspan : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hwin : 1 * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have : (1 + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
    nlinarith
  obtain ⟨hconjF, hconjH⟩ := Operators.conj_of_corner PF PH hS hm hw0 hwin hcorner'
  obtain ⟨CH, IH, hP, hI, -⟩ := lem_span_head_incl_local PF PH hS (by omega) hspan hA hB hC hD hE
    hF le_rfl htM hm hw0 hwin hconjF hconjH hcorner'
    (Domino.chart_hsrcIncl hchart hF' PF v hFeq le_rfl htM hspan hwin)
  have hP' : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (castBoard PH hm) CH IH := hP
  have hH' := D.hH
  rw [hLH] at hH'
  obtain ⟨e1, e2⟩ := Grid.IsPaddedInverse.sel_unique hP' hH'
  have key : ∀ b (hb : b + (χ.ω.width + 1) ≤ Prof.span PF + 1), b = p →
      Incl χ.ω.width b hw00 hb CH IH → Incl χ.ω.width p hw00 D.hws CH IH := by
    intro b hb e h
    subst e
    exact h
  have := key (1 * p) hwin (one_mul p) hI
  rw [e1, e2] at this
  exact this

end SkewRestorationClock.Cell
