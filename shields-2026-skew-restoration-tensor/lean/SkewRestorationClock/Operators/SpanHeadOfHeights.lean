/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadOfHeights.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Operators.SpanHeadInclMinusLocal

/-!
# `lem:span-head` for a ribbon outer: the local statements with the heights of every head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`local_heights_of_heights` derives the six heights that the local statements consume from the
heights
`H_B(jp + w) = H_B((j + 1) p - 1) = 1` at every head.  The three theorems below state
`lem_span_head_rows`, `lem_span_head_incl` and `lem_span_head_incl_minus` with exactly the
hypotheses of the
statements without the suffix and are proved from the local forms.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The six heights of the local statements from the heights of every head.** -/
theorem local_heights_of_heights {r : ℕ} (PF : Profile (r + 1)) {M p w t : ℕ}
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1) (ht1 : 1 ≤ t) (htM : t < M) :
    heightB PF.cells w = 1 ∧ heightB PF.cells (M * p - 1) = 1 ∧
      heightB PF.cells (t * p - 1) = 1 ∧ heightB PF.cells (t * p + w) = 1 ∧
      heightB PF.cells ((M - t) * p + w) = 1 ∧ heightB PF.cells ((M - t) * p - 1) = 1 := by
  refine ⟨by simpa using h1 0 (by omega), ?_, ?_, h1 t htM, h1 (M - t) (by omega), ?_⟩
  · have := h2 (M - 1) (by omega)
    rwa [show M - 1 + 1 = M by omega] at this
  · have := h2 (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  · have := h2 (M - t - 1) (by omega)
    rwa [show M - t - 1 + 1 = M - t by omega] at this


/-- The statement of `lem_span_head_rows` from the local form. -/
theorem lem_span_head_rows_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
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
      winSel 0 w (by omega) IH ⊆ winSel (t * p) w hw IH :=
  have hl := local_heights_of_heights PF h1 h2 ht1 htM
  lem_span_head_rows_local PF PH hS hp hspan hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2.1
    hl.2.2.2.2.2 ht1 htM hm hw0 hw hconjF hconjH hcorner hsrcIncl

/-- The statement of `lem_span_head_incl` from the local form. -/
theorem lem_span_head_incl_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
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
            (t * p) (t * p) (w + 1) 0)) :=
  have hl := local_heights_of_heights PF h1 h2 ht1 htM
  lem_span_head_incl_local PF PH hS hp hspan hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2.1
    hl.2.2.2.2.2 ht1 htM hm hw0 hw hconjF hconjH hcorner hsrcIncl

/-- The statement of `lem_span_head_incl_minus` from the local form. -/
theorem lem_span_head_incl_minus_of_heights {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' +
    1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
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
            (t * p) (t * p) (w + 1) 0)) :=
  have hl := local_heights_of_heights PF h1 h2 ht1 htM
  lem_span_head_incl_minus_local PF PH hS hp hspan hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2.1
    hl.2.2.2.2.2 ht1 htM hm hw0 hw hconjF hconjH hcorner hsrcIncl


end SkewRestorationClock.Operators
