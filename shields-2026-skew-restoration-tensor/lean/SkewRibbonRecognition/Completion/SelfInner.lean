-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfInner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfInner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfInner.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyWide

/-!
# A self-rotational finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint scalars and ordinary reflection"
(`app:endpoints`, `rt:self-inner`).

`selfInner_of_coarse` assembles `rt:self-inner` from its scalar calculation, carried as
`SelfInnerCoarse` with the paper's conclusion: at a self-rotational finer the coarse outers satisfy
`V' = V` or `V' = V*` up to translation, or an actual proper chart of `E` of strictly smaller
score exists.  The final transport step is proved here (`mainFiber_of_rotated_coarse`): when
`V'` is a translate of `V*` and the full marked finer is self-rotational, `U = V' ∘_μ J` is a
translate of the rotation of `E = V ∘_μ J`, so the second original inner is a translate of the
first or of its rotation, and the literal and rotation cases of `thm:recognition` give the
prescribed fiber.  The alternative `V' = V` is excluded by the landing (`LandingData.ne`), and an
improving chart contradicts the minimum held on `E`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`rt:self-inner`, the scalar calculation.**  At a self-rotational full marked finer, the
global comparison (the empty-finer scalar `rt:self-empty-scalar`, the positive scalar
`rt:self-positive-scalar` with the reader correction `rt:self-reader-correction`, and
`rt:principal-star` in the principal range) gives the entire endpoint product, and
`rt:endpoint-product` gives `V' = V` or `V' = V*`; when no reader exists the residue fold gives an
actual proper chart of `E` of strictly smaller score. -/
def SelfInnerCoarse : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    Reflection L →
    (∃ t, L.V' = translate t L.V) ∨ (∃ t, L.V' = translate t (SkewGluing.rotate L.V)) ∨
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf L.E ∧ χ'.score < (⟨L.V, L.μ⟩ : Chart).score

/-- A self-rotational marked inner composes a rotated outer to a translate of the rotated
composite. -/
theorem compose_rotate_of_reflection {μ : MarkedInner} (hR : μ.rotate.EquivTranslate μ)
    {V : Diagram} (hV : V.Nonempty) :
    ∃ t, μ.compose (SkewGluing.rotate V) = translate t (SkewGluing.rotate (μ.compose V)) := by
  obtain ⟨t, ht⟩ := hR
  refine ⟨t, ?_⟩
  have e : μ.compose (SkewGluing.rotate V) =
      (μ.rotate.translateBy t).compose (SkewGluing.rotate V) := by rw [← ht]
  rw [e, ← MarkedInner.translate_eq_translateBy, MarkedInner.compose_translate,
    MarkedInner.rotate_compose hV μ]

/-- **The transport step of `rt:self-inner`.** -/
theorem mainFiber_of_rotated_coarse {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hctx : BranchCtx n F H χ ψ L) (hR : Reflection L)
    (hV : ∃ t, L.V' = translate t (SkewGluing.rotate L.V)) : MainFiber H χ := by
  obtain ⟨h, hp, -, -, ⟨b, ⟨t1, ht1⟩, ⟨t2, ht2⟩, -⟩, -⟩ := hctx
  obtain ⟨t, ht⟩ := hV
  obtain ⟨s, hs⟩ := compose_rotate_of_reflection hR (V := L.V) L.connV.2.1
  -- `U` is a translate of the rotation of `E`
  have hU : L.U = translate (L.μ.outerShift t + s) (SkewGluing.rotate L.E) := by
    change L.μ.compose L.V' = _
    rw [ht, MarkedInner.compose_translate_outer t (isConnectedSkew_rotate L.connV).2.1 L.μ, hs,
      SkewGluing.translate_translate]
    rfl
  have hE : χ.ω.E = translate (-t1) L.E := by
    rw [ht1, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  apply literal_mainFiber h hp
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ht2
    right
    refine ⟨-t2 + (L.μ.outerShift t + s) + -t1, ?_⟩
    have : ψ.ω.E = translate (-t2) L.U := by
      rw [ht2, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    rw [this, hU, SkewGluing.translate_translate, ht1, rotate_translate_eq,
      SkewGluing.translate_translate]
  | true =>
    simp only [ite_true] at ht2
    left
    have e1 : ψ.rotate.ω.E = SkewGluing.rotate ψ.ω.E := rfl
    rw [e1] at ht2
    have : ψ.ω.E = SkewGluing.rotate (translate (-t2) L.U) := by
      rw [ht2, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero,
        SkewGluing.rotate_rotate]
    refine ⟨-(-t2 + (L.μ.outerShift t + s)) + t1, ?_⟩
    rw [this, hU, SkewGluing.translate_translate, rotate_translate_eq, SkewGluing.rotate_rotate,
      ht1, SkewGluing.translate_translate]

/-- **`rt:self-inner`**, from its scalar calculation. -/
theorem selfInner_of_coarse (hC : SelfInnerCoarse) : SelfInner := by
  intro n F H χ ψ L hctx hR
  rcases hC n F H χ ψ L hctx hR with ⟨t, ht⟩ | hrot | ⟨χ', h1, h2, h3⟩
  · exact absurd ht (L.ne t)
  · exact mainFiber_of_rotated_coarse hctx hR hrot
  · exact absurd (L.minimal.2.2 χ' h1 h2) (not_le.mpr h3)

/-- **`thm:recognition`**, with `rt:wide`, `rt:boundary`, the literal case of `rt:line-finer` and
the transport step of `rt:self-inner` discharged. -/
theorem recognition_of_inputs_self (hp : PeriodRigidity) (hLG : LineFinerGcd)
    (hLD : LineFinerDeck) (act : LandingData → Prop) (hZ : OrdinaryZeroResponse act)
    (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act) (hSC : SelfInnerCoarse)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_line hp hLG hLD act hZ hZE hA (selfInner_of_coarse hSC) hME hMZ hMA

end SkewRibbonRecognition
