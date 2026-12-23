-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingNormalize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingNormalize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingNormalize.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.WholeRotation

/-!
# Southwest-normalizing the coarse factors of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("the first and last `r`
source windows ... come from the same literal `J`"): composition with a translated outer is a
translate of the composition (`MarkedInner.compose_translate_outer`), so the position of the coarse
factors `V`, `V'` is immaterial.  Every field of `LandingData` is invariant under translating the
coarse factors, so the landing with `V`, `V'` southwest-normalized exists.

* `chart_translate_outer_minimal`: `⟨translate u V, μ⟩` is source-minimal on its composition when
  `⟨V, μ⟩` is.
* `LandingData.normalizeV`: the landing with `V ↦ normalize V`, `V' ↦ normalize V'`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem translate_cancel (a : ℤ × ℤ) (D : Diagram) : translate a (translate (-a) D) = D := by
  rw [translate_translate, add_neg_cancel, translate_zero]

theorem chart_translate_outer_minimal {μ : MarkedInner} {V : Diagram} (u : ℤ × ℤ)
    (h : (⟨V, μ⟩ : Chart).IsSourceMinimal (μ.compose V)) :
    (⟨translate u V, μ⟩ : Chart).IsSourceMinimal (μ.compose (translate u V)) := by
  obtain ⟨hp, hc, hm⟩ := h
  have hV : V.Nonempty := hp.1.2.1
  have e : μ.compose (translate u V) = translate (μ.outerShift u) (μ.compose V) :=
    MarkedInner.compose_translate_outer u hV μ
  have hp' : (⟨translate u V, μ⟩ : Chart).IsProperLegal := by
    refine ⟨isConnectedSkew_translate u hp.1, ?_, hp.2.2.1, hp.2.2.2⟩
    rw [card_translate]; exact hp.2.1
  have hc' : (⟨translate u V, μ⟩ : Chart).IsChartOf (μ.compose (translate u V)) :=
    ⟨0, by rw [translate_zero]; rfl⟩
  have hs1 := hp.score_eq hc
  have hs2 := hp'.score_eq hc'
  refine ⟨hp', hc', fun χ' hχ' hχ'c => ?_⟩
  rw [e, Chart.isChartOf_translate_iff] at hχ'c
  have := hm χ' hχ' hχ'c
  rw [hs2, show span (μ.compose (translate u V)) = span (μ.compose V) by
    rw [e, span_translate]]
  rw [hs1] at this
  exact this

/-- **The landing with southwest-normalized coarse factors.** -/
noncomputable def Comparison.LandingData.normalizeV (L : LandingData) : LandingData where
  μ := L.μ
  V := SkewGluing.normalize L.V
  V' := SkewGluing.normalize L.V'
  w := L.w
  legal := L.legal
  connV := isConnectedSkew_normalize L.connV
  connV' := isConnectedSkew_normalize L.connV'
  span_ge := by unfold SkewGluing.normalize; rw [SkewGluing.span_translate]; exact L.span_ge
  span_eq := by unfold SkewGluing.normalize; rw [SkewGluing.span_translate, SkewGluing.span_translate]; exact L.span_eq
  schur_eq := by
    unfold SkewGluing.normalize
    rw [cellSchur_translate, cellSchur_translate]; exact L.schur_eq
  ne := fun t h => by
    have h1 : translate (-(sw L.V')) L.V' = translate (t + -(sw L.V)) L.V := by
      have : SkewGluing.normalize L.V' = translate t (SkewGluing.normalize L.V) := h
      unfold SkewGluing.normalize at this
      rw [this, translate_translate]
    have h2 := congrArg (SkewGluing.translate (sw L.V')) h1
    rw [translate_cancel, translate_translate] at h2
    exact L.ne _ h2
  minimal := chart_translate_outer_minimal (-(sw L.V)) L.minimal
  w_lt := L.w_lt
  w_ne := L.w_ne

end SkewRibbonRecognition
