-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingNormalizeCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingNormalizeCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingNormalizeCurrent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LandingSwNormalized

/-!
# `ph:current` transports along the normalization of the coarse factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:current`: the raised current
`T_Q(E) = T_Q(U)` is read off the beta profile of each source, which does not see the position of
the source.  The sources of the normalized landing are translates of those of the landing
(`MarkedInner.compose_translate_outer`), and the raised level `Q = S - w` is unchanged.

* `diagramRaisedTrace_translate`: invariance of the raised trace under translation.
* `LandingData.currentEq_normalizeV`: `CurrentEq L ↔ CurrentEq L.normalizeV`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem diagramRaisedTrace_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) (Q : ℤ) :
    diagramRaisedTrace (translate v D) Q = diagramRaisedTrace D Q := by
  unfold diagramRaisedTrace
  rw [cellProfile_translate hD]

theorem Comparison.LandingData.currentEq_normalizeV (L : LandingData) :
    CurrentEq L.normalizeV ↔ CurrentEq L := by
  have hV := L.connV
  have hV' := L.connV'
  have hEc : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose hV
  have hUc : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose hV'
  have e1 : L.normalizeV.E = translate (L.μ.outerShift (-(sw L.V))) L.E :=
    MarkedInner.compose_translate_outer _ hV.2.1 L.μ
  have e2 : L.normalizeV.U = translate (L.μ.outerShift (-(sw L.V'))) L.U :=
    MarkedInner.compose_translate_outer _ hV'.2.1 L.μ
  have hQ : L.normalizeV.Q = L.Q := by
    unfold LandingData.Q LandingData.S
    rw [e1, span_translate]; rfl
  unfold CurrentEq
  rw [hQ, e1, e2, diagramRaisedTrace_translate hEc, diagramRaisedTrace_translate hUc]

end SkewRibbonRecognition
