-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdinaryActivationEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdinaryActivationEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdinaryActivationEmpty.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.RowMark

/-!
# Ordinary activation at an empty horizontal upper

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Whole currents and the first
complete grade" (`app:physical`, `ph:ordinary-activation`), the last sentence: "The same equality
holds with `B = 1`, `𝒲 = 1` at an empty horizontal upper, interpreted by `ph:rectangular-splice`."

With `B = 1` and `𝒲 = 1` the equality `B 𝒢_Q = 𝒲 s_{Row₂ ∘_ω E} + (∂_{h_w} B) s_E²` reads
`𝒢_Q = s_{Row₂ ∘_ω E}`, because the empty mark has no seed letter and `∂_{h_w} B = 0`.  This is
the rectangular splice for the empty mark.  The positive-width equality, with the signed contact
cofactor `B` and the Wronskian `𝒲`, is not proved here.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-activation`, empty horizontal upper.** -/
theorem ordinaryActivation_empty_proved {ω : MarkedInner} (hemp : ω.IsEmptyMark)
    (hl : ω.IsLegal) (hA : IsConnectedSkew ω.E) {n : ℕ} {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) :
    globalScalar P ((span ω.E : ℤ) - ω.width) = cellSchur (twoCopy ω) :=
  (cellSchur_twoCopy_of_isEmptyMark hemp hl hA hP).symm

end SkewRibbonRecognition
