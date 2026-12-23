-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinInputsJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinInputsJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinInputsJ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinHcf0
import SkewRibbonRecognition.Completion.OrdPinFinal2

/-!
# The neutral entry inputs, stated on the `J` side

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the three nonvanishing inputs
`hR`, `hcf`, `hcf0` of the neutral entry identity, with `hcf0` replaced by the equivalent statement
that the numerator coefficient `P^rot_{v-t}` of the rotation of `J` is nonzero at the neutral
alphabet.

* `NeutralEntryInputsJ`, `NeutralEntryInputsJ.toInputs`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The three nonvanishing inputs, all in the coordinate field of `J`. -/
structure NeutralEntryInputsJ {L : LandingData} (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop where
  hR : neutralPsi L s t (SkewGluing.jtMatrix
    (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
    (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det ≠ 0
  hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0
  hP : cofacePK (fun m => neutralPsi L s t (hh m))
    (cellProfile (SkewGluing.rotate L.μ.E)).2 (((L.μ.width - t : ℕ) : ℤ)) ≠ 0

theorem NeutralEntryInputsJ.toInputs {L : LandingData} {hW : L.μ.W.Nonempty} {s t : ℕ}
    (hca : L.μ.case = .a) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (h : NeutralEntryInputsJ hW s t) : NeutralEntryInputs' hW s t :=
  { hR := h.hR
    hcf0 := (hcf0_iff_cofacePK hW hca hph h.hR).2 h.hP
    hcf := h.hcf }

end SkewRibbonRecognition
