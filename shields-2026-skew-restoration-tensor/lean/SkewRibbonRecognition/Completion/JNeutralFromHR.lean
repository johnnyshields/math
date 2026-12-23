-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/JNeutralFromHR.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/JNeutralFromHR.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/JNeutralFromHR.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.JNeutralLeftRecord
import SkewRibbonRecognition.Completion.OrdPinEntry3b

/-!
# The `J`-side neutral left record from the dual inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`.  The
determinant hypothesis `hRJ` of `J_neutral_left_record_one` and `J_neutral_left_record_zero` is the
determinant of `hdetTJ_of_hR`, so it follows from `DualDetInputs`.  The remaining named hypothesis
of the `J` side is `cf_{r+s} ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℕ}
  (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))

include hc hW hph in
theorem hRJ_of_dualInputs (hin : DualDetInputs hW s t) :
    (jtK (neutralAlphabet L s t) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 :=
  hdetTJ_of_hR hW hc hph hin

include hc hW hph in
theorem J_neutral_left_record_one_of_inputs {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hBi : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (hin : DualDetInputs hW s t)
    (hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 1 (Comparison.leftRecord (neutralAlphabet L s t) L.μ.period.toNat s B₀ C₀ b) =
      -cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (B₀ b) /
        cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s) :=
  J_neutral_left_record_one hc hW hph B₀ C₀ hBi hCi hB hC (hRJ_of_dualInputs hc hW hph hin) hcf b


include hc hW hph in
theorem J_neutral_left_record_zero_of_inputs {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hBi : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (hin : DualDetInputs hW s t)
    (hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
    (b : Fin k) :
    PowerSeries.coeff 0 (Comparison.leftRecord (neutralAlphabet L s t) L.μ.period.toNat s B₀ C₀ b) =
      if B₀ b ≤ L.μ.width then
        -cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + B₀ b) /
          cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s)
      else 0 :=
  J_neutral_left_record_zero hc hW hph B₀ C₀ hBi hCi hB hC (hRJ_of_dualInputs hc hW hph hin) hcf b


/-- **The named residual inputs of the neutral route, in one structure**: the dual inputs
(`hR`, `hcf0`) and the `J`-side coframe entry `cf_{r+s} ≠ 0` at the neutral alphabet. -/
structure NeutralResiduals (hW : L.μ.W.Nonempty) (s t : ℕ) : Prop where
  dual : DualDetInputs hW s t
  hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0

end SkewRibbonRecognition
