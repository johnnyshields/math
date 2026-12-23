/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# The phases of a case-(a) finer, ordinary or empty

The facts of an ordinary finer used by the bridge to the composed source `E = V ∘_μ J`
(`rt:principal-star`) hold verbatim at an empty finer (`s = t = 0`, `v = 0`): the phases lie in
`[0, v]`, the closed words read `X_J(s) = 0`, `Y_J(t) = 1`, and `v ∈ X_J` whenever `s < v`.
These are the only inputs of the bridge that mention the mark beyond its row and column
descriptions, so the bridge is restated for `μ.HasPhases s t`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section caseA

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
  (hph : μ.HasPhases s t)

include hph

/-- The phases lie in `[0, v]`. -/
theorem caseA_phases : 0 ≤ s ∧ s ≤ μ.width ∧ 0 ≤ t ∧ t ≤ μ.width := hasPhases_bounds hph

include hl hc

/-- The slot values of the case-(a) finer: `X_J(s) = 0`, `Y_J(t) = 1`, `X_J(r + s) = 1`,
`Y_J(r + t) = 0`. -/
theorem caseA_slots :
    Xw μ.E s = 0 ∧ Yw μ.E t = 1 ∧ Xw μ.E (μ.period + s) = 1 ∧ Yw μ.E (μ.period + t) = 0 := by
  have h0 := port_zero hl hph
  have h1 := port_one hl hph
  rw [hc] at h0 h1
  simp only [portDecode, Prod.mk.injEq, zero_mul, zero_add, one_mul] at h0 h1
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

/-- `v ∈ X_J` when `s < v`. -/
theorem caseA_Xv (hs : s < μ.width) : Xw μ.E μ.width = 1 := by
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, h⟩
  · have he : μ.IsLegalEmpty := ⟨hl, hW⟩
    have : (μ.width : ℤ) = 0 := he.width_zero
    omega
  · exact (ordinary_ends hl hc h hW).2.2.1 hs

end caseA

end SkewRibbonRecognition
