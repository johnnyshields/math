-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTotalClearField.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTotalClearField.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTotalClearField.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The four channels over a common denominator

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): after the port scalars are peeled off, the four channels share the
denominator `B² N² A^{2(m-1)}`, where `B = jtDet Bp Cp`, `N = det N` and `A = G₀`.
`total_clear_field` is the field identity that clears it; the instantiation is
`SourceReductionTotalClear`.

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem total_clear_field {F : Type*} [Field F]
    (B N a gs e cU cL u l Lmm LmR LLm LLR X1 X2 X3 X4 D ε ε' : F) (m1 : ℕ)
    (hB : B ≠ 0) (hN : N ≠ 0) (ha : a ≠ 0) (hgs : gs ≠ 0) (hε : ε ^ 2 = 1)
    (hcU : cU = u / B) (hcL : cL = ε' * gs * l / B)
    (hmm : Lmm = X1 / (N ^ 2 * gs * a ^ (2 * m1)))
    (hmR : LmR = X2 / (a ^ m1 * N ^ 2))
    (hLm : LLm = X3 / (a ^ m1 * gs * N ^ 2))
    (hLR : LLR = X4 / N ^ 2)
    (he : e = ε * D / (a ^ m1 * B)) :
    B ^ 2 * N ^ 2 * a ^ (2 * m1) * (cU * cL * Lmm + cU * e * LmR + cL * e * LLm + e ^ 2 * LLR) =
      ε' * u * l * X1 + ε * u * D * X2 + ε' * ε * l * D * X3 + D ^ 2 * X4 := by
  subst hcU hcL hmm hmR hLm hLR he
  have h2 : (2 : ℕ) * m1 = m1 + m1 := by ring
  rw [h2, pow_add]
  have hε2 : ε ^ 2 = 1 := hε
  field_simp
  linear_combination (D ^ 2 * X4) * hε2

end SkewRibbonRecognition
