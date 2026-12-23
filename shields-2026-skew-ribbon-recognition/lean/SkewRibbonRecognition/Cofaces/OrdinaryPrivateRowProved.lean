/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryClockPoint

/-!
# The ordinary row reader at a private row, unconditionally

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`: an outside-constant
response at an available numerator input whose target lies in `(v, r)` forces the target out of
`X_J`.  `ordClockPoint` supplies the mark-only coherent point of
`ordinary_private_row_absent`.

* `ordinary_private_row_absent_proved`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- **The row reader at a private row.** -/
theorem ordinary_private_row_absent_proved {L : LandingData} (hc : L.μ.case = .a)
    (hW : L.μ.W.Nonempty) {s t : ℤ} (hph : L.μ.IsPhases s t) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p)) : p.val - L.δ ∉ betaX L.μ.E :=
  ordinary_private_row_absent hc hW hph (ordClockPoint hc hW hph) σ p hb1 hb2 h

end SkewRibbonRecognition
