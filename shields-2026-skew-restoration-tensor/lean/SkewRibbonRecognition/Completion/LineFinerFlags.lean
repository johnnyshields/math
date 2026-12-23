-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineFinerFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineFinerFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineFinerFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRow
import SkewRibbonRecognition.Comparison.MateImplications

/-!
# The mate implications at a line finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "A line finer and the complete grouped
cofactor deck" (`app:boundary`, `rt:line-finer`), the first paragraph of the proof past the
aligned case: the source `E = V ∘_μ Row_{r+v}` has `X_E = r X_V + v` and `Y_E = r Y_V`
(`cellProfile_inner_of_row`), so every row flag lies in the residue `v` and every column flag in
the residue `0` modulo `r`.

`lineFlags_window` combines this with the open mate implications `ph:UM` of any legal upper mark
`ω` of `E` whose period `Q` is not divisible by `r`: no row flag lies in the open low window
`0 < x < w`, and no column flag lies in the open high window `Q < y < S`.  The residue
`r ∤ Q` is exactly the hypothesis `¬ μ.period ∣ χ.period` of the line-finer setting.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **Row flags vanish in the open low window; column flags vanish in the open high window.**
Let `ω` be a legal mark of `E`, where `E` has the row-inflated profile `P.lift s`, and suppose the
period `s.q` of the finer does not divide the period `Q` of `ω`.  Then no row flag of `E` lies in
`0 < x < w` and no column flag lies in `Q < y < S`. -/
theorem lineFlags_window {ω : MarkedInner} (hl : ω.IsLegal) {k : ℕ} {P : Profile k}
    {s : RowShift} (hP : cellProfile ω.E = ⟨k, (P.lift s)⟩)
    (hQ : ¬ (s.q : ℤ) ∣ ω.period) :
    (∀ x : ℤ, 0 < x → x < ω.width → x ∉ betaX ω.E) ∧
      ∀ y : ℤ, ω.period < y → y < (span ω.E : ℤ) → y ∉ betaY ω.E := by
  obtain ⟨hm1, hm2⟩ := mates_of_legal hl
  obtain ⟨-, hsp⟩ := period_span hl
  have hS : (span ω.E : ℤ) - ω.width = ω.period := by omega
  rw [hS] at hm1 hm2
  refine ⟨fun x hx0 hxw hx => ?_, fun y hy1 hy2 hy => ?_⟩
  · have h2 := hm1 x hx hx0 hxw
    obtain ⟨i, hi⟩ := (mem_betaX_profile hP x).mp hx
    obtain ⟨j, hj⟩ := (mem_betaX_profile hP (ω.period + x)).mp h2
    rw [Profile.xi_lift] at hi hj
    exact hQ ⟨P.xi j - P.xi i, by linear_combination (-1 : ℤ) * hj + hi⟩
  · have h2 := hm2 y hy hy1 hy2
    obtain ⟨i, hi⟩ := (mem_betaY_profile hP y).mp hy
    obtain ⟨j, hj⟩ := (mem_betaY_profile hP (y - ω.period)).mp h2
    rw [Profile.zeta_lift] at hi hj
    exact hQ ⟨P.zeta i - P.zeta j, by linear_combination (-1 : ℤ) * hi + hj⟩

end SkewRibbonRecognition
