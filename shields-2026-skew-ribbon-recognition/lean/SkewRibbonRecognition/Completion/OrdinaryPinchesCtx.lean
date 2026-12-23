/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.LandingBranchProducer
import SkewRibbonRecognition.Endpoints.PinchesFull

/-!
# The pinches at a positive landing in the branch context

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:pinches`: for an actual positive upper
`0 < w < v` on an ordinary finer, `s > w` and `t < δ`.  In the branch context the original mark of
the landing is `originalMark_of_branch`, and `pinches_of_original` gives the pinches whenever
`w < v`, that is `0 < δ`.

* `ordinary_pinches_of_ctx`: `w < s` and `t < δ` at a landing with `0 < δ`, from the branch context.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints

theorem ordinary_pinches_of_ctx {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) {s t : ℤ} (hph : L.μ.IsPhases s t)
    (hδ : 0 < L.δ) : (L.w : ℤ) < s ∧ t < L.δ := by
  have hw : (L.w : ℤ) < L.μ.widthZ := by
    have : L.δ = (L.μ.width : ℤ) - L.w := rfl
    have h2 : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    omega
  obtain ⟨h1, h2, -, -⟩ := pinches_of_original L hW hph hw (originalMark_of_branch hb)
  exact ⟨h1, h2⟩

end SkewRibbonRecognition
