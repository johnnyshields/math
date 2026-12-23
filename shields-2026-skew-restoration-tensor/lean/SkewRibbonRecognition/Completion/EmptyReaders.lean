-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EmptyReaders.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EmptyReaders.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EmptyReaders.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyGcd
import SkewRibbonRecognition.Cofaces.EmptyZero
import SkewRibbonRecognition.Boundary.MixedEmptyReader

/-!
# The empty zero response through its readers

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, `ph:ordinary-zero`, empty reading).

`EmptyZeroReaders` states, at the landing, what the zero first-response matrix supplies at an
empty finer: the mates of the parent at `w` and `N - w`, and the row and column readers of
`ph:ordinary-zero` with shift `δ = -w`.  `emptyZeroResponse_of_readers` derives
`EmptyZeroResponse landingAct` from it through `empty_cycles_of_readers`.

`recognition_of_readers_empty` is `thm:recognition` with `ph:ordinary-zero` read through its
readers in both the ordinary and the empty case, and `rt:mixed-empty` reduced to its cofactor
reading `MixedEmptyReader`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ph:ordinary-zero`, empty reading, at the landing.**  At an empty finer whose first response
matrix vanishes: the mates of `E` at `w` and `N - w`, and the row and column readers with shift
`δ = v - w`. -/
def EmptyZeroReaders : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W = ∅ → ¬ landingAct L →
    Mates L.E L.w ((span L.E : ℤ) - L.w) ∧
      OrdinaryRowReader L.μ.E L.μ.width L.δ ∧
      OrdinaryColReader L.μ.E L.μ.period.toNat L.μ.width 0 L.δ

/-- `EmptyZeroResponse`, from the readers at the landing. -/
theorem emptyZeroResponse_of_readers (h : EmptyZeroReaders) : EmptyZeroResponse landingAct := by
  intro n F H χ ψ L hctx hW
  by_cases hact : landingAct L
  · exact Or.inl hact
  right
  obtain ⟨hM, hR, hC⟩ := h n F H χ ψ L hctx hW hact
  have hv0 : L.μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
  have hw0 : 0 < L.w := by have := L.w_ne; omega
  exact ⟨L.w, empty_cycles_of_readers L.legal hW L.connV hw0 L.w_lt hM hR hC⟩

/-- **`thm:recognition`**, at `act = landingAct`, with `ph:ordinary-zero` read through its readers
in the ordinary and the empty case, the deck branch of `rt:line-finer` reduced to its coarse
statement, and `rt:mixed-empty` reduced to its cofactor reading. -/
theorem recognition_of_readers_empty (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReaders) (hER : EmptyZeroReaders) (hA : OrdinaryActiveExit landingAct)
    (hSC : SelfInnerCoarse) (hMER : MixedEmptyReader) (hMZ : MixedZeroResponse landingAct)
    (hMA : MixedActiveExit landingAct) : Recognition :=
  recognition_of_readers_coarse hp hLC hOR (emptyZeroResponse_of_readers hER) hA hSC
    (mixedEmptyCore_of_reader hMER) hMZ hMA

end SkewRibbonRecognition
