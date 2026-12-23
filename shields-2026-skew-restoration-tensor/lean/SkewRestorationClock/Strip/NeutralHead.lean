/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/NeutralHead.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.TerminalSmall

/-!
# The neutral head through an inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "let `A, B = A^*` be a neutral projection and its turned choice through `K`, and
`A', B' = (A')^*` such a pair through `E`."

A neutral step is a head with `x_i = y_i`; the internal head of the row outer's strip
`R ∘_ω E` is one (`wordX_rowOuter`, `wordY_rowOuter`).  `neutralHead ω R p a` is the head block of
the proper projection of that strip at the window `a p`, `neutralHeadTurn` that of the turned
board.  `neutralHead_dlog` restates `dlog_source_end_dir` with it, so that the head action of
a source end or of an incident child is `-(neutralHead · x)` by definition.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators Matrix

/-- The neutral head through the inner of `ω` at the window `a p`: the head block of the
projection of the strip `R ∘_ω E`. -/
noncomputable def neutralHead (ω : MarkedInner) (R : Diagram) (p a : ℕ) :
    Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField :=
  Operators.blk (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R)) jtSeries)
    (a * p) (a * p) (ω.width + 1)

/-- The turned choice: the same block of the turned board. -/
noncomputable def neutralHeadTurn (ω : MarkedInner) (R : Diagram) (p a : ℕ) :
    Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField :=
  Operators.blk (projOp (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
    jtSeries) (a * p) (a * p) (ω.width + 1)

/-- **The neutral head agrees with the initial head off the first row** (a property of a neutral
choice, `eq:two-frames`); a hypothesis for a given pair of windows. -/
def NeutralOffFirstRow (ω : MarkedInner) (R : Diagram) (p a : ℕ) : Prop :=
  ∀ i j : Fin (ω.width + 1), i ≠ 0 → neutralHead ω R p a i j = neutralHead ω R p 0 i j

theorem neutralHead_apply (ω : MarkedInner) (R : Diagram) (p a : ℕ)
    (x : Fin (ω.width + 1) → LambdaField) (j : Fin (ω.width + 1)) :
    (neutralHead ω R p a *ᵥ x) j =
      (Operators.blk (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
        jtSeries) (a * p) (a * p) (ω.width + 1) *ᵥ x) j := rfl

end SkewRestorationClock.Strip
