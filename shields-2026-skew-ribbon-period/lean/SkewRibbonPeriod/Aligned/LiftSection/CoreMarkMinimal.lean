/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.LiteralCore

/-!
# Source-minimal charted inners are literal core quotients

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

`CoreMarkMinimal` is the literal quotient restricted to inners that carry a source-minimal chart:
every connected diagram of smaller area with the same Schur function is a translate of `ω ∘ D` for
the mark `ω` or its rotation.  The unrestricted statement, for an arbitrary charted inner, is false
(a composite inner admits a finer chart whose composites are not of the displayed form), so the
restriction is part of the statement.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **The literal core quotient through a source-minimal mark** (statement). -/
def CoreMarkMinimal : Prop :=
  ∀ (n : ℕ), JointBelow n → ∀ {η : MarkedInner} {J S : Diagram},
    (⟨J, η⟩ : Chart).IsSourceMinimal (η.compose J) → IsConnectedSkew S → S.card < n →
    cellSchur S = cellSchur (η.compose J) →
    ∃ (ω : MarkedInner) (D : Diagram) (t : ℤ × ℤ), (ω = η ∨ ω = η.rotate) ∧ IsConnectedSkew D ∧
      span D = span J ∧ S = translate t (ω.compose D)

/-- `CoreMarkMinimal` holds. -/
theorem coreMarkMinimal : CoreMarkMinimal :=
  fun _ hJ _ _ _ hχ hS hSn hSJ => literal_of_source_minimal hJ hχ hS hSn hSJ

end SkewRibbonPeriod
