-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Defs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Defs.lean (spanning ribbon head inclusions)
import SkewGluing.MainTheorems

/-!
# The smaller-area package

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `def:joint`).

Marked charts, legal marks, source-minimal charts, keys, rooted and chartless diagrams, and the
connected Schur class of a function are those of `SkewGluing`: `Chart`, `Chart.IsProperLegal`,
`Chart.IsSourceMinimal`, `Chart.key`, `HasProperChart`, `connectedClass`, `RotationMates`.
The three assertions of `def:joint` at a connected Schur class are stated here, and
`JointBelow n` is their conjunction over every connected Schur class of area less than `n`.
It is a hypothesis of the paper's theorems, never proved in the tree.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Rootedness transfer at the connected Schur class of `P`: one rooted member makes every member
rooted. -/
def RootednessTransfer (P : Lambda) : Prop :=
  (∃ F, connectedClass P F ∧ HasProperChart F) → ∀ G, connectedClass P G → HasProperChart G

/-- Root existence at the connected Schur class of `P`: a class that is not a single rotation
orbit has a rooted member. -/
def RootExistence (P : Lambda) : Prop :=
  (∃ F G, connectedClass P F ∧ connectedClass P G ∧ ¬ RotationMates F G) →
    ∃ F, connectedClass P F ∧ HasProperChart F

/-- The three assertions of `def:joint` at the connected Schur class of `P`. -/
def JointAt (P : Lambda) : Prop :=
  RootednessTransfer P ∧ RootExistence P ∧ RootedKeyInvariance P

/-- `def:joint`: the package `𝖩_{<n}` asserts `JointAt P` at every connected Schur class all of
whose members have area less than `n`. -/
def JointBelow (n : ℕ) : Prop :=
  ∀ P : Lambda, (∀ F, connectedClass P F → F.card < n) → JointAt P

theorem JointBelow.mono {m n : ℕ} (h : m ≤ n) (hn : JointBelow n) : JointBelow m :=
  fun P hP => hn P fun F hF => (hP F hF).trans_le h

end SkewRibbonPeriod
