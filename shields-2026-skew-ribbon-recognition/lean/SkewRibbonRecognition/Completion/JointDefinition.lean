/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Reduction.Defs

/-!
# The smaller-area package `def:joint`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The smaller-area package" (`def:joint`).

The package `\Jlower` at a connected Schur class asserts rootedness transfer, root existence and
key invariance (`SkewRibbonPeriod.JointAt`); below `n` it is asserted at every connected Schur
class all of whose members have area less than `n` (`SkewRibbonPeriod.JointBelow`).  A diagram is
rooted when it has a proper legal chart (`SkewGluing.HasProperChart`).  The declarations here
restate the three clauses of the definition and identify them with the tree's `JointAt` and
`JointBelow`, which `OriginalCharts.joint` carries.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`def:joint`.**  The hypothesis `\Jlower` below `n`: at every connected Schur class of
occupied area less than `n`, (1) one rooted member makes every member rooted, (2) a class with two
rotation orbits has a rooted member, (3) any two rooted members have the same source-minimal
marked key, modulo transported full-mark rotation and the gauge. -/
def JointLower (n : ℕ) : Prop :=
  ∀ P : Lambda, (∀ F, connectedClass P F → F.card < n) →
    ((∃ F, connectedClass P F ∧ HasProperChart F) → ∀ G, connectedClass P G → HasProperChart G) ∧
    ((∃ F G, connectedClass P F ∧ connectedClass P G ∧ ¬ RotationMates F G) →
      ∃ F, connectedClass P F ∧ HasProperChart F) ∧
    RootedKeyInvariance P

/-- `JointLower n` is the tree's `JointBelow n`. -/
theorem jointLower_iff (n : ℕ) : JointLower n ↔ SkewRibbonPeriod.JointBelow n := Iff.rfl

/-- The hypothesis carried by `OriginalCharts` is `JointLower`. -/
theorem OriginalCharts.jointLower {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) : JointLower n := h.joint

/-- The package is monotone: the hypothesis below `n` gives it below every `m ≤ n`. -/
theorem JointLower.mono {m n : ℕ} (h : m ≤ n) (hn : JointLower n) : JointLower m :=
  SkewRibbonPeriod.JointBelow.mono h hn

end SkewRibbonRecognition
