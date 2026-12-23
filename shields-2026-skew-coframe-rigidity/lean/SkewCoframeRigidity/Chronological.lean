/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Hop
import SkewCoframeRigidity.Chronological.Colored
import SkewCoframeRigidity.Chronological.Laplace
import SkewCoframeRigidity.Chronological.Shear
import SkewCoframeRigidity.Chronological.Forward
import SkewCoframeRigidity.Chronological.Lie
import SkewCoframeRigidity.Chronological.Paths
import SkewCoframeRigidity.Chronological.Blocks
import SkewCoframeRigidity.Chronological.Sign
import SkewCoframeRigidity.Chronological.Converse
import SkewCoframeRigidity.Chronological.Bridge
import SkewCoframeRigidity.Chronological.PeriodicAlphabet
import SkewCoframeRigidity.Chronological.Example
import SkewCoframeRigidity.Chronological.Main

/-!
# Chronological departure colors

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): in the particle model of the parity-word criterion, coloring each
hop by its departure slot modulo `2d` gives equal colored word counts for the two diagrams of a
comparison exactly when `d` divides `g = gcd Σ`.  The headline statement is
`SkewCoframeRigidity.Chronological.chronological_periods` in `Chronological.Main`.
-/
