/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.LastCut.Arrays
import SkewCoframeRigidity.LastCut.Components
import SkewCoframeRigidity.LastCut.Core
import SkewCoframeRigidity.LastCut.Diagram
import SkewCoframeRigidity.LastCut.Heights
import SkewCoframeRigidity.LastCut.Cut
import SkewCoframeRigidity.LastCut.Specification
import SkewCoframeRigidity.LastCut.Main
import SkewCoframeRigidity.LastCut.Example

/-!
# The first differing coframe coefficient

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`): the separation of shifted row caps `sc:shifted-cap-separation`
(`RowCap.ShiftedSeparation`), the identity for the first differing coefficient
`sc:last-cut-difference`, and the location of the first nonzero coefficient of `U_B / U_A - 1` at
the last common cut, `sc:last-common-cut` (including `c = b - 1`).

Sorry-free.
-/
