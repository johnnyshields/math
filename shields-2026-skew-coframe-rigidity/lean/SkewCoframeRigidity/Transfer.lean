/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Transfer.Algebra
import SkewCoframeRigidity.Transfer.Cuts
import SkewCoframeRigidity.Transfer.Factor
import SkewCoframeRigidity.Transfer.Outer
import SkewCoframeRigidity.Transfer.Proposition
import SkewCoframeRigidity.Transfer.Generic
import SkewCoframeRigidity.Transfer.WholeTransfer
import SkewCoframeRigidity.Transfer.Foil

/-!
# The whole terminal transfer

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The whole terminal transfer»
(`sec:periodic-exchange`, `sc:middle-transfer`, `sc:whole-terminal-transfer`,
`sc:middle-transfer-foil`).  Re-exports the modules of the transfer: the three-block solve
(`Algebra`), the height-one cuts and flag intervals (`Cuts`), the signed-corner factorization
(`Factor`), the coincidence of the outside blocks (`Outer`), the transfer over a field of letters
(`Proposition`), generic letters (`Generic`, `WholeTransfer`) and the foil (`Foil`).
-/
