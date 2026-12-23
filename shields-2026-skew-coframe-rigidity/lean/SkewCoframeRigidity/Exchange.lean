/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Exchange.Defs
import SkewCoframeRigidity.Exchange.Cofactor
import SkewCoframeRigidity.Exchange.Basic
import SkewCoframeRigidity.Exchange.Jacobi
import SkewCoframeRigidity.Exchange.Inclusive
import SkewCoframeRigidity.Exchange.Natural
import SkewCoframeRigidity.Exchange.Scaling
import SkewCoframeRigidity.Exchange.Shift
import SkewCoframeRigidity.Exchange.BetaAction
import SkewCoframeRigidity.Exchange.Commutant
import SkewCoframeRigidity.Exchange.Flags
import SkewCoframeRigidity.Exchange.Minors.Spec
import SkewCoframeRigidity.Exchange.Minors.Homogeneous
import SkewCoframeRigidity.Exchange.Minors.Irreducible
import SkewCoframeRigidity.Exchange.Minors.Kernel
import SkewCoframeRigidity.Exchange.Minors.Field
import SkewCoframeRigidity.Exchange.Minors.Vector
import SkewCoframeRigidity.Exchange.Minors.FPoint
import SkewCoframeRigidity.Exchange.Minors.Conclusion
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.Exchange.Sigma
import SkewCoframeRigidity.Exchange.Distinct
import SkewCoframeRigidity.Exchange.Witness
import SkewCoframeRigidity.Exchange.Support
import SkewCoframeRigidity.Exchange.TopGap
import SkewCoframeRigidity.Exchange.Constants

/-!
# Periodic refinements of coframe exchange: the exchange spine and the finite commutant

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): the comparison of two connected normalized diagrams with the same
Schur function at a point of the graph `s = 0` (`Setting`, `Point`), the exchange cofactor
`eq:exchange-cofactor` (`exchange_cofactor`), the inclusive exchange `eq:inclusive-exchange`
(`inclusive_exchange`), and the finite causal commutant `thm:finite-exchange`
(`finite_exchange_minors`, `finite_exchange_commutant`, `finite_exchange`).  The generic causal
minor is shown irreducible, and its zero set carries a generic point of the graph; the Toeplitz
specialization to the function field `E = ℚ(h₁, …, h_{M-1})` transports the algebraic independence
of the native coordinates (`sc:atlas`).
-/
