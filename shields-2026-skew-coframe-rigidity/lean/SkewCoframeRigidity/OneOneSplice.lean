/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.OneOneSplice.Cap
import SkewCoframeRigidity.OneOneSplice.ProductFormula
import SkewCoframeRigidity.OneOneSplice.Observations
import SkewCoframeRigidity.OneOneSplice.ZeroRange
import SkewCoframeRigidity.OneOneSplice.Transfer
import SkewCoframeRigidity.OneOneSplice.Prefix
import SkewCoframeRigidity.OneOneSplice.Step
import SkewCoframeRigidity.OneOneSplice.Cofactor
import SkewCoframeRigidity.OneOneSplice.PrefixSolve
import SkewCoframeRigidity.OneOneSplice.Derivative
import SkewCoframeRigidity.OneOneSplice.Translate
import SkewCoframeRigidity.OneOneSplice.TwoCap
import SkewCoframeRigidity.OneOneSplice.Example

/-!
# Two caps at a literal `11`-splice

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-splice`, `sc:11-observation`, `sc:11-product`, `sc:11-two-cap`).  A literal right
`11`-cap `K` at the span `a` of a connected normalized `B` has flags `X_K ⊆ (a, e]`,
`Y_K ⊆ [a, ∞)` and a nonsingular matrix `T_K`; the splice `K ⋆ B` (`Cap`) is an actual connected
normalized diagram, and its function is the signed coframe coefficient
`(-1)^{n+k} det T_B det T_K [z^e] H W_K U_B` (`ProductFormula`).  For two caps with
different terminals, equal functions of the two splices of `B` and `B'` force `B = B'`
(`TwoCap`; the connectedness, normalization, row count and proper determinant of `B'` are
consequences): the zero range of the difference of the right
coframes (`ZeroRange`), the combined prefix cap and the derivative of the second observation
(`Prefix`, `Step`), and the fixed-cap theorem `sc:fixed-cap` on the next strict block.
`Transfer` runs the descent on the diagram `K ⋆ B`, and `Cofactor`, `Derivative` and `PrefixSolve` state the numerator flags, the normalized cofactor and the prefix
solve, `Translate` removes normalization of `B`, and `Example` holds concrete instances,
including a pair showing one cap is not enough.
-/
