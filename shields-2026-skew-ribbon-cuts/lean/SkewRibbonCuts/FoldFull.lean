/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.FoldCore
import SkewRibbonCuts.FoldCount

/-!
# `lem:fold`

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:fold` (`sec:sampling`).

`foldRelation` is the counting step (`eq:fold`, `SkewRibbonCuts.FoldCount`), `foldCore` the
successive-switch gcd reduction (`SkewRibbonCuts.FoldCore`); `foldStatement_of_parts` assembles them.
Sorry-free.
-/

namespace SkewRibbonCuts

/-- `lem:fold`: for ribbons with equal two-part counts, `G' ∉ {F, F*}` agreeing with `F` at the
first asymmetric step `p`, and equal counts of the triples with exactly one switched length, there are
a divisor `d ≥ 2p + 1` of `gcd(N, S)` and an odd word `γ` of least period `d` with `F_i = G'_i` and
`F_i - F_{N-i} = γ_{i mod d}` off the `d`-grid. -/
theorem fold_statement : FoldStatement := foldStatement_of_parts foldRelation foldCore

end SkewRibbonCuts
