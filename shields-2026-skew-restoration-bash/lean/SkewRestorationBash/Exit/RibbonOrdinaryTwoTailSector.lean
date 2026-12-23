/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCase

/-!
# The nonspanning-zero sector of an ordinary two-tail mark

The sector in which both tails are present and the native zero board
\(Z=(X_W\setminus\{s\},Y_W\setminus\{t\})\) of the mark does not span.  The two-tail copies of
the one-tail chain take this bundle in place of the vanishing upper phase.
-/

namespace SkewRestorationBash

open SkewGluing

/-- Lower tail present (\(s<w\)), upper tail present (\(0<t\)), native zero board nonspanning. -/
def TwoTailSector (ω : MarkedInner) (s t : ℤ) : Prop :=
  s < ω.widthZ ∧ 0 < t ∧ ¬ OrdinaryZeroSpans ω.W s t

end SkewRestorationBash
