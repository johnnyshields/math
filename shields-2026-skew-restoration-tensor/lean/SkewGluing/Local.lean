/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewGluing/Local.lean (coherent two-slot recognition dependency)
import SkewGluing.Local.Statements
import SkewGluing.Local.Windows
import SkewGluing.Local.Injective
import SkewGluing.Local.Profile
import SkewGluing.Local.Final

/-!
# Local common-factor gluing: the geometry of a legal mark

Formalizes `shields-2026-skew-gluing.tex`, «Local common-factor gluing» (`sec:gluing`),
«Diagonal geometry» (`lem:gluing-local`, `eq:gluing-profile`, `eq:gluing-mixed-profile`, and the
fixed-chart injectivity paragraph).

The headline statements are:

* `MarkedInner.IsLegal.gluing_local_one`, `MarkedInner.IsLegal.gluing_local_two`
  (`lem:gluing-local` (1), (2)), for legal marks with a nonempty copy;
* `MarkedInner.IsLegal.isConnectedSkew_compose`, `MarkedInner.IsLegal.compose_first_window`,
  `MarkedInner.IsLegal.compose_last_window`, `MarkedInner.origin_ends_mixed`,
  `MarkedInner.IsLegalNonempty.windows_determine`, `span_compose` (`lem:gluing-local` (3));
* `profM`, `profS`, `MarkedInner.IsLegalNonempty.mixed_profile` (`eq:gluing-profile`,
  `eq:gluing-mixed-profile`);
* `MarkedInner.IsLegal.injective_compose` (fixed-chart injectivity).

The coding of the boundary words, `lem:gluing-coding`, is in `SkewGluing.Coding`.

Sorry-free.
-/

namespace SkewGluing

open MarkedInner

/-! ### Checked examples -/

end SkewGluing
