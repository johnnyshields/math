/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.NativeSlotsAudit
import SkewRestorationClock.Strip.WordsPairP4M6Setting
import SkewRestorationClock.Strip.WordsPairP4W2Setting
import SkewRestorationClock.Strip.WordsPairP4W2M6
import SkewRestorationClock.Strip.WordsPairP3Setting
import SkewRestorationClock.Cell.PairP4W1

/-!
# Varying residues of the held mates

Formalizes `shields-2026-skew-restoration-clock.tex`, `thm:pitch` (exactly two labeled residues of
the closed words of every Schur mate vary modulo `p`).

By computation (`decide +kernel` on the cells of the profile): the number of varying labeled
residues modulo the pitch is `2` for the mate and the source of each held pair, and it is not `2`
modulo the other pitches tried (negative controls).  `nativeSlots_*` give `NativeSlots p w H` at
these diagrams.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Cell
  SkewRestorationClock.Strip SkewRestorationClock.Operators SkewRestorationClock.Grid

set_option maxRecDepth 100000

theorem varies_b20Mate : (diagramVariesSet b20Mate.cells 3).card = 2 := by decide +kernel
theorem varies_b20Partner : (diagramVariesSet b20Partner.cells 3).card = 2 := by decide +kernel
theorem varies_pairMate : (diagramVariesSet pairMate.cells 3).card = 2 := by decide +kernel
theorem varies_pairSrc : (diagramVariesSet pairSrc.cells 3).card = 2 := by decide +kernel
theorem varies_thinParent : (diagramVariesSet thinParentProfile.cells 4).card = 2 := by
  decide +kernel
theorem varies_p4Mate : (diagramVariesSet p4Mate.cells 4).card = 2 := by decide +kernel
theorem varies_p4Src : (diagramVariesSet p4Src.cells 4).card = 2 := by decide +kernel
theorem varies_q4Mate : (diagramVariesSet q4Mate.cells 4).card = 2 := by decide +kernel
theorem varies_q4Src : (diagramVariesSet q4Src.cells 4).card = 2 := by decide +kernel
theorem varies_n6Mate : (diagramVariesSet n6Mate.cells 4).card = 2 := by decide +kernel
theorem varies_n6Src : (diagramVariesSet n6Src.cells 4).card = 2 := by decide +kernel
theorem varies_m6Mate : (diagramVariesSet m6Mate.cells 4).card = 2 := by decide +kernel
theorem varies_m6Src : (diagramVariesSet m6Src.cells 4).card = 2 := by decide +kernel
theorem varies_p3Mate : (diagramVariesSet p3Mate.cells 3).card = 2 := by decide +kernel
theorem varies_p3Src : (diagramVariesSet p3Src.cells 3).card = 2 := by decide +kernel

/-- Negative controls: the same diagrams at other moduli have more varying residues. -/
theorem varies_ne_b20Mate_2 : (diagramVariesSet b20Mate.cells 2).card ≠ 2 := by decide +kernel
theorem varies_ne_b20Mate_4 : (diagramVariesSet b20Mate.cells 4).card ≠ 2 := by decide +kernel
theorem varies_ne_thinParent_3 : (diagramVariesSet thinParentProfile.cells 3).card ≠ 2 := by
  decide +kernel

theorem nativeSlots_b20Mate : NativeSlots 3 2 b20Mate.cells :=
  nativeSlots_of_card_le_two varies_b20Mate.le
theorem nativeSlots_thinParent : NativeSlots 4 1 thinParentProfile.cells :=
  nativeSlots_of_card_le_two varies_thinParent.le

end SkewRestorationClock.Ribbon
