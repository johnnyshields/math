/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2B20Final
import SkewRestorationClock.Compensation.Comp2PairingGen

/-!
# A witness for the hypotheses of the initial inclusions at the `N = 20b` pair

`b20_incl_witness` instantiates `b20_incl_final` with the index pairings of the proper selections
(`castBoard_pairing`, `indexPairing_mono`, `indexPairing_weak`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

/-- **Non-vacuity of `b20_incl_final`**: its hypotheses are met by the proper selections with their
index pairings, so the initial inclusions hold for a genuine selection of the transported board. -/
theorem b20_incl_witness :
    ∃ CH IH : Finset (Fin (Prof.span b20Partner + 1)),
      Incl 2 3 b20_hw0 b20_hws CH IH ∧
        Incl 2 3 b20_hw0 b20_hws (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CH, IH, hH, e, he, hweak⟩ := castBoard_pairing b20Mate b20Mate_span_eq
  exact ⟨CH, IH, b20_incl_final b20Mate_span_eq hH he hweak (indexPairing_mono b20Partner)
    (indexPairing_weak b20Partner)⟩

end SkewRestorationClock.Cell
