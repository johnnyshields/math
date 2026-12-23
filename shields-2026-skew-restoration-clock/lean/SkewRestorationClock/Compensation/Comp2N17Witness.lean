/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2N17Final
import SkewRestorationClock.Compensation.Comp2PairingGen

/-!
# A witness for the hypotheses of the initial inclusions at the `N = 17` pair

`n17_incl_witness` instantiates `n17_incl_final` with the index pairings of the proper selections
(`castBoard_pairing`, `indexPairing_mono`, `indexPairing_weak`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

/-- **Non-vacuity of `n17_incl_final`**: its hypotheses are met by the proper selections with
their index pairings. -/
theorem n17_incl_witness :
    ∃ CH IH : Finset (Fin (Prof.span n17Mate + 1)),
      Incl 2 3 n17_hw0 n17_hws CH IH ∧
        Incl 2 3 n17_hw0 n17_hws (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CH, IH, hH, e, he, hweak⟩ := castBoard_pairing n17Partner n17Partner_span_eq
  exact ⟨CH, IH, n17_incl_final n17Partner_span_eq hH he hweak (indexPairing_mono n17Mate)
    (indexPairing_weak n17Mate)⟩

end SkewRestorationClock.Cell
