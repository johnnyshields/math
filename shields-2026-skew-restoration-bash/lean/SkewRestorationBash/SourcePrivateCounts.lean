/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SourceStartLists
import SkewRestorationBash.WindowCounts
import SkewRestorationBash.MixedPrivateBirth

/-!
# The private placed counts of the two readings of a source agree

If the start lists of the two readings of a source `F` have the window data of
`SourceStartLists`, the first private windows reflect into each other, so they have the same
length, and by `starts_window_card_eq_privatePlaced` the private placed counts of the two readings
in `[w + 1, p - 1 - B]` are equal.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The private placed counts of `F` and `rotate F` agree.** -/
theorem private_counts_rotate_eq_of_lists {N p w : ℕ} {F : Diagram} (hF : IsConnectedSkew F)
    (hNF : span F = N + 1) {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hL : SourceStartLists (p : ℤ) (w : ℤ) (CornerGluing.span P : ℤ)
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2))
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2)))
    (cpF : HasPhysicalSquareCutBefore F p) (cpR : HasPhysicalSquareCutBefore (rotate F) p) :
    privatePlacedCount (oneTailOriginalRead F hF hNF true) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) =
      privatePlacedCount (oneTailOriginalRead F hF hNF false) (CornerGluing.cellSchur P hP.1)
        (w + 1) (p - 1 - CornerGluing.span P) := by
  have hFr : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  have hM := starts_window_card_eq_privatePlaced (hD := hP) (oneTailOriginalRead F hF hNF true)
    hFr (a := w + 1) (L := p) (by omega) cpR
  have hP' := starts_window_card_eq_privatePlaced (hD := hP) (oneTailOriginalRead F hF hNF false)
    hF (a := w + 1) (L := p) (by omega) cpF
  have hlen := congrArg List.length hL.priv
  rw [mixed_birth_reflect_length] at hlen
  rw [← hM, ← hP']
  push_cast
  exact hlen.symm

end SkewRestorationBash
