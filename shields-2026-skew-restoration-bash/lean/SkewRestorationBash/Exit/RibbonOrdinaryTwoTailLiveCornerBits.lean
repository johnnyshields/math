/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector

/-!
# The live-pole corner bit

The corner bit of a band is true when its corner is the live pole of the mark.  With a nonspanning
zero board the other corner is zero, so this is the old `cornerBit`; with a spanning zero board the
other corner is the pole of that board, which is a different value.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The canonical live root of a mark: the root of the monic quotient of its profile, or `0`. -/
noncomputable def ttAlpha (W : Diagram) (w : ℕ) : markedCapLowerField w :=
  open Classical in
  if h : (cellProfile W).2.xi 0 = (w : ℤ) then
    liveSchurRoot (livePhysicalLowerLetters w) (noTailPanelRows (cellProfile W).2 h)
      (noTailPanelCols (cellProfile W).2 h) (noTailProperLower (cellProfile W).2 h)⁻¹
  else 0

/-- The corner of the band of a reading at the pin `k` is the live pole of the mark `W`. -/
noncomputable def ttCornerBit {N : ℕ} (W : Diagram) (D : NoTailRead N) (p w k : ℕ) : Bool :=
  open Classical in decide (oneTailBand D p w k 0 (Fin.last w) =
    -(noTailTopEval w (X - C (ttAlpha W w)))⁻¹)

/-- The live-pole corner bits of the two readings of a diagram. -/
noncomputable def ttReadingCornerBits {N : ℕ} (W : Diagram) (read : Bool → NoTailRead N)
    (p w : ℕ) : Bool → ℕ → Bool :=
  fun σ k => ttCornerBit W (read σ) p w k

/-- The source's live-pole corner bits are its coarse-step bits. -/
def TTSourceCornerBitsAreLive (W : Diagram) (F : Diagram) (D : Diagram)
    (hF : IsConnectedSkew F) {N : ℕ} (hNF : span F = N + 1) (p w M : ℕ) : Prop :=
  ∀ σ k, 0 < k → k < M →
    ttReadingCornerBits W (oneTailOriginalRead F hF hNF) p w σ k = sourceBits D σ k

/-- The canonical root has the monic quotient of a connected mark of span `w`. -/
theorem ttAlpha_spec {W : Diagram} (hW : IsConnectedSkew W) {w : ℕ} (hw : 0 < w)
    (hspan : span W = w) :
    noTailTopEval w (X - C (ttAlpha W w)) = noTailPanelMonic (cellProfile W).2 := by
  have ht : (cellProfile W).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hW, hspan]
  unfold ttAlpha
  rw [dif_pos ht]
  exact (ordinary_no_tail_intrinsic_anchor (cellProfile W).2 ht hw).2

end SkewRestorationBash
