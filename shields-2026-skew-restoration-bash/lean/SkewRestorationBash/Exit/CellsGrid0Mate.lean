/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCapRecognition
import SkewRestorationBash.Exit.CellsGrid0Window

/-!
# The grid-`0` windows of the mate and the source agree

The mate and the source have a square cut at `w + 1` (`mate_cut_w1`, `compose_cut_w1`) and their
first `w + 1` coframe coefficients are the gauge of the frame (`ReadNative.gauge`).  Cap recognition
(`window0_eq_of_coefficients`) then identifies the two windows at the grid `0`, in the direction of
the mark and in the half-turned direction.  These are the inputs `hL0` and `hR0` of the same-index
equation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **`hL0` and `hR0` for the frame of a setting.** -/
theorem grid0_windows_of_frame {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hp2 : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hwn : η.width + 1 ≤ n + 1) :
    headWin hHT η.period.toNat η.width 0 = headWin hFT η.period.toNat η.width 0 ∧
      headWin hHrT η.period.toNat η.width 0 = headWin hFrT η.period.toNat η.width 0 := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hL : η.width + 1 ≤ span (η.compose C) := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT
    omega
  have hc := compose_cut_w1 hη.1 hp2 hC
  have hm := mate_cut_w1 hη.1 hp2 hC hH hwhole hL
  exact ⟨window0_eq_of_coefficients hFT hHT hwn hc.1 hm.1 D.N.gauge (D.readF.gauge hFT).1
      (D.readH.gauge hHT).1,
    window0_eq_of_coefficients hFrT hHrT hwn hc.2 hm.2 D.O.gauge (D.readFr.gauge hFrT).1
      (D.readHr.gauge hHrT).1⟩

end SkewRestorationBash
