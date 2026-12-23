/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadRoot
import SkewRestorationBash.OrdinaryNoTailsGauge
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# An occupied head has the coframe product of the zero board

A connected board \(E\) of span \(w\) whose intrinsic monic is that of a connected diagram \(Z\) of
span \(w\) has the same product of its right coframe and the coframe of its rotation, through
degree \(w\).
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity.Coframe
open SkewCoframeRigidity (IsNorm)

section HeadSchur

variable {w : ℕ}
local notation "Low" => markedCapLowerField w

/-- **The coframe product of a head with the monic of the zero board.** -/
theorem tts_head_product_identity (hw : 0 < w) {r : ℕ} {E : BetaDiagram (r + 1)}
    (hE : E.Connected) (hEn : IsNorm E) (hEw : span E = w) {α : Low}
    (hmE : noTailPanelMonic (connectedBetaProfile E hEn hE) = noTailTopEval w (X - C α))
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZw : SkewGluing.span Z = w)
    (hmZ : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Z).2) :
    ∀ k ≤ w, (physicalCoframe E * physicalCoframe E.rotation).coeff k =
      (cellPhysicalCoframe Z * cellPhysicalCoframe (rotate Z)).coeff k := by
  let P := connectedBetaProfile E hEn hE
  let V := P.cells
  have hV : IsConnectedSkew V := P.isConnectedSkew_cells
  have hVspan : SkewGluing.span V = w := by
    rw [← profileBetaDiagram_span]
    rw [placed_profile_beta_eq E hEn hE]
    exact hEw
  have hmV : noTailPanelMonic (cellProfile V).2 = noTailPanelMonic (cellProfile Z).2 := by
    rw [SkewGluing.cellProfile_cells]
    exact hmE.trans hmZ
  intro k hk
  have h := ordinary_no_tail_same_monic_inclusive hV hZ hw hVspan hZw hmV k hk
  have e1 : cellPhysicalCoframe V = physicalCoframe E := by
    unfold cellPhysicalCoframe
    rw [SkewGluing.cellProfile_cells, placed_profile_beta_eq E hEn hE]
  have e2 : cellPhysicalCoframe (rotate V) = physicalCoframe E.rotation := by
    have hr : IsConnectedSkew (rotate V) := isConnectedSkew_rotate hV
    have a1 := cellPhysicalCoframe_translate hr ((r : ℤ), P.xi 0 + r - 1)
    rw [← SkewGluing.Profile.cells_rotate P] at a1
    rw [← a1]
    unfold cellPhysicalCoframe
    rw [SkewGluing.cellProfile_cells, profileBetaDiagram_rotate, placed_profile_beta_eq E hEn hE]
  rw [← e1, ← e2]
  exact h

end HeadSchur

end SkewRestorationBash
