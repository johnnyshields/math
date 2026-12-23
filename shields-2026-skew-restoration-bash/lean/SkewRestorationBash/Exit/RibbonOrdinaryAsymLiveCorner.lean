/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerProps
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# The top corner of a window with the live words

A window whose words are those of a connected diagram \(U\) of span \(w\) has top corner
\(-\mu_U^{-1}\), where \(\mu_U\) is the intrinsic monic of \(U\); it depends on \(U\) only through
its profile, and is nonzero.  What remains for a general window is that an occupied corner forces
the live words.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonRecognition.Comparison (kappa_ne_zero)
open SkewCoframeRigidity.Coframe (CohField)

/-- The intrinsic monic of a connected profile is nonzero. -/
theorem noTailPanelMonic_ne_zero {r : ℕ} (P : Profile r) : noTailPanelMonic P ≠ 0 := by
  unfold noTailPanelMonic
  have hinj := ordinary_native_complete_eval_injective
  exact div_ne_zero ((map_ne_zero_iff completeIntoCohField hinj).mpr
    (barekatIrreducibility _ P).ne_zero)
    ((map_ne_zero_iff completeIntoCohField hinj).mpr (kappa_ne_zero P))

/-- A window with the live words has the exact corner value, and the corner is occupied. -/
theorem live_window_corner {n a w : ℕ} (D : NoTailRead n) (hD : IsConnectedSkew D.diagram)
    (ha : 0 < a) (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k) :
    D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) =
        -(noTailPanelMonic (cellProfile U).2)⁻¹ ∧
      D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) ≠ 0 := by
  have hv := ordinary_no_tail_actual_panel_monic D hD ha h c₀ c₁ hU hspan hword
  refine ⟨hv, ?_⟩
  rw [hv]
  exact neg_ne_zero.mpr (inv_ne_zero (noTailPanelMonic_ne_zero _))

/-- An occupied top corner forces the window to carry the words of `U`. -/
def OccupiedCornerIsPlain {n : ℕ} (D : NoTailRead n) (p w k : ℕ) (U : Diagram) : Prop :=
  oneTailBand D p w k 0 (Fin.last w) ≠ 0 →
    ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw U c ∧
      Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw U c

end SkewRestorationBash
