/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadProduct

/-!
# The head has the monic of the mark

A window with the words of a head `V` has its occupied corner equal to `-1/χ_V`.  If the corner
is also `-1/χ_W`, the monics of `V` and `W` agree.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The monic of a window head equals that of the mark, from the two corner values. -/
theorem monic_eq_of_corner {n a w : ℕ} (D : NoTailRead n) (hD : IsConnectedSkew D.diagram)
    (ha : 0 < a) (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {V Wd : Diagram} (hV : IsConnectedSkew V) (hspan : span V = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw V k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw V k)
    (hcorner : D.Q (strideWindow h 0) (strideWindow h (Fin.last w)) =
      -(noTailPanelMonic (cellProfile Wd).2)⁻¹) :
    noTailPanelMonic (cellProfile V).2 = noTailPanelMonic (cellProfile Wd).2 := by
  have h1 := (live_window_corner D hD ha h c₀ c₁ hV hspan hword).1
  rw [hcorner] at h1
  exact inv_injective (neg_injective h1).symm

end SkewRestorationBash
