/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymReflect
import SkewRestorationBash.Exit.LiveMinorCorner

/-!
# Nonnegative prefix height of the minor of a connected board

Deleting the row `s'` (below the top) and the column `0` of a connected beta board leaves flag lists
of nonnegative prefix height.  This is the feasibility of the candidate zero board of a live window.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)

variable {n : ℕ}

/-- **Feasibility of the minor of a connected board.** -/
theorem e11_minor_height_nonneg (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U) (hsw : s' ≤ w) :
    ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) l := by
  classical
  have hpos : ∀ k : ℕ, k < w → 1 ≤ heightU U k := fun k hk =>
    heightU_pos hU (by rw [← hw]; exact_mod_cast hk)
  intro l
  rw [height_erase_erase _ _ hs' (zero_mem_Ypos U)]
  by_cases hl0 : l < 0
  · rw [height_neg U hl0, if_neg (by omega), if_neg (by omega)]
    norm_num
  · by_cases hlw : (w : ℤ) ≤ l
    · rw [height_big U (by omega), if_pos (by omega), if_pos (by omega)]
      norm_num
    · have hlt : l.toNat < w := by omega
      have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by omega)
      have h := hpos l.toNat hlt
      rw [← hl', ← heightU_eq U l.toNat]
      split_ifs <;> omega

end SkewRestorationBash
