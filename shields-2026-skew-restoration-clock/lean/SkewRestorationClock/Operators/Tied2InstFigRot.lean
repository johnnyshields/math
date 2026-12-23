/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstFig

/-!
# The half-turn of the figure profile

The selections and cuts of the proper board of `figureProfile.rotate` (the figure chart half-turned):
columns `{1, 4, 7}`, rows `{2, 5, 7}`, cuts at `3` and `6`.  The window `[0, 2]` has the column `1` and the
row `2`; the window `[3, 5]` has the column `4` and the row `5`: the same local selections.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem figureRot_span : Prof.span figureProfile.rotate = 8 := by decide +kernel

theorem figureRot_natC : natC figureProfile.rotate = {1, 4, 7} := by decide +kernel

theorem figureRot_natR : natR figureProfile.rotate = {2, 5, 7} := by decide +kernel

theorem figureRot_cut3 : IsCut (Prof.properPaddedInverse figureProfile.rotate) 3 :=
  isCut_properPadded figureProfile.rotate (by omega) (by rw [figureRot_span]; omega)
    (by decide +kernel)

theorem figureRot_cut6 : IsCut (Prof.properPaddedInverse figureProfile.rotate) 6 :=
  isCut_properPadded figureProfile.rotate (by omega) (by rw [figureRot_span]; omega)
    (by decide +kernel)

end SkewRestorationClock.Operators
