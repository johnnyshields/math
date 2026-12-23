/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords

/-!
# Window flags of a whole diagram as closed words

A position of a window is a row (column) flag of the whole proper board exactly when it is at least
one and the closed word \(X\) (\(Y\)) of the diagram is one there.  Position zero is never a flag.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

variable {n : ℕ}

theorem mem_wholeRows_iff (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (q : ℕ) (hq : q < n + 1) :
    (⟨q, hq⟩ : Fin (n + 1)) ∈ Set.range (wholeProperRows (cellProfile D).2 hN) ↔
      (1 ≤ q ∧ Xw D (q : ℤ) = 1) := by
  by_cases h0q : q = 0
  · subst h0q
    constructor
    · rintro ⟨i, hi⟩
      exact absurd hi (whole_proper_rows_ne_zero _ _ i)
    · intro h; omega
  · exact (proper_row_mem_iff_Xw D hD hN (by omega) (by omega) hq).trans
      ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

theorem mem_wholeCols_iff (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (q : ℕ) (hq : q < n + 1) :
    (⟨q, hq⟩ : Fin (n + 1)) ∈ Set.range (wholeProperCols (cellProfile D).2 hN) ↔
      (1 ≤ q ∧ Yw D (q : ℤ) = 1) := by
  by_cases h0q : q = 0
  · subst h0q
    constructor
    · rintro ⟨i, hi⟩
      exact absurd hi (whole_proper_cols_ne_zero _ _ i)
    · intro h; omega
  · exact (proper_col_mem_iff_Yw D hD hN (by omega) (by omega) hq).trans
      ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- The relative window flags: a window position is a row flag iff the closed word is one there. -/
theorem window_row_mem_iff (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t d : ℕ} (ht : t + d ≤ n + 1)
    (x : Fin d) :
    strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile D).2 hN) ↔
      (1 ≤ t + x.val ∧ Xw D ((t + x.val : ℕ) : ℤ) = 1) :=
  mem_wholeRows_iff D hD hN (t + x.val) (by have := x.isLt; omega)

theorem window_col_mem_iff (D : Diagram) (hD : IsConnectedSkew D)
    (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {t d : ℕ} (ht : t + d ≤ n + 1)
    (x : Fin d) :
    strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile D).2 hN) ↔
      (1 ≤ t + x.val ∧ Yw D ((t + x.val : ℕ) : ℤ) = 1) :=
  mem_wholeCols_iff D hD hN (t + x.val) (by have := x.isLt; omega)

end SkewRestorationBash
