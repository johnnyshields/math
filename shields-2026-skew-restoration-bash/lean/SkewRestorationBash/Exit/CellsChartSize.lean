/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsData

/-!
# The size of a pure-cell chart setting

A nonempty interior puts a cell strictly between the extreme contents, so the outer has span at
least three, and the first grid's full cell with the position after it fits in the mate.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- An outer with a nonempty interior has span at least three. -/
theorem three_le_span_of_interior {D : Diagram} (hD : IsConnectedSkew D)
    (hne : (SkewRibbonPeriod.interior D).Nonempty) : 3 ≤ span D := by
  obtain ⟨x, hx⟩ := hne
  have h : SkewGluing.minContent D < SkewGluing.content x ∧
      SkewGluing.content x < SkewGluing.maxContent D :=
    CornerGluing.interior_content_strict hD hx
  have hs := span_eq_of_isConnectedSkew hD
  omega

/-- The first grid's full cell, with the position after it, fits in the mate. -/
theorem chart_first_cell_fits {n : ℕ} (hJ : SkewAreaInduction.JointPackage n) {F H : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n + 1)
    (hk : hasInteriorTopology χ.D .cells) :
    χ.ω.period.toNat + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ span H := by
  obtain ⟨-, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  have hD := hχ.1.1
  have h3 := three_le_span_of_interior hD hk.1
  have hpz : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg (by omega)
  have : ((χ.ω.period.toNat + ((χ.ω.period.toNat + χ.ω.width) + 1) : ℕ) : ℤ) ≤ span H := by
    rw [hN]
    have h3' : (3 : ℤ) ≤ span χ.D := by exact_mod_cast h3
    change _ ≤ (span χ.D : ℤ) * χ.ω.period + (χ.ω.width : ℤ)
    push_cast
    rw [hpz]
    nlinarith
  exact_mod_cast this

end SkewRestorationBash
