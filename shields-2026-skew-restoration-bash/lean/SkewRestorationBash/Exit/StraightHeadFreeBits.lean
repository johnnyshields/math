/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsOccBits
import SkewRestorationBash.Exit.StraightHeadFreeHeads
import SkewRestorationBash.Exit.StraightHeadRowsUnits

/-!
# Free grids of the source are the grids with equal coarse bits

A grid `1 ≤ j < M` of `η.compose C` carries a free head exactly when neither this slot nor the
previous one is occupied, and by the cell bit pattern that happens exactly when the two coarse bits
of `C` at `j` agree.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

theorem free_grid_iff_bits {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) {j : ℕ} (hj : 1 ≤ j) (hjM : j < span C) :
    (¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
        (j * η.period.toNat + (η.period.toNat + η.width)) ∧
      ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
        ((j - 1) * η.period.toNat + (η.period.toNat + η.width))) ↔
      ((coarseX C j = 1 ∧ coarseY C j = 1) ∨ (coarseX C j = 0 ∧ coarseY C j = 0)) := by
  classical
  have hcells : ∀ Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), Y.card = 1 :=
    (hasDiscreteInterior_iff_singleton_components C).mp hd
  have hpat := cellBitPattern_of_single_cells hC hcells
  have hsp : CornerGluing.span C = span C := rfl
  have hO : PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
      (j * η.period.toNat + (η.period.toNat + η.width)) ↔ (coarseX C j = 0 ∧ coarseY C j = 1) :=
    occ_iff_bits hη hq hC hC₂ hd hne hj hjM
  have hO' : PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
      ((j - 1) * η.period.toNat + (η.period.toNat + η.width)) ↔
      (1 ≤ j - 1 ∧ coarseX C (j - 1) = 0 ∧ coarseY C (j - 1) = 1) := by
    rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
    · rw [h0]
      constructor
      · intro h
        exfalso
        have := cellsStart_zero (η.compose C) η.period.toNat (η.period.toNat + η.width)
        rw [cellsStartIndicator_eq_ite] at this
        simp only [zero_mul, zero_add] at this
        rw [if_pos (by simpa using h)] at this
        omega
      · rintro ⟨h, -⟩
        omega
    · rw [occ_iff_bits hη hq hC hC₂ hd hne h0 (by omega)]
      constructor
      · intro h; exact ⟨h0, h⟩
      · intro h; exact h.2
  rw [hO, hO']
  have p1 := hpat.2 j hj (by omega)
  have hb := hpat.1 j hj (by omega)
  by_cases hj1 : j = 1
  · subst hj1
    simp only [Nat.sub_self, show ¬ (1 ≤ 0) from by omega, false_and, not_false_eq_true, and_true]
    omega
  · have hj2 : 1 ≤ j - 1 := by omega
    have p0 := hpat.2 (j - 1) hj2 (by omega)
    have hb0 := hpat.1 (j - 1) hj2 (by omega)
    have hjj : j - 1 + 1 = j := by omega
    rw [hjj] at p0
    simp only [hj2, true_and]
    omega

end SkewRestorationBash
