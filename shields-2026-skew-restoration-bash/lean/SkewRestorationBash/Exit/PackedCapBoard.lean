/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PackedCuts
import SkewRestorationBash.Exit.MultipleCapBoard

/-!
# The top cap of the span-7 child of the packed parent

The span-7 component `packedH_B` of the packed parent is the block of flags `4 … 6` of
`packedHProfile`.  Its top cap (`capBoard`, the numerator of the gap after it) has the rows
`16, 14, 13, 11, 8, 5, 2` and the columns `14, 11, 9, 8, 5, 2, 0`.  Its square cuts near the gap at
grid `3`, whose window is `8` in the cap's coordinates, are at `5, 6` (the preceding band, the left
seed) and `8, 9` (the gap band), and there are none at `11, 12` (the following band): a run of
consecutive bands through the gap with a seed on each side needs the cuts at `11` and `12` of this
same board, which it does not have.  The cap's half-turn has the cuts at `8, 9` and `11, 12` and
none at `5, 6`, so the two readings of the cap supply one seed each, on opposite sides.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem packed_capHyps : CapHyps packedHProfile 4 6 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro j hj h1 h2
    have hx := packedH_xi ⟨j + 1, hj⟩
    have hz := packedH_zeta ⟨j, by omega⟩
    rw [hx, hz]
    interval_cases j <;> simp
  · intro j hj h1 h2
    have hx := packedH_xi ⟨j + 2, hj⟩
    have hz := packedH_zeta ⟨j, by omega⟩
    rw [hx, hz]
    have h3 : j ≤ 5 := by omega
    interval_cases j <;> simp

theorem packedCap_row (i : Fin 7) :
    (capBoard packedHProfile packed_capHyps).row i = ![16, 14, 13, 11, 8, 5, 2] i := by
  change packedHProfile.xi ⟨capRowIndex 4 i.val, _⟩ - packedHProfile.zeta ⟨6, _⟩ = _
  rw [packedH_xi, packedH_zeta]
  fin_cases i <;> simp [capRowIndex]

theorem packedCap_col (i : Fin 7) :
    (capBoard packedHProfile packed_capHyps).col i = ![14, 11, 9, 8, 5, 2, 0] i := by
  change packedHProfile.zeta ⟨i.val, _⟩ - packedHProfile.zeta ⟨6, _⟩ = _
  rw [packedH_zeta, packedH_zeta]
  fin_cases i <;> simp

/-- The cap has square cuts before `5`, `6`, `8` and `9`. -/
theorem packedCap_cut (L : ℕ) (hL : L = 5 ∨ L = 6 ∨ L = 8 ∨ L = 9) :
    ∀ i : Fin 6, ((capBoard packedHProfile packed_capHyps).row i.succ < (L : ℤ) ↔
      (capBoard packedHProfile packed_capHyps).col i.castSucc < (L : ℤ)) := by
  intro i
  rw [packedCap_row, packedCap_col]
  rcases hL with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp

/-- The cap has no square cut before `11` or `12`: the band after the gap has no cut on this
board. -/
theorem packedCap_no_cut (L : ℕ) (hL : L = 11 ∨ L = 12) :
    ¬ ∀ i : Fin 6, ((capBoard packedHProfile packed_capHyps).row i.succ < (L : ℤ) ↔
      (capBoard packedHProfile packed_capHyps).col i.castSucc < (L : ℤ)) := by
  intro h
  rcases hL with rfl | rfl
  · have := h ⟨2, by norm_num⟩
    rw [packedCap_row, packedCap_col] at this
    simp at this
  · have := h ⟨1, by norm_num⟩
    rw [packedCap_row, packedCap_col] at this
    simp at this

end SkewRestorationBash
