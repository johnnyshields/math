/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleSetting
import SkewRestorationBash.Exit.SingleBand

/-!
# Balance and height of the boards of the band spectrum

Every board of the spectrum of a baseline `(I, C)` with `I, C ⊆ [1, p-1]` and `|I| = |C|` has equal
numbers of rows and columns and nonnegative height at every seat of the period.
-/

namespace SkewRestorationBash

open PeriodBand

/-- Every board of the spectrum has equal numbers of rows and columns. -/
theorem bandSpectrum_card {p : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.Icc 1 (p - 1))
    (hC : C ⊆ Finset.Icc 1 (p - 1)) (hcard : I.card = C.card) {b : Finset ℕ × Finset ℕ}
    (hb : b ∈ bandSpectrum p I C) : b.2.card = b.1.card := by
  have h0C : 0 ∉ C := fun h => by have := Finset.mem_Icc.mp (hC h); omega
  rcases hb with (hb | ⟨q, hq, rfl⟩) | ⟨q, hq, hqI, rfl⟩
  · rw [Set.mem_singleton_iff] at hb; subst hb; exact hcard.symm
  · have h0 : 0 ∉ C.erase q := fun h => h0C (Finset.mem_of_mem_erase h)
    simp only [Finset.card_insert_of_notMem h0, Finset.card_erase_of_mem hq]
    have : 0 < C.card := Finset.card_pos.mpr ⟨q, hq⟩
    omega
  · simp only [Finset.card_insert_of_notMem hqI, Finset.card_insert_of_notMem h0C]
    omega

/-- Every board of the spectrum has nonnegative height at every seat of the period. -/
theorem bandSpectrum_height {p : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.Icc 1 (p - 1))
    (hC : C ⊆ Finset.Icc 1 (p - 1)) (hcard : I.card = C.card)
    (hbase : ∀ x < p, 0 ≤ height I C x) (hp : 0 < p) {b : Finset ℕ × Finset ℕ}
    (hb : b ∈ bandSpectrum p I C) : ∀ x < p, 0 ≤ height b.1 b.2 x := by
  obtain ⟨_, _, h2, h3⟩ := band_table_admissible hI hC hcard hbase hp
  rcases hb with (hb | ⟨q, hq, rfl⟩) | ⟨q, hq, hqI, rfl⟩
  · rw [Set.mem_singleton_iff] at hb; subst hb; exact hbase
  · exact (h2 q hq).1
  · exact (h3 q hq hqI).1

end SkewRestorationBash
