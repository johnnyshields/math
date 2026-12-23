/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Exit/MixedCapFlagCount.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Card

/-!
# The flag count of the two mixed caps of a live head

The deficient cap of a live head has rank `r` and the opposite cap rank `r + 1`, so the paired rank
is `2r + 1` while the connected head has `r + 1` rows (closing row included) and `r` proper columns.
Given the two flag inclusions of a cap at the pole of its head (every proper column of the head is a
column of the cap, every row of the cap is a row of the head) and the square cap, the count decides
which cap is which: one cap has exactly the proper columns and all the head rows but one, the other
has all the head rows and exactly one inserted column.

Sorry-free.
-/

namespace SkewRestorationClock

variable {α : Type*} [DecidableEq α]

/-- **The flag count of the two mixed caps.**  `cols σ`, `rows σ` are the flags of the cap of the
reading `σ`, `colS σ` the `r` proper columns and `rowFull σ` the `r + 1` rows of its head. -/
theorem mixed_cap_flag_count {r : ℕ} (colS rowFull cols rows : Bool → Finset α)
    (hcolS : ∀ σ, (colS σ).card = r) (hfull : ∀ σ, (rowFull σ).card = r + 1)
    (hcols : ∀ σ, colS σ ⊆ cols σ) (hrows : ∀ σ, rows σ ⊆ rowFull σ)
    (hsq : ∀ σ, (rows σ).card = (cols σ).card)
    (htotal : (cols false).card + (cols true).card = 2 * r + 1) :
    ∃ τ : Bool,
      (cols τ = colS τ ∧ ∃ s ∈ rowFull τ, s ∉ rows τ ∧ rows τ = (rowFull τ).erase s) ∧
      (∃ u, u ∉ colS (!τ) ∧ cols (!τ) = insert u (colS (!τ)) ∧ rows (!τ) = rowFull (!τ)) := by
  have hlo : ∀ σ, r ≤ (cols σ).card := fun σ => by
    rw [← hcolS σ]; exact Finset.card_le_card (hcols σ)
  have hhi : ∀ σ, (cols σ).card ≤ r + 1 := fun σ => by
    rw [← hsq σ, ← hfull σ]; exact Finset.card_le_card (hrows σ)
  -- the smaller cap
  have key : ∀ τ : Bool, (cols τ).card = r → (cols (!τ)).card = r + 1 →
      (cols τ = colS τ ∧ ∃ s ∈ rowFull τ, s ∉ rows τ ∧ rows τ = (rowFull τ).erase s) ∧
      (∃ u, u ∉ colS (!τ) ∧ cols (!τ) = insert u (colS (!τ)) ∧ rows (!τ) = rowFull (!τ)) := by
    intro τ h1 h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · symm
      exact Finset.eq_of_subset_of_card_le (hcols τ) (by rw [h1, hcolS τ])
    · have hr : (rows τ).card = r := (hsq τ).trans h1
      have hne : (rows τ) ≠ rowFull τ := fun h => by
        have := hfull τ; rw [← h, hr] at this; omega
      obtain ⟨s, hs, hns⟩ : ∃ s ∈ rowFull τ, s ∉ rows τ := by
        by_contra hcon
        push Not at hcon
        exact hne (Finset.Subset.antisymm (hrows τ) hcon)
      refine ⟨s, hs, hns, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · intro k hk
        exact Finset.mem_erase.mpr ⟨fun e => hns (e ▸ hk), hrows τ hk⟩
      · rw [Finset.card_erase_of_mem hs, hfull τ, hr]; omega
    · have hr : (rows (!τ)).card = r + 1 := (hsq (!τ)).trans h2
      have hrows' : rows (!τ) = rowFull (!τ) :=
        Finset.eq_of_subset_of_card_le (hrows (!τ)) (by rw [hr, hfull (!τ)])
      have hsub := hcols (!τ)
      have hcard : (cols (!τ) \ colS (!τ)).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, h2, hcolS (!τ)]; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
      have hmem : u ∈ cols (!τ) \ colS (!τ) := by rw [hu]; exact Finset.mem_singleton_self u
      refine ⟨u, (Finset.mem_sdiff.mp hmem).2, ?_, hrows'⟩
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        by_cases hkS : k ∈ colS (!τ)
        · exact Finset.mem_insert_of_mem hkS
        · have : k ∈ cols (!τ) \ colS (!τ) := Finset.mem_sdiff.mpr ⟨hk, hkS⟩
          rw [hu] at this
          exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
      · rw [h2, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hmem).2, hcolS (!τ)]
  have hf := hlo false
  have ht := hlo true
  have hf' := hhi false
  have ht' := hhi true
  by_cases h : (cols false).card = r
  · exact ⟨false, key false h (by simp only [Bool.not_false]; omega)⟩
  · have h2 : (cols true).card = r := by omega
    exact ⟨true, key true h2 (by simp only [Bool.not_true]; omega)⟩

end SkewRestorationClock
