/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadSlotTypes

/-!
# The surviving grid boundaries

With no two consecutive slots occupied, the boundaries `slotIdx u` visit exactly the indices that
are not skipped: an occupied slot `j` skips `2j + 1` and `2j + 2`.
-/

namespace SkewRestorationBash

/-- The boundaries skipped by an occupied slot. -/
def slotSkipped (occ : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ j, occ j ∧ (s = 2 * j + 1 ∨ s = 2 * j + 2)

open scoped Classical in
theorem slotIdx_not_skipped (occ : ℕ → Prop) [DecidablePred occ] (hd : ∀ j, occ j → ¬ occ (j + 1))
    (u : ℕ) : ¬ slotSkipped occ (slotIdx occ u) := by
  induction u with
  | zero =>
    rintro ⟨j, -, h⟩
    simp [slotIdx] at h
  | succ u ih =>
    show ¬ slotSkipped occ (slotNext occ (slotIdx occ u))
    set s := slotIdx occ u with hs
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' s
    · by_cases ho : occ j
      · rw [hj, slotNext_occ occ j ho]
        rintro ⟨j', hj', h | h⟩
        · have : j' = j + 1 := by omega
          subst this
          exact hd j ho hj'
        · omega
      · rw [hj, slotNext_vacant occ j ho]
        rintro ⟨j', hj', h | h⟩
        · have : j' = j := by omega
          subst this
          exact ho hj'
        · omega
    · have hnot : ¬ occ j := fun ho => ih ⟨j, ho, Or.inl hj⟩
      rw [hj, slotNext_odd]
      rintro ⟨j', hj', h | h⟩
      · omega
      · have : j' = j := by omega
        subst this
        exact hnot hj'

open scoped Classical in
theorem slotIdx_reaches (occ : ℕ → Prop) [DecidablePred occ] (hd : ∀ j, occ j → ¬ occ (j + 1))
    (s : ℕ) (hs : ¬ slotSkipped occ s) : ∃ u, slotIdx occ u = s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact ⟨0, rfl⟩
    · obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' s
      · -- s = 2 j, j ≥ 1, so s = 2 (j - 1) + 2
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have hnot : ¬ occ i := fun ho => hs ⟨i, ho, Or.inr (by omega)⟩
        have h1 : ¬ slotSkipped occ (2 * i + 1) := by
          rintro ⟨j', hj', h | h⟩
          · have : j' = i := by omega
            subst this; exact hnot hj'
          · omega
        obtain ⟨u, hu⟩ := ih (2 * i + 1) (by omega) h1
        refine ⟨u + 1, ?_⟩
        show slotNext occ (slotIdx occ u) = s
        rw [hu, slotNext_odd]
        omega
      · -- s = 2 j + 1
        by_cases hocc : j ≥ 1 ∧ occ (j - 1)
        · obtain ⟨hj1, ho⟩ := hocc
          have h1 : ¬ slotSkipped occ (2 * (j - 1)) := by
            rintro ⟨j', hj', h | h⟩
            · omega
            · have : j' + 1 = j - 1 := by omega
              have h2 : occ (j' + 1) := by rw [this]; exact ho
              exact hd j' hj' h2
          obtain ⟨u, hu⟩ := ih (2 * (j - 1)) (by omega) h1
          refine ⟨u + 1, ?_⟩
          show slotNext occ (slotIdx occ u) = s
          rw [hu, slotNext_occ occ (j - 1) ho]
          omega
        · have hnot : ¬ occ j := fun ho => hs ⟨j, ho, Or.inl hj⟩
          have h1 : ¬ slotSkipped occ (2 * j) := by
            rintro ⟨j', hj', h | h⟩
            · omega
            · have : j' = j - 1 := by omega
              subst this
              exact hocc ⟨by omega, hj'⟩
          obtain ⟨u, hu⟩ := ih (2 * j) (by omega) h1
          refine ⟨u + 1, ?_⟩
          show slotNext occ (slotIdx occ u) = s
          rw [hu, slotNext_vacant occ j hnot]
          omega

theorem slotIdx_strictMono (occ : ℕ → Prop) [DecidablePred occ] : StrictMono (slotIdx occ) :=
  strictMono_nat_of_lt_succ fun u => slotNext_gt occ (slotIdx occ u)

open scoped Classical in
/-- Reindex the product over the first `2M + 1` boundaries by the surviving boundaries. -/
theorem prod_slotIdx_eq {K : Type*} [CommMonoid K] (occ : ℕ → Prop) [DecidablePred occ]
    (hd : ∀ j, occ j → ¬ occ (j + 1)) (M : ℕ) (W : ℕ → K) (hW : ∀ s, 2 * M + 1 ≤ s → W s = 1) :
    ∏ u ∈ Finset.range (2 * M + 1), W (slotIdx occ u) =
      ∏ s ∈ (Finset.range (2 * M + 1)).filter (fun s => ¬ slotSkipped occ s), W s := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * M + 1))
    (fun u => slotIdx occ u < 2 * M + 1)]
  have h1 : ∏ u ∈ (Finset.range (2 * M + 1)).filter (fun u => ¬ slotIdx occ u < 2 * M + 1),
      W (slotIdx occ u) = 1 :=
    Finset.prod_eq_one fun u hu => hW _ (by
      have := (Finset.mem_filter.mp hu).2
      omega)
  rw [h1, mul_one]
  have himg : ((Finset.range (2 * M + 1)).filter (fun u => slotIdx occ u < 2 * M + 1)).image
      (slotIdx occ) =
      (Finset.range (2 * M + 1)).filter (fun s => ¬ slotSkipped occ s) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      exact ⟨hu, slotIdx_not_skipped occ hd u⟩
    · rintro ⟨hs, hn⟩
      obtain ⟨u, hu⟩ := slotIdx_reaches occ hd s hn
      have := slotIdx_ge occ u
      exact ⟨u, ⟨by omega, by omega⟩, hu⟩
  rw [← himg, Finset.prod_image fun a _ b _ h => (slotIdx_strictMono occ).injective h]

end SkewRestorationBash
