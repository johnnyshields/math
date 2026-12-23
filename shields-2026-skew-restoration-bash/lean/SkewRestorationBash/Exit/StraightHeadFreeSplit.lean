/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadFreeHeads
import SkewRestorationBash.Exit.StraightHeadWindowProduct

/-!
# Splitting off the two end heads from the free-head grids
-/

namespace SkewRestorationBash

theorem prod_freeHeadGrids_split {K : Type*} [CommMonoid K] (occ : ℕ → Prop) [DecidablePred occ]
    (M : ℕ) (hM : 2 ≤ M) (h0 : ¬ occ 0) (hM0 : ¬ occ M) (hM1 : ¬ occ (M - 1)) (g : ℕ → K) :
    ∏ j ∈ freeHeadGrids occ M, g j =
      g 0 * g M * ∏ j ∈ (Finset.Icc 1 (M - 1)).filter (fun j => ¬ occ j ∧ ¬ occ (j - 1)), g j := by
  have hset : freeHeadGrids occ M = insert 0 (insert M
      ((Finset.Icc 1 (M - 1)).filter (fun j => ¬ occ j ∧ ¬ occ (j - 1)))) := by
    ext j
    simp only [freeHeadGrids, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hj, ho, hj0⟩
      by_cases hj0' : j = 0
      · exact Or.inl hj0'
      · by_cases hjM : j = M
        · exact Or.inr (Or.inl hjM)
        · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ho, by
            rcases hj0 with h | h
            · omega
            · exact h⟩)
    · rintro (rfl | rfl | ⟨⟨hj1, hj2⟩, ho, ho'⟩)
      · exact ⟨by omega, h0, Or.inl rfl⟩
      · exact ⟨by omega, hM0, Or.inr hM1⟩
      · exact ⟨by omega, ho, Or.inr ho'⟩
  rw [hset, Finset.prod_insert (by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    omega), Finset.prod_insert (by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega)]
  ac_rfl

open SkewGluing in
/-- Past the top of the span the window upper bound is immaterial. -/
theorem properWindowDet_top_eq {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b b' : ℕ) (hb : n + 1 ≤ b) (hb' : n + 1 ≤ b') :
    properWindowDet P hT a b = properWindowDet P hT a b' := by
  classical
  unfold properWindowDet
  apply blockDet_congr
  intro i
  have := (wholeProperRows P hT i).isLt
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

open scoped Classical in
/-- The free-head boundaries are `2j` over the free-head grids. -/
theorem prod_heads_eq_grids {K : Type*} [CommMonoid K] (occ : ℕ → Prop) [DecidablePred occ]
    (M : ℕ) (W : ℕ → K) :
    ∏ s ∈ (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped occ s ∧ s % 2 = 0 ∧ ¬ occ (s / 2)), W s =
      ∏ j ∈ freeHeadGrids occ M, W (2 * j) := by
  have hset : (Finset.range (2 * M + 1)).filter
        (fun s => ¬ slotSkipped occ s ∧ s % 2 = 0 ∧ ¬ occ (s / 2)) =
      (freeHeadGrids occ M).image (fun j => 2 * j) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hs, hn, he, ho⟩
      have hs' := Finset.mem_range.mp hs
      refine ⟨s / 2, ?_, by omega⟩
      rw [freeHeadGrids, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ho, ?_⟩
      rcases Nat.eq_zero_or_pos (s / 2) with h0 | hpos
      · exact Or.inl h0
      · right
        intro hocc
        apply hn
        exact ⟨s / 2 - 1, hocc, Or.inr (by omega)⟩
    · rintro ⟨j, hjm, rfl⟩
      rw [freeHeadGrids, Finset.mem_filter, Finset.mem_range] at hjm
      obtain ⟨hj, ho, hj0⟩ := hjm
      refine ⟨Finset.mem_range.mpr (by omega), ?_, by omega, by simpa using ho⟩
      rintro ⟨j', hj', h | h⟩
      · omega
      · have hj1 : j = j' + 1 := by omega
        rcases hj0 with h0 | h0
        · omega
        · apply h0
          rw [hj1]; simpa using hj'
  rw [hset, Finset.prod_image (fun a _ b _ h => by omega)]

end SkewRestorationBash
