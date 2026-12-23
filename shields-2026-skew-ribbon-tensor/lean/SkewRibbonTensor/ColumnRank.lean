/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Rank from a leading subdiagonal

The linear algebra of `lem:rank-windows`: a nonzero pivot at every position of a leading
subdiagonal gives independent initial columns, and all later columns vanish. The rank is the
dimension of the column span, not merely the displacement statistic.
-/

namespace SkewRibbonTensor

open Matrix

open Classical in
/-- For a lower-triangular matrix, `m - k` where `k` is the first nonzero subdiagonal, and `0`
if the matrix is zero. This equals the rank when every entry on that subdiagonal is nonzero. -/
noncomputable def lowerTriRank {m : ℕ} (M : Matrix (Fin m) (Fin m) GridRing) : ℕ :=
  if h : ∃ k : ℕ, ∃ j : ℕ, ∃ hjk : j + k < m, M ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0 then
    m - Nat.find h
  else 0

theorem lowerTriRank_zero {m : ℕ} :
    lowerTriRank (0 : Matrix (Fin m) (Fin m) GridRing) = 0 := by
  classical
  unfold lowerTriRank
  rw [dite_eq_right]
  rintro ⟨k, j, hjk, hne⟩
  exact hne rfl

theorem lowerTriRank_le {m : ℕ} (M : Matrix (Fin m) (Fin m) GridRing) : lowerTriRank M ≤ m := by
  classical
  unfold lowerTriRank
  split_ifs <;> omega

theorem lowerTriRank_eq_sub {m : ℕ} {M : Matrix (Fin m) (Fin m) GridRing} {k : ℕ}
    (hVan : VanishesBelow M k)
    (hne : ∃ j : ℕ, ∃ hjk : j + k < m, M ⟨j + k, hjk⟩ ⟨j, by omega⟩ ≠ 0) :
    lowerTriRank M = m - k := by
  classical
  unfold lowerTriRank
  have hex : ∃ k' : ℕ, ∃ j : ℕ, ∃ hjk : j + k' < m, M ⟨j + k', hjk⟩ ⟨j, by omega⟩ ≠ 0 :=
    ⟨k, hne⟩
  rw [dite_eq_left hex]
  have hge : k ≤ Nat.find hex := by
    by_contra hlt
    obtain ⟨j, hjk, hne'⟩ := Nat.find_spec hex
    exact hne' (hVan ⟨j + Nat.find hex, hjk⟩ ⟨j, by omega⟩ (by dsimp only; omega))
  rw [Nat.le_antisymm (Nat.find_le hne) hge]

/-- Distinct nonzero leading rows make the first `m - k` columns independent. -/
theorem linearIndependent_columns_of_leadingDiag {m k : ℕ}
    {M : Matrix (Fin m) (Fin m) GridRing} (hVan : VanishesBelow M k)
    (hpivot : ∀ j : Fin (m - k), M ⟨j.val + k, by omega⟩ ⟨j.val, by omega⟩ ≠ 0) :
    LinearIndependent GridRing (fun j : Fin (m - k) => fun i : Fin m => M i ⟨j.val, by omega⟩) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hzero : ∀ n : ℕ, ∀ j : Fin (m - k), j.val = n → g j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj
      let row : Fin m := ⟨j.val + k, by omega⟩
      have hrow := congrFun hg row
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hrow
      rw [Finset.sum_eq_single j (fun a _ haj => by
        by_cases hlt : a.val < j.val
        · rw [ih a.val (hj ▸ hlt) a rfl, zero_mul]
        · have hne : a.val ≠ j.val := fun h => haj (Fin.ext h)
          rw [hVan row ⟨a.val, by omega⟩ (by dsimp [row]; omega), mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)] at hrow
      exact (mul_eq_zero.mp hrow).resolve_right (hpivot j)
  exact hzero j.val j rfl

/-- Independent initial columns followed only by zero columns certify the actual matrix rank. -/
theorem rank_eq_of_independent_initial_columns {m s : ℕ} (hs : s ≤ m)
    (M : Matrix (Fin m) (Fin m) GridRing)
    (hLI : LinearIndependent GridRing (fun j : Fin s => fun i : Fin m => M i ⟨j.val, by omega⟩))
    (hzero : ∀ j : Fin m, s ≤ j.val → ∀ i : Fin m, M i j = 0) : M.rank = s := by
  let f : Fin s → Fin m → GridRing := fun j i => M i ⟨j.val, by omega⟩
  have hspan : Submodule.span GridRing (Set.range M.col) =
      Submodule.span GridRing (Set.range f) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < s
      · exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
      · have hj0 : M.col j = 0 := funext (hzero j (Nat.le_of_not_gt hj))
        rw [hj0]
        exact Submodule.zero_mem _
    · exact Submodule.span_mono (fun _ ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩)
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_span_eq_card (show LinearIndependent _ f from
    hLI), Fintype.card_fin]

end SkewRibbonTensor
