/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleReadings

/-!
# Entries of paired readings from the packed identity on a spectator column

The packed identity `(Q₁ + Q₂) v = (Q₁' + Q₂') v` for the tangent column `v` of a spectator whose
driver is `u` gives equality of the paired entries in column `u` of every row below the cut that
follows the window: the column `v` is the unit at `u` below the cut, and both sums have the cut, so
no later column of `v` is seen.  With the window's own cut this is the paired node block.
-/

open scoped Matrix

namespace SkewRestorationBash

section Column

variable {K : Type*} [CommRing K] {n : ℕ}

/-- **A column of the paired sums from the identity on a spectator column.** -/
theorem pair_column_of_cut (S S' : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    (hP : S *ᵥ v = S' *ᵥ v) {cut : ℕ} (hS : HasPhysicalInverseCut S cut)
    (hS' : HasPhysicalInverseCut S' cut) (u : Fin n) (hu : u.val < cut)
    (hv : ∀ k : Fin n, k.val < cut → v k = if k = u then 1 else 0) :
    ∀ i : Fin n, i.val < cut → S i u = S' i u := by
  intro i hi
  have key : ∀ M : Matrix (Fin n) (Fin n) K, HasPhysicalInverseCut M cut → (M *ᵥ v) i = M i u := by
    intro M hM
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single u]
    · rw [hv u hu, if_pos rfl, mul_one]
    · intro k _ hk
      by_cases hkc : k.val < cut
      · rw [hv k hkc, if_neg hk, mul_zero]
      · rw [hM i k hi (not_lt.mp hkc), zero_mul]
    · intro h; exact absurd (Finset.mem_univ u) h
  have := congrFun hP i
  rwa [key S hS, key S' hS'] at this

/-- **The paired node block of a window.**  The packed identity for the spectators with drivers at
the positions of a window `[a, a+m)`, each a unit below the cut `a + m`, gives the equality of the
paired sums on the window block, and in every row below the cut. -/
theorem pair_window_block (S S' : Matrix (Fin n) (Fin n) K) {a m : ℕ} (ha : a + m ≤ n)
    (hS : HasPhysicalInverseCut S (a + m)) (hS' : HasPhysicalInverseCut S' (a + m))
    (hP : ∀ j : Fin m, ∃ v : Fin n → K, S *ᵥ v = S' *ᵥ v ∧
      ∀ k : Fin n, k.val < a + m → v k = if k = strideWindow ha j then 1 else 0) :
    ∀ (i : Fin n) (j : Fin m), i.val < a + m → S i (strideWindow ha j) = S' i (strideWindow ha j) := by
  intro i j hi
  obtain ⟨v, hv, hvk⟩ := hP j
  exact pair_column_of_cut S S' v hv hS hS' (strideWindow ha j)
    (by change a + j.val < a + m; have := j.isLt; omega) hvk i hi

end Column

end SkewRestorationBash
