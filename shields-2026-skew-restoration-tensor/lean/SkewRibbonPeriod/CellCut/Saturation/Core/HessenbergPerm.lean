-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/HessenbergPerm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/HessenbergPerm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/HessenbergPerm.lean (dependency closure of the cell admission)
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Permutations supported on an upper Hessenberg pattern

Supports `thm:cell-cut` in `shields-2026-skew-ribbon-period.tex` (`app:cell-cut`), the sentence
"every marked interval cycle contributing to `N_t` must traverse precisely these forced zero-gap
sites".

A permutation `σ` of the rows with `r ≤ σ r + 1` (the nonzero pattern of an upper Hessenberg
matrix) has at most one row `u < m` with `σ u ≥ m - 1`, for each `1 ≤ m ≤ s`.  Consequently, if
`σ i = j` with `i < j`, every row `r` with `i < r ≤ j` satisfies `σ r = r - 1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

/-- At most one row below `m` is sent at or above `m - 1`. -/
theorem crossing_unique {s : ℕ} (σ : Equiv.Perm (Fin s)) (hσ : ∀ r : Fin s, (r : ℕ) ≤ σ r + 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s) (u v : Fin s) (hu : (u : ℕ) < m) (hv : (v : ℕ) < m)
    (hu' : m - 1 ≤ σ u) (hv' : m - 1 ≤ σ v) : u = v := by
  classical
  by_contra hne
  set T : Finset (Fin s) := univ.filter (fun r => m - 1 ≤ (σ r : ℕ)) with hT
  have hrows : (univ.filter (fun r : Fin s => ¬ (r : ℕ) < m)).card = s - m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
      (fun r : Fin s => (r : ℕ) < m)
    rw [Fin.card_filter_val_lt] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hsub : insert u (insert v (univ.filter (fun r : Fin s => ¬ (r : ℕ) < m))) ⊆ T := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hT] at hr ⊢
    rcases hr with rfl | rfl | h
    · exact hu'
    · exact hv'
    · have := hσ r; omega
  have hcard : (insert u (insert v (univ.filter (fun r : Fin s => ¬ (r : ℕ) < m)))).card = s - m + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hrows]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨hne, by omega⟩
  have himg : (T.image σ) ⊆ univ.filter (fun c : Fin s => m - 1 ≤ (c : ℕ)) := by
    intro c hc
    simp only [Finset.mem_image, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨r, hr, rfl⟩ := hc
    exact hr
  have hcols : (univ.filter (fun c : Fin s => m - 1 ≤ (c : ℕ))).card = s - (m - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
      (fun c : Fin s => (c : ℕ) < m - 1)
    rw [Fin.card_filter_val_lt] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have : (univ.filter (fun c : Fin s => ¬ (c : ℕ) < m - 1)) =
        univ.filter (fun c : Fin s => m - 1 ≤ (c : ℕ)) := by
      ext c; simp
    rw [this] at h1
    omega
  have h2 := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ σ.injective, hcols] at h2
  have h3 := Finset.card_le_card hsub
  rw [hcard] at h3
  omega

/-- If `σ i = j` with `i < j`, every row strictly between `i` and `j` (and `j` itself) is sent one
step down. -/
theorem hessenberg_chain {s : ℕ} (σ : Equiv.Perm (Fin s)) (hσ : ∀ r : Fin s, (r : ℕ) ≤ σ r + 1)
    (i j : Fin s) (hj : σ i = j) :
    ∀ r : Fin s, (i : ℕ) < r → (r : ℕ) ≤ j → (σ r : ℕ) + 1 = r := by
  intro r hir hrj
  have hrs := r.isLt
  have hcross := crossing_unique σ hσ (m := (r : ℕ) + 1) (by omega) (by omega) i r (by omega)
    (by omega) (by rw [hj]; omega)
  by_contra hne
  have h1 := hσ r
  have : (r : ℕ) ≤ σ r := by omega
  have := hcross (by omega)
  rw [this] at hir
  omega

end SkewRibbonPeriod
