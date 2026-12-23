/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.TriangleIdentity
import SkewRibbonCoarsenings.RibbonExpansion
import SkewRibbonCoarsenings.Recognition

/-!
# Cut counts of coequal ribbons (`a21coarsecuts:cut-counts`)

"If \(x,y\in\{0,1\}^{t-1}\) encode two coequal connected ribbons, then
\(x_i+x_{t-i}=y_i+y_{t-i}\) \((1\le i<t)\).  Consequently a symmetric pair \(y_i=y_{t-i}\) is fixed
individually in every member of the class."

A ribbon of weight `t` is encoded by its cut set `S ⊆ {1, …, t - 1}` (`x_i = 1` iff `i ∈ S`), and
two ribbons are coequal when their Schur functions agree.  Equal ribbons have equal coarsening
multiplicities, and the multiplicity of the two-block coarsening `{i, t - i}` is `x_i + x_{t-i}`
(or `x_i` when `i = t - i`), which gives the count.
-/

namespace SkewRestorationBash

open SkewRibbonCoarsenings

/-- **Coequal ribbons have equal paired cut counts** (`a21coarsecuts:cut-counts`). -/
theorem cut_counts_of_coequal {t : ℕ} (ht : 0 < t) {S S' : Finset ℕ} (hS : IsCutSet t S)
    (hS' : IsCutSet t S') (h : ribbon t S = ribbon t S') {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < t) :
    ((if i ∈ S then 1 else 0) + (if t - i ∈ S then 1 else 0) : ℤ) =
      (if i ∈ S' then 1 else 0) + (if t - i ∈ S' then 1 else 0) := by
  have hG := (ribbon_eq_iff ht hS hS').mp h
  have hm := mult_eq_of_G_eq ht hS hS' hG (lam := {i, t - i}) (by
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    omega)
  rw [mult_two hS (by omega) (by omega) (by omega), mult_two hS' (by omega) (by omega) (by omega)]
    at hm
  by_cases hq : i = t - i
  · simp only [eq_true hq, ↓reduceIte] at hm
    rw [show t - i = i from hq.symm]
    by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b] at hm ⊢
  · simp only [eq_false hq, ↓reduceIte] at hm
    have : (((if i ∈ S then 1 else 0) + (if t - i ∈ S then 1 else 0) : ℕ) : ℤ) =
        (((if i ∈ S' then 1 else 0) + (if t - i ∈ S' then 1 else 0) : ℕ) : ℤ) := by
      exact_mod_cast hm
    push_cast at this
    exact this

/-- **A symmetric pair is fixed in every member of the class.** -/
theorem symmetric_pair_fixed {t : ℕ} (ht : 0 < t) {S S' : Finset ℕ} (hS : IsCutSet t S)
    (hS' : IsCutSet t S') (h : ribbon t S = ribbon t S') {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < t)
    (hsym : i ∈ S' ↔ t - i ∈ S') : (i ∈ S ↔ i ∈ S') ∧ (t - i ∈ S ↔ t - i ∈ S') := by
  have hc := cut_counts_of_coequal ht hS hS' h hi1 hi2
  by_cases h1 : i ∈ S' <;> by_cases h2 : t - i ∈ S' <;> by_cases h3 : i ∈ S <;>
    by_cases h4 : t - i ∈ S <;> simp_all

end SkewRestorationBash
