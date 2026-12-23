/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2UnionWalk
import SkewRestorationClock.Compensation.Comp2PrefixExcess

/-!
# Strict positivity of the union walk from zero

`prop:private-period`: "The bilateral height walk of the union has ... strictly positive prefixes
from zero."  A padded inverse of the Jacobi--Trudi matrix on a selection whose columns lie in the
residues `A` and whose prohibited rows contain every position outside `B` forces
`walkW d A B n ≥ 1` for `1 ≤ n ≤ d`, which is the hypothesis `hfirst` of the permanent-rise
theory.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Finset Classical SkewRestorationClock.Operators

variable (d : ℕ) (A B : Finset ℕ)

theorem walkW_first_pos_of_counts
    (h : ∀ n, 1 ≤ n → n ≤ d → n + 1 ≤ ((range n).filter fun j => j % d ∈ A).card +
      ((range n).filter fun j => j % d ∈ B).card) :
    ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s := by
  intro s hs1 hs2
  have := h s hs1 hs2
  rw [walkW_eq]
  omega

/-- Strict positivity of the union walk over the first period, from a padded inverse on a selection
with columns in the residues `A` and every row outside the residues `B` prohibited. -/
theorem walkW_first_pos {K : Type*} [Field K] {m : ℕ}
    {M L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse M L C I) (hM : ∀ i j : Fin (m + 1), i < j → M i j = 0)
    (h0C : (0 : Fin (m + 1)) ∉ C) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hCA : ∀ c ∈ C, (c : ℕ) % d ∈ A)
    (hIB : ∀ k : Fin (m + 1), k ≠ 0 → (k : ℕ) % d ∉ B → k ∈ I) (hdm : d ≤ m + 1) :
    ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s :=
  walkW_first_pos_of_counts d A B fun n hn1 hnd =>
    prefix_excess_pos hL hM h0C A B h0A h0B hCA hIB n (by omega) hn1

end SkewRestorationClock.Compensation
