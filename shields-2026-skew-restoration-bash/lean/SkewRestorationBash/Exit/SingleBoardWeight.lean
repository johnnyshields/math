/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleDetWeight
import SkewRestorationBash.Exit.SingleHeadDeficit

/-!
# Weighted degree of a board determinant

A board with natural row positions `r` and column positions `c` whose coarse row sum exceeds the
coarse column sum by `n` has determinant of grid weight at most `n`, when the entry `E (x - y)` has
weight `entryWeight p w x y`.  This is the determinant bound for the repeated-row board, with the
coarse count `n` of the paper as the single counting input.
-/

namespace SkewRestorationBash

namespace PeriodBand

open MvPolynomial

theorem board_det_weight_le {σ K : Type*} [CommRing K] {w' : σ → ℕ} {M p w n : ℕ}
    (hp : 0 < p) (hw : w < p) (r c : Fin M → ℕ) (E : ℤ → MvPolynomial σ K)
    (hneg : ∀ d < 0, E d = 0)
    (hE : ∀ x y : ℕ, y ≤ x → WDeg.LE w' (entryWeight p w x y) (E ((x : ℤ) - y)))
    (hsum : ∑ i, r i / p = ∑ i, c i / p + n) :
    WDeg.LE w' n (Matrix.of fun i j => E ((r i : ℤ) - c j)).det := by
  classical
  refine WDeg.det_le _ (fun i j => entryWeight p w (r i) (c j)) n (fun i j => ?_) ?_
  · by_cases hle : c j ≤ r i
    · exact hE _ _ hle
    · have : E ((r i : ℤ) - c j) = 0 := hneg _ (by omega)
      simp only [Matrix.of_apply, this]
      exact WDeg.zero
  · intro π hπ
    have hle : ∀ i, c i ≤ r (π i) := by
      intro i
      by_contra hlt
      apply hπ i
      simp only [Matrix.of_apply]
      exact hneg _ (by omega)
    have hpt : ∀ i, entryWeight p w (r (π i)) (c i) + c i / p ≤ r (π i) / p :=
      fun i => entryWeight_add_le hp hw (hle i)
    have h1 : ∑ i, (entryWeight p w (r (π i)) (c i) + c i / p) ≤ ∑ i, r (π i) / p :=
      Finset.sum_le_sum fun i _ => hpt i
    rw [Finset.sum_add_distrib, Equiv.sum_comp π (fun j => r j / p)] at h1
    omega

end PeriodBand

end SkewRestorationBash
