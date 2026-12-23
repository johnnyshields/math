/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleWeightBind

/-!
# Weighted degree of a determinant

If every entry `M i j` of a square matrix over a polynomial ring has weighted degree at most
`W i j`, and every permutation whose term is nonzero has total entry weight at most `B`, then
the determinant has weighted degree at most `B`.
-/

namespace SkewRestorationBash

namespace WDeg

open MvPolynomial

theorem det_le {σ K : Type*} [CommRing K] {w : σ → ℕ} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ K)) (W : Fin r → Fin r → ℕ) (B : ℕ)
    (hent : ∀ i j, LE w (W i j) (M i j))
    (hbound : ∀ π : Equiv.Perm (Fin r), (∀ i, M (π i) i ≠ 0) → ∑ i, W (π i) i ≤ B) :
    LE w B M.det := by
  classical
  rw [Matrix.det_apply]
  refine sum _ _ fun π _ => ?_
  have hterm : LE w B (∏ i, M (π i) i) := by
    by_cases hz : ∀ i, M (π i) i ≠ 0
    · exact mono (hbound π hz) (prod (R := K) Finset.univ _ (fun i => W (π i) i)
        (fun i _ => hent (π i) i))
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (f := fun i => M (π i) i) (Finset.mem_univ i) hi]
      exact zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h]
    simpa using hterm
  · rw [h]
    simpa using neg hterm

end WDeg

end SkewRestorationBash
