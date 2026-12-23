/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Unique.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Domino.Cut

/-!
# Uniqueness of a strip signal below a cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "They satisfy the proper zero conditions below `mp`, where uniqueness follows from the
cut before `mp`."

Let `L` be a padded inverse of `M_H[I, C]`, and suppose `I` and `C` have the same number of seats in
`[0, q]`.  Two series with the same constant term that are supported on `C ∪ {0}` up to degree `q`,
and whose products with `H` vanish on `I` up to degree `q`, have the same coefficients up to degree
`q` (`strip_unique_below`).  The proof expresses the difference through
`L` and uses `padded_inverse_cut`: no entry of `L` joins a column at most `q` to a row beyond `q`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewRestorationClock.Operators SkewRestorationClock.Domino PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ}

/-- **A strip signal is determined below a cut.**  See the module header. -/
theorem strip_unique_below {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    {q : ℕ}
    (hcut : (I.filter fun i : Fin (m + 1) => (i : ℕ) ≤ q).card =
      (C.filter fun c : Fin (m + 1) => (c : ℕ) ≤ q).card)
    {u v : K⟦X⟧} (hconst : coeff 0 u = coeff 0 v)
    (hu : ∀ k : Fin (m + 1), (k : ℕ) ≤ q → k ≠ 0 → k ∉ C → coeff (k : ℕ) u = 0)
    (hv : ∀ k : Fin (m + 1), (k : ℕ) ≤ q → k ≠ 0 → k ∉ C → coeff (k : ℕ) v = 0)
    (hu' : ∀ i ∈ I, (i : ℕ) ≤ q → coeff (i : ℕ) (H * u) = 0)
    (hv' : ∀ i ∈ I, (i : ℕ) ≤ q → coeff (i : ℕ) (H * v) = 0) :
    ∀ k : Fin (m + 1), (k : ℕ) ≤ q → coeff (k : ℕ) u = coeff (k : ℕ) v := by
  classical
  have hM : ∀ i c : Fin (m + 1), (i : ℕ) < c → mulMat m H i c = 0 := fun i c h => by
    simp [mulMat_apply, not_le.mpr h]
  set d : K⟦X⟧ := u - v with hd
  -- the truncated difference
  let a : Fin (m + 1) → K := fun c => if (c : ℕ) ≤ q then coeff (c : ℕ) d else 0
  have ha0 : ∀ c, c ∉ C → a c = 0 := by
    intro c hc
    by_cases hcq : (c : ℕ) ≤ q
    · by_cases hc0 : c = 0
      · subst hc0
        simp [a, hd, hconst]
      · simp [a, hcq, hd, hu c hcq hc0 hc, hv c hcq hc0 hc]
    · simp [a, hcq]
  have hrow : ∀ i : Fin (m + 1), (i : ℕ) ≤ q → (mulMat m H *ᵥ a) i = coeff (i : ℕ) (H * d) := by
    intro i hi
    have h1 : (mulMat m H *ᵥ coeffVec m d) i = coeff (i : ℕ) (H * d) := by
      rw [mulMat_mulVec]; rfl
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcq : (c : ℕ) ≤ q
    · simp [a, hcq, coeffVec]
    · have : mulMat m H i c = 0 := hM i c (by omega)
      rw [this, zero_mul, zero_mul]
  have hy : ∀ i ∈ I, (i : ℕ) ≤ q → (mulMat m H *ᵥ a) i = 0 := by
    intro i hiI hiq
    rw [hrow i hiq, hd, mul_sub, map_sub, hu' i hiI hiq, hv' i hiI hiq, sub_self]
  have hzero : ∀ c ∈ C, (c : ℕ) ≤ q → a c = 0 := by
    intro c hcC hcq
    have h1 : a c = ∑ c' ∈ C, (if c = c' then (1 : K) else 0) * a c' := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd hcC h
    have h2 : ∀ c' ∈ C, (if c = c' then (1 : K) else 0) =
        ∑ i ∈ I, L c i * mulMat m H i c' := fun c' hc' => (hL.left c hcC c' hc').symm
    rw [h1, Finset.sum_congr rfl fun c' hc' => by rw [h2 c' hc']]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h3 : ∀ i ∈ I, ∑ c' ∈ C, L c i * mulMat m H i c' * a c' = L c i * (mulMat m H *ᵥ a) i := by
      intro i _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ C) (fun c' _ hc' => by simp [ha0 c' hc'])]
      exact Finset.sum_congr rfl fun c' _ => by ring
    rw [Finset.sum_congr rfl h3]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hiq : (i : ℕ) ≤ q
    · rw [hy i hi hiq, mul_zero]
    · rw [padded_inverse_cut hL hM hcut hcC hcq hi (by omega), zero_mul]
  intro k hk
  by_cases hkC : k ∈ C
  · have := hzero k hkC hk
    simp only [a, hk, ite_true, hd, map_sub] at this
    exact sub_eq_zero.mp this
  · by_cases hk0 : k = 0
    · subst hk0; simpa using hconst
    · rw [hu k hk hk0 hkC, hv k hk hk0 hkC]

end SkewRestorationClock.Strip
