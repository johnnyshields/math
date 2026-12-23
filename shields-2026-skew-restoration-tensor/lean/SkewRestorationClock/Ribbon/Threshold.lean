/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Threshold.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Threshold
import Mathlib

/-!
# The threshold lemma and the arithmetic of `lem:private-count`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`, `eq:first-order`, `lem:private-count`).

* `lem_threshold`: let `G` have, at a color, the pole order `ord d` at degree `d`, and let `ord`
  be the maximum over the splits `p + p' = d` of the sums of the pole orders of the two
  factors, which have the start lists `x`, `x'` (`hmax`: no cancellation of the leading terms,
  the analytic input).  Then the pole order is at least `k` at degree `d` exactly when
  `x_i + x'_j ≤ d` for some `i + j = k` (`eq:first-order`), and for `k ≤ q + q'` the first such
  degree is `min_{i + j = k} (x_i + x'_j)` (`exists_first_degree`).
* `sum_ne_zero_of_same_sign`: the sign argument that ties do not cancel: in an ordered field a
  nonempty finite sum of terms of the same strict sign is nonzero.  (That the leading
  coefficients have sign `(-1)^k` in a suitable ordering of the residue field is the analytic
  input, not formalized.)
* `private_count_degree`, `private_count_degree_zero`, `private_count_bound`: the index and degree
  arithmetic at the end of the proof of `lem:private-count`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Finset SkewRestorationClock.Operators

section Threshold

variable {q q' : ℕ} {x x' : ℕ → ℕ}

/-- **`lem:threshold`.** -/
theorem lem_threshold (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i ≤ j → j ≤ q' → x' i ≤ x' j) (hx0' : x' 0 = 0) (ord : ℕ → ℕ)
    (hmax : ∀ d, ord d = (Finset.range (d + 1)).sup fun p => poleOrd q x p + poleOrd q' x' (d - p))
    (k d : ℕ) :
    k ≤ ord d ↔ ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ d := by
  rw [← firstOrder_iff hx hx0 hx' hx0' k d]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_le, true_iff]
    exact ⟨0, d, by simp, trivial⟩
  · rw [hmax d, Finset.le_sup_iff (by exact hk)]
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, d - p, by have := Finset.mem_range.mp hp; omega, h⟩
    · rintro ⟨p, p', hpd, h⟩
      refine ⟨p, Finset.mem_range.mpr (by omega), ?_⟩
      have : d - p = p' := by omega
      rwa [this]

/-- For `k ≤ q + q'` the first degree at which the pole order reaches `k` is the minimum of
`x_i + x'_j` over the splits `i + j = k`. -/
theorem exists_first_degree (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i ≤ j → j ≤ q' → x' i ≤ x' j) (hx0' : x' 0 = 0) (ord : ℕ → ℕ)
    (hmax : ∀ d, ord d = (Finset.range (d + 1)).sup fun p => poleOrd q x p + poleOrd q' x' (d - p))
    {k : ℕ} (hk : k ≤ q + q') :
    ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ IsLeast {d | k ≤ ord d} (x i + x' j) ∧
      ∀ i' j', i' + j' = k → i' ≤ q → j' ≤ q' → x i + x' j ≤ x i' + x' j' := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.range (q + 1) ×ˢ Finset.range (q' + 1)).filter
    fun a => a.1 + a.2 = k
  have hS : S.Nonempty := by
    by_cases h : k ≤ q
    · exact ⟨(k, 0), by simp [S]; omega⟩
    · exact ⟨(q, k - q), by simp [S]; omega⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image (S : Set (ℕ × ℕ)) (fun a => x a.1 + x' a.2)
    S.finite_toSet (by simpa using hS)
  simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_range] at ha
  refine ⟨a.1, a.2, ha.2, by omega, by omega, ⟨?_, ?_⟩, ?_⟩
  · change k ≤ ord (x a.1 + x' a.2)
    rw [lem_threshold hx hx0 hx' hx0' ord hmax]
    exact ⟨a.1, a.2, ha.2, by omega, by omega, le_rfl⟩
  · intro d hd
    simp only [Set.mem_ofPred_eq] at hd
    rw [lem_threshold hx hx0 hx' hx0' ord hmax] at hd
    obtain ⟨i, j, hij, hi, hj, hd⟩ := hd
    have := hmin (i, j) (by simp [S]; omega)
    simp only at this
    omega
  · intro i' j' h1 h2 h3
    exact hmin (i', j') (by simp [S]; omega)

end Threshold

/-- **Ties do not cancel.**  In an ordered field a nonempty finite sum of terms of one strict sign
is nonzero. -/
theorem sum_ne_zero_of_same_sign {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : Finset ι} (hs : s.Nonempty) (a : ι → K) (ε : K)
    (ha : ∀ i ∈ s, 0 < ε * a i) : (∑ i ∈ s, a i) ≠ 0 := by
  intro h
  have h1 : 0 < ε * ∑ i ∈ s, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_pos ha hs
  rw [h, mul_zero] at h1
  exact lt_irrefl _ h1

section PrivateCount

variable {z : ℕ → ℕ} {q : ℕ}

/-- The degree bound of `lem:private-count`, `l > 0`: if the first input takes `j` of the neutral
starts and the opposite cap supplies `l`, with `j + l ≥ r_0 + 1`, the retained suffix index
`q - r_0 + l` is at least `q + 1 - j`, so `C_* - z_{q+1-j} + z_{q-r_0+l} ≥ C_*`. -/
theorem private_count_degree (hz : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → z i ≤ z j) {r0 j l : ℕ}
    (hjq : j ≤ q) (hlr : l ≤ r0) (hjl : r0 + 1 ≤ j + l) (C : ℕ) :
    (C : ℤ) ≤ C - z (q + 1 - j) + z (q + l - r0) := by
  have h : z (q + 1 - j) ≤ z (q + l - r0) :=
    hz _ _ (by omega) (by omega) (by omega)
  have : (z (q + 1 - j) : ℤ) ≤ z (q + l - r0) := by exact_mod_cast h
  linarith

/-- The case `l = 0`: `r_0 = q - 1`, `j = q`, `z_1 = 0` gives the same bound. -/
theorem private_count_degree_zero (hz1 : z 1 = 0) (C : ℕ) :
    (C : ℤ) ≤ C - z (q + 1 - q) + 0 := by
  rw [show q + 1 - q = 1 by omega, hz1]; simp

/-- The degree of the two private factors in `lem:private-count`:
`p - 1 - b + max(0, w - b) < p + w - b = C_*` (in the integers, `b ≥ 0`). -/
theorem private_count_bound (p w b : ℕ) :
    (p : ℤ) - 1 - b + max 0 ((w : ℤ) - b) < p + w - b := by
  rcases le_total (b : ℤ) w with h | h
  · rw [max_eq_right (by omega)]; omega
  · rw [max_eq_left (by omega)]; omega

end PrivateCount

/-! ## Non-vacuity

One start in each reading, at degrees `2` and `3`: the pole order is `0` below `2`, `1` from `2`
to `4` and `2` from `5`, so `min_{i + j = 2} (x_i + x'_j) = 5` and `min_{i + j = 1} = 2`. -/

example : ∀ d, 2 ≤ (Finset.range (d + 1)).sup
    (fun p => poleOrd 1 (fun i => if i = 0 then 0 else 2) p +
      poleOrd 1 (fun i => if i = 0 then 0 else 3) (d - p)) → 5 ≤ d := by
  intro d hd
  have hx : ∀ i j, i ≤ j → j ≤ 1 → (fun i => if i = 0 then 0 else 2) i ≤
      (fun i => if i = 0 then 0 else 2) j := by
    intro i j h1 h2
    interval_cases j <;> interval_cases i <;> simp
  have hx' : ∀ i j, i ≤ j → j ≤ 1 → (fun i => if i = 0 then 0 else 3) i ≤
      (fun i => if i = 0 then 0 else 3) j := by
    intro i j h1 h2
    interval_cases j <;> interval_cases i <;> simp
  have := (lem_threshold (q := 1) (q' := 1) (x := fun i => if i = 0 then 0 else 2)
    (x' := fun i => if i = 0 then 0 else 3) hx (by simp) hx' (by simp) _ (fun d => rfl) 2 d).mp hd
  obtain ⟨i, j, hij, hi, hj, h⟩ := this
  interval_cases i <;> interval_cases j <;> simp_all

end SkewRestorationClock.Ribbon
