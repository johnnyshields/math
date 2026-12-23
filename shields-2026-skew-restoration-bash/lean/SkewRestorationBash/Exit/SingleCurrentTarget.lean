/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleAllGrid

/-!
# The native words are homogeneous in the kernel coordinates

For a native word `ε`, the exact recurrence `v_0 = 1`, `v_j = ε_j Σ_{i<j} Γ_{j-i} v_i` makes `v_j` a
polynomial with integer coefficients in the kernel coordinates, homogeneous of grid weight `j`.
Reading the coefficient of `x^j` in the paired product identity then writes the current response
sum as such a polynomial `P_j`.
-/

namespace SkewRestorationBash

namespace Filtered

open MvPolynomial

variable (K : Type*) [CommRing K] (J : ℕ)

/-- The kernel coordinate `Γ_n`, as the variable of grid weight `n` (zero outside `1 ≤ n ≤ J`). -/
noncomputable def gam (n : ℕ) : MvPolynomial (Fin J) K :=
  if h : 1 ≤ n ∧ n ≤ J then X ⟨n - 1, by omega⟩ else 0

/-- The native word `v_j` of the recurrence, in the kernel coordinates. -/
noncomputable def nativeV (ε : ℕ → Bool) : ℕ → MvPolynomial (Fin J) K
  | 0 => 1
  | (j + 1) =>
    if ε (j + 1) then ∑ i : Fin (j + 1), gam K J (j + 1 - i) * nativeV ε i else 0
decreasing_by exact i.isLt

variable {K J}

theorem gam_homogeneous {n : ℕ} (hn : n ≤ J) :
    IsWeightedHomogeneous (gridWeight (J := J)) (gam K J n) n := by
  unfold gam
  by_cases h : 1 ≤ n ∧ n ≤ J
  · rw [dif_pos h]
    have := isWeightedHomogeneous_X K (gridWeight (J := J)) (⟨n - 1, by omega⟩ : Fin J)
    simpa [gridWeight, Nat.sub_add_cancel h.1] using this
  · rw [dif_neg h]
    exact isWeightedHomogeneous_zero K _ _

theorem nativeV_homogeneous (ε : ℕ → Bool) :
    ∀ j, j ≤ J → IsWeightedHomogeneous (gridWeight (J := J)) (nativeV K J ε j) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    cases j with
    | zero =>
      rw [nativeV]
      exact isWeightedHomogeneous_one K _
    | succ j =>
      rw [nativeV]
      split_ifs
      · refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
        have h1 := gam_homogeneous (K := K) (J := J) (n := j + 1 - i) (by omega)
        have h2 := ih i i.isLt (by have := i.isLt; omega)
        have := h1.mul h2
        have e : j + 1 - (i : ℕ) + (i : ℕ) = j + 1 := by have := i.isLt; omega
        rwa [e] at this
      · exact isWeightedHomogeneous_zero K _ _

/-- The coefficient of `x^{j'+1}` in the paired product identity `V_-^1 V_+^1 = V_-^0 V_+^0`,
with all four series starting at `1`. -/
theorem paired_coefficient {R : Type*} [CommRing R] (a b c d : ℕ → R) (j' : ℕ)
    (ha : a 0 = 1) (hb : b 0 = 1) (hc : c 0 = 1) (hd : d 0 = 1)
    (hpair : ∑ i ∈ Finset.range (j' + 2), a i * b (j' + 1 - i) =
      ∑ i ∈ Finset.range (j' + 2), c i * d (j' + 1 - i)) :
    a (j' + 1) + b (j' + 1) = c (j' + 1) + d (j' + 1) +
      ∑ i ∈ Finset.range j', (c (i + 1) * d (j' + 1 - (i + 1)) -
        a (i + 1) * b (j' + 1 - (i + 1))) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => a i * b (j' + 1 - i))] at hpair
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => c i * d (j' + 1 - i))] at hpair
  simp only [Nat.sub_self, ha, hb, hc, hd, Nat.sub_zero, one_mul, mul_one] at hpair
  rw [Finset.sum_sub_distrib]
  linear_combination hpair

variable (Γ : Fin J → MvPolynomial (Fin J) K)

/-- The current response sum is `P_j(Γ_1, …, Γ_j)` with `P_j` homogeneous of grid weight `j`. -/
theorem current_target (εm1 εp1 εm0 εp0 : ℕ → Bool)
    (vm1 vp1 vm0 vp0 : ℕ → MvPolynomial (Fin J) K) (j' : ℕ) (hj : j' + 1 ≤ J)
    (hm1 : ∀ i ≤ j', vm1 i = aeval Γ (nativeV K J εm1 i))
    (hp1 : ∀ i ≤ j', vp1 i = aeval Γ (nativeV K J εp1 i))
    (hm0 : ∀ i ≤ j' + 1, vm0 i = aeval Γ (nativeV K J εm0 i))
    (hp0 : ∀ i ≤ j' + 1, vp0 i = aeval Γ (nativeV K J εp0 i))
    (hpair : ∑ i ∈ Finset.range (j' + 2), vm1 i * vp1 (j' + 1 - i) =
      ∑ i ∈ Finset.range (j' + 2), vm0 i * vp0 (j' + 1 - i))
    (e1 : vm1 0 = 1) (e2 : vp1 0 = 1) (e3 : vm0 0 = 1) (e4 : vp0 0 = 1) :
    ∃ P : MvPolynomial (Fin J) K,
      IsWeightedHomogeneous (gridWeight (J := J)) P (j' + 1) ∧
        vm1 (j' + 1) + vp1 (j' + 1) = aeval Γ P := by
  refine ⟨nativeV K J εm0 (j' + 1) + nativeV K J εp0 (j' + 1) +
    ∑ i ∈ Finset.range j', (nativeV K J εm0 (i + 1) * nativeV K J εp0 (j' + 1 - (i + 1)) -
      nativeV K J εm1 (i + 1) * nativeV K J εp1 (j' + 1 - (i + 1))), ?_, ?_⟩
  · refine IsWeightedHomogeneous.add (IsWeightedHomogeneous.add
      (nativeV_homogeneous εm0 _ hj) (nativeV_homogeneous εp0 _ hj)) ?_
    refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e : i + 1 + (j' + 1 - (i + 1)) = j' + 1 := by omega
    have a0 := (nativeV_homogeneous (K := K) (J := J) εm0 (i + 1) (by omega)).mul
      (nativeV_homogeneous (K := K) (J := J) εp0 (j' + 1 - (i + 1)) (by omega))
    have a1 := (nativeV_homogeneous (K := K) (J := J) εm1 (i + 1) (by omega)).mul
      (nativeV_homogeneous (K := K) (J := J) εp1 (j' + 1 - (i + 1)) (by omega))
    rw [e] at a0 a1
    exact a0.sub a1
  · have key := paired_coefficient vm1 vp1 vm0 vp0 j' e1 e2 e3 e4 hpair
    rw [key, hm0 (j' + 1) le_rfl, hp0 (j' + 1) le_rfl]
    simp only [map_add, map_sum, map_sub, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hm0 (i + 1) (by omega), hp0 (j' + 1 - (i + 1)) (by omega),
      hm1 (i + 1) (by omega), hp1 (j' + 1 - (i + 1)) (by omega)]

end Filtered

end SkewRestorationBash
