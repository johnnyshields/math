-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedHAFromQ1.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedHAFromQ1.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedHAFromQ1.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The boundary identity `hA` from the `q = 1` component and the outside curl

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: with the first-matrix
entries `A_{g₀g₁} = c ϑ^p`, `A_{g₁g₀} = -c ϑ^p` (so that the twisted responses have the
coefficients `c ρ_n` and `-c ρ_n`, `ρ_n = [u^n] R(u)^p`), the `q = 1` component at the cutoffs
`a = M - d`, `b = 1` is
`∑_{j,k} ΔA(j,k) ([M-d ≤ k][d+k ≤ j] c ρ_{j-k-d} - [1 ≤ k][d+k ≤ j] c ρ_{j-k-d}) = 0`.
Together with the outside curl `∑_{j,k} ΔA(j,k)[d+k ≤ j] ρ_{j-k-d} = 0` and `ΔA(M,0) = 0`, it
gives `ρ_0 (L_d + R_d^{bd}) + ∑_{D ∈ (d,M)} ρ_{D-d} L_D = 0` with `L_D = ΔA(D,0)`,
`R_D^{bd} = ΔA(M, M-D)`.

* `hA_of_q1`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [Field K]

theorem hA_of_q1 (M : ℕ) (A : ℕ → ℕ → K) (rho : ℕ → K) (c : K) (hc : c ≠ 0)
    (hLM : A M 0 = 0) (d : ℕ) (hd1 : 1 ≤ d) (hdM : d ≤ M - 1)
    (hq : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      ((if M - d ≤ k ∧ d + k ≤ j then c * rho (j - k - d) else 0) +
        (if 1 ≤ k ∧ d + k ≤ j then -(c * rho (j - k - d)) else 0)) = 0)
    (hOutCurl : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if d + k ≤ j then rho (j - k - d) else 0) = 0) :
    rho 0 * (A d 0 + A M (M - d)) + ∑ D ∈ Ioo d M, rho (D - d) * A D 0 = 0 := by
  classical
  have hMpos : 1 ≤ M := by omega
  -- first wave: only `(M, M - d)` contributes
  have S1 : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if M - d ≤ k ∧ d + k ≤ j then c * rho (j - k - d) else 0)
      = A M (M - d) * (c * rho 0) := by
    rw [Finset.sum_eq_single M]
    · rw [Finset.sum_eq_single (M - d)]
      · have e0 : M - (M - d) - d = 0 := by omega
        rw [if_pos ⟨le_rfl, by omega⟩, e0]
      · intro k hk hne
        have hk' := Finset.mem_range.mp hk
        rw [if_neg (fun h => hne (by omega)), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro j hj hne
      have hj' := Finset.mem_Icc.mp hj
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg (fun h => by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
  -- second wave: all `k` minus `k = 0`
  have S2j : ∀ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if 1 ≤ k ∧ d + k ≤ j then -(c * rho (j - k - d)) else 0)
      = -c * (∑ k ∈ range M, A j k * (if d + k ≤ j then rho (j - k - d) else 0)
        - A j 0 * (if d ≤ j then rho (j - d) else 0)) := by
    intro j _
    have h0 : (0 : ℕ) ∈ range M := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase (range M) (fun k => A j k *
      (if d + k ≤ j then rho (j - k - d) else 0)) h0]
    have : ∀ x ∈ (range M).erase 0, A j x *
        (if 1 ≤ x ∧ d + x ≤ j then -(c * rho (j - x - d)) else 0)
        = -c * (A j x * (if d + x ≤ j then rho (j - x - d) else 0)) := by
      intro x hx
      have : 1 ≤ x := by have := (Finset.mem_erase.mp hx).1; omega
      by_cases h : d + x ≤ j
      · rw [if_pos ⟨this, h⟩, if_pos h]; ring
      · rw [if_neg (fun h' => h h'.2), if_neg h]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    rw [if_neg (show ¬ (1 ≤ 0 ∧ d + 0 ≤ j) by omega)]
    simp only [Nat.add_zero, Nat.sub_zero, mul_zero, zero_add]
    ring
  have S2 : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if 1 ≤ k ∧ d + k ≤ j then -(c * rho (j - k - d)) else 0)
      = -c * (∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k * (if d + k ≤ j then rho (j - k - d) else 0)
        - ∑ j ∈ Icc 1 M, A j 0 * (if d ≤ j then rho (j - d) else 0)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl S2j
  have hq2 : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if M - d ≤ k ∧ d + k ≤ j then c * rho (j - k - d) else 0)
      + ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
      (if 1 ≤ k ∧ d + k ≤ j then -(c * rho (j - k - d)) else 0) = 0 := by
    refine Eq.trans ?_ hq
    simp only [mul_add, Finset.sum_add_distrib]
  rw [S1, S2, hOutCurl] at hq2
  set T := ∑ j ∈ Icc 1 M, A j 0 * (if d ≤ j then rho (j - d) else 0) with hT
  have hT' : T = rho 0 * A d 0 + ∑ D ∈ Ioo d M, rho (D - d) * A D 0 := by
    have hpt : ∀ j ∈ Icc 1 M, A j 0 * (if d ≤ j then rho (j - d) else 0)
        = (if j = d then rho 0 * A d 0 else 0)
          + (if j ∈ Ioo d M then rho (j - d) * A j 0 else 0) := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      by_cases h1 : j = d
      · subst h1
        simp [Finset.mem_Ioo]; ring
      · by_cases h2 : j ∈ Ioo d M
        · have := Finset.mem_Ioo.mp h2
          rw [if_neg h1, if_pos h2, if_pos (by omega)]; ring
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : d ≤ j
          · have : j = M := by
              have : ¬ (d < j ∧ j < M) := fun h => h2 (Finset.mem_Ioo.mpr h)
              omega
            subst this; rw [hLM]; ring
          · rw [if_neg h3]; ring
    rw [hT, Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Icc 1 M) d, if_pos (Finset.mem_Icc.mpr ⟨hd1, by omega⟩),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
    intro x hx
    have := Finset.mem_Ioo.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfin : c * (rho 0 * A M (M - d) + T) = 0 := by linear_combination hq2
  have := (mul_eq_zero.mp hfin).resolve_left hc
  rw [hT'] at this
  linear_combination this

end SkewRibbonRecognition
