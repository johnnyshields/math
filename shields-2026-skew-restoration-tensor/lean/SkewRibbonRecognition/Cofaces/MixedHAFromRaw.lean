-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedHAFromRaw.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedHAFromRaw.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedHAFromRaw.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedHAFromQ1

/-!
# `hA` from the `q = 1` identity at two pairs of cutoffs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`.  The `q = 1` identity
`Q1Raw M A e₀ e₁ a b` (the raw output of the second-derivative cutoff equation, `e₀`, `e₁` the
coefficients of the twisted first-matrix entries) is used at `(a, b) = (M - d, 1)`, which gives
the clean form of `hA_of_q1`, and at `(0, M - d + 1)`, whose second wave is empty and which gives
the outside curl.  With the entries `c ρ_n` and `-c ρ_n` this proves `hA` and `hOutCurl` from the
identity alone.

* `Q1Raw`, `Q1Entries`, `hA_of_raw`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [Field K]

/-- The `q = 1` identity at cutoffs `(a, b)`, in the index form of `mixed_q1_identity_den`. -/
def Q1Raw (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (a b : ℕ) : Prop :=
  ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
    ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1 then
        e₀ (((j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1).toNat) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1 then
        e₁ (((j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1).toNat) else 0)) = 0

/-- The entries of the first matrix under the clock substitution: `c ρ_n` and `-c ρ_n`. -/
def Q1Entries (e₀ e₁ : ℕ → K) (c : K) (rho : ℕ → K) : Prop :=
  (∀ n, e₀ n = c * rho n) ∧ (∀ n, e₁ n = -(c * rho n))

theorem hA_of_raw (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (c : K) (hc : c ≠ 0) (rho : ℕ → K)
    (hE : Q1Entries e₀ e₁ c rho) (hLM : A M 0 = 0) (d : ℕ) (hd1 : 1 ≤ d) (hdM : d ≤ M - 1)
    (h1 : Q1Raw M A e₀ e₁ (M - d) 1) (h2 : Q1Raw M A e₀ e₁ 0 (M - d + 1)) :
    rho 0 * (A d 0 + A M (M - d)) + ∑ D ∈ Ioo d M, rho (D - d) * A D 0 = 0 := by
  classical
  obtain ⟨he0, he1⟩ := hE
  refine hA_of_q1 M A rho c hc hLM d hd1 hdM ?_ ?_
  · refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_range.mp hk
    congr 1
    congr 1
    · by_cases hc1 : M - d ≤ k ∧ d + k ≤ j
      · rw [if_pos hc1, if_pos ⟨hc1.1, by omega⟩, he0]
        congr 2
        omega
      · rw [if_neg hc1, if_neg (fun h => hc1 ⟨h.1, by omega⟩)]
    · by_cases hc1 : 1 ≤ k ∧ d + k ≤ j
      · rw [if_pos hc1, if_pos ⟨hc1.1, by omega⟩, he1]
        congr 3
        omega
      · rw [if_neg hc1, if_neg (fun h => hc1 ⟨h.1, by omega⟩)]
  · -- the outside curl: the second wave of `(0, M - d + 1)` is empty
    have h3 : ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
        (c * (if d + k ≤ j then rho (j - k - d) else 0)) = 0 := by
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      have hj' := Finset.mem_Icc.mp hj
      have hk' := Finset.mem_range.mp hk
      congr 1
      have hz : ¬ (M - d + 1 ≤ k ∧ 0 ≤ (j : ℤ) + ((M - d + 1 : ℕ) : ℤ) - k - ((M - 0 : ℕ) : ℤ)
          - 2 + 1) := fun h => by omega
      rw [if_neg hz, add_zero]
      by_cases hc1 : d + k ≤ j
      · rw [if_pos hc1, if_pos ⟨Nat.zero_le _, by omega⟩, he0]
        congr 2
        omega
      · rw [if_neg hc1, if_neg (fun h => hc1 (by omega)), mul_zero]
    have h4 : c * ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
        (if d + k ≤ j then rho (j - k - d) else 0) = 0 := by
      refine Eq.trans ?_ h3
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    exact (mul_eq_zero.mp h4).resolve_left hc

end SkewRibbonRecognition
