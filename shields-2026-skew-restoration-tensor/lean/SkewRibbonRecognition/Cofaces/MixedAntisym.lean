-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAntisym.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAntisym.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAntisym.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1

/-!
# The antisymmetrized `q = 1` identity: the baseline cancels

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("independently the full
outside curl gives ..."): the second-derivative cutoff equation at the ordered pair of inputs
`(g₀, g₁)` has the wave entries `e₀ = c ρ` (response of `g₀` read against `g₁`) and
`e₁ = -c ρ` (response of `g₁` read against `g₀`), and a baseline `T` symmetric in `(g₀, g₁)`.
At the swapped pair `(g₁, g₀)` and the same cutoffs the roles of the entries are exchanged, which
changes the sign of the entry sum and not that of `T`.  Hence `T = -T = 0` and the identity
holds without the baseline.

* `Q1Val`, `q1Raw_of_antisym`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [Field K]

/-- The left side of `Q1Raw`. -/
def Q1Val (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (a b : ℕ) : K :=
  ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
    ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1 then
        e₀ (((j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1).toNat) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1 then
        e₁ (((j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1).toNat) else 0))

theorem Q1Raw_iff_val (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (a b : ℕ) :
    Q1Raw M A e₀ e₁ a b ↔ Q1Val M A e₀ e₁ a b = 0 := Iff.rfl

theorem Q1Val_neg (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (a b : ℕ)
    (h : ∀ n, e₁ n = -e₀ n) : Q1Val M A e₁ e₀ a b = -Q1Val M A e₀ e₁ a b := by
  unfold Q1Val
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1 <;>
    by_cases h2 : b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1 <;>
    simp [h1, h2, h] <;> ring

/-- **The antisymmetrization.**  The identity at `(g₀, g₁)` and at `(g₁, g₀)`, with the same
(symmetric) baseline, gives `Q1Raw` outright. -/
theorem q1Raw_of_antisym (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K) (c : K) (rho : ℕ → K)
    (hE : Q1Entries e₀ e₁ c rho) (h2 : (2 : K) ≠ 0) (a b : ℕ) (T₁ T₂ : K)
    (h₁ : Q1Val M A e₀ e₁ a b = T₁) (h₂ : Q1Val M A e₁ e₀ a b = T₂) (hT : T₁ = T₂) :
    Q1Raw M A e₀ e₁ a b := by
  have he : ∀ n, e₁ n = -e₀ n := fun n => by rw [hE.1 n, hE.2 n]
  have := Q1Val_neg M A e₀ e₁ a b he
  rw [h₂, h₁] at this
  rw [Q1Raw_iff_val, h₁]
  have h3 : (2 : K) * T₁ = 0 := by linear_combination this + hT
  exact (mul_eq_zero.mp h3).resolve_left h2

end SkewRibbonRecognition
