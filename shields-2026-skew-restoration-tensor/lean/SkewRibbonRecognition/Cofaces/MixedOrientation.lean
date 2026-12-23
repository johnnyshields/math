-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedOrientation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedOrientation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedOrientation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradientJ

/-!
# The mixed orientation sum is the ordinary one

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-baseline` at a mixed finer: the
returned monomials of the mixed chart that fall beyond the source satisfy `ℓ + k > M`, whereas the
ordinary orientation sum reads `ℓ + k ≥ M + τ`.  The two agree for `τ = 1`; for `τ = 0` they differ
by the terms `ℓ + k = M`, which are `∑_j T_j ∑_k a(j, k) R_{M-k}` and vanish by the duplicate row
relation.

* `mixedOrientationSum`, `mixedOrientationSum_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

variable {K : Type*} [CommRing K]

/-- The mixed whole comparison: the returned coefficients with `ℓ + k > M`. -/
def mixedOrientationSum (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M τ : ℕ) : K :=
  ∑ j ∈ Icc 1 M, ∑ k ∈ range M,
    a j k * ∑ ℓ ∈ (Icc 1 M).filter (fun ℓ => M < ℓ + k), R ℓ *
      (if ℓ + k ≤ j + M + τ then T (j + M + τ - (ℓ + k)) else 0)

theorem orient_inner (R : ℕ → K) (T : ℕ → K) (M τ j k : ℕ) (hτ : τ ≤ 1) (hk : k < M) :
    ∑ ℓ ∈ Icc 1 M, R ℓ *
      (if ℓ + k ≤ j + M + τ ∧ (false = false → M + τ ≤ ℓ + k) ∧ (false = true → j + τ ≤ ℓ) then
        T (j + M + τ - (ℓ + k)) else 0)
    = (∑ ℓ ∈ (Icc 1 M).filter (fun ℓ => M < ℓ + k), R ℓ *
        (if ℓ + k ≤ j + M + τ then T (j + M + τ - (ℓ + k)) else 0))
      + (if τ = 0 then R (M - k) * T j else 0) := by
  classical
  rw [Finset.sum_filter]
  have key : ∀ ℓ ∈ Icc 1 M, R ℓ *
      (if ℓ + k ≤ j + M + τ ∧ (false = false → M + τ ≤ ℓ + k) ∧ (false = true → j + τ ≤ ℓ) then
        T (j + M + τ - (ℓ + k)) else 0)
      = (if M < ℓ + k then R ℓ * (if ℓ + k ≤ j + M + τ then T (j + M + τ - (ℓ + k)) else 0) else 0)
        + (if τ = 0 ∧ ℓ = M - k then R ℓ * T j else 0) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    by_cases h1 : M < ℓ + k
    · have h2 : ¬ (τ = 0 ∧ ℓ = M - k) := fun h => by omega
      rw [if_pos h1, if_neg h2, add_zero]
      by_cases h3 : ℓ + k ≤ j + M + τ
      · rw [if_pos h3, if_pos ⟨h3, fun _ => by omega, fun h => by simp at h⟩]
      · rw [if_neg h3, if_neg (fun h => h3 h.1), mul_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : τ = 0 ∧ ℓ = M - k
      · rw [if_pos h2]
        have e : j + M + τ - (ℓ + k) = j := by omega
        rw [if_pos ⟨by omega, fun _ => by omega, fun h => by simp at h⟩, e]
      · rw [if_neg h2, if_neg]
        · simp
        · rintro ⟨h3, h4, -⟩
          have := h4 rfl
          omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  congr 1
  by_cases hτ0 : τ = 0
  · rw [if_pos hτ0]
    rw [Finset.sum_eq_single (M - k)]
    · rw [if_pos ⟨hτ0, rfl⟩]
    · intro ℓ _ hne
      rw [if_neg (fun h => hne h.2)]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
  · rw [if_neg hτ0]
    exact Finset.sum_eq_zero fun ℓ _ => if_neg (fun h => hτ0 h.1)

theorem mixedOrientationSum_eq (a : ℕ → ℕ → K) (R : ℕ → K) (T : ℕ → K) (M τ : ℕ) (hτ : τ ≤ 1)
    (hrow : ∀ j ∈ Icc 1 M, ∑ k ∈ range M, a j k * R (M - k) = 0) :
    mixedOrientationSum a R T M τ = orientationSum a R T M τ false := by
  classical
  unfold mixedOrientationSum orientationSum
  have : ∀ j ∈ Icc 1 M, ∑ k ∈ range M, a j k * ∑ ℓ ∈ Icc 1 M, R ℓ *
      (if ℓ + k ≤ j + M + τ ∧ (false = false → M + τ ≤ ℓ + k) ∧ (false = true → j + τ ≤ ℓ) then
        T (j + M + τ - (ℓ + k)) else 0) =
      ∑ k ∈ range M, a j k * ∑ ℓ ∈ (Icc 1 M).filter (fun ℓ => M < ℓ + k), R ℓ *
        (if ℓ + k ≤ j + M + τ then T (j + M + τ - (ℓ + k)) else 0) := by
    intro j hj
    have e : ∀ k ∈ range M, a j k * ∑ ℓ ∈ Icc 1 M, R ℓ *
        (if ℓ + k ≤ j + M + τ ∧ (false = false → M + τ ≤ ℓ + k) ∧ (false = true → j + τ ≤ ℓ) then
          T (j + M + τ - (ℓ + k)) else 0) =
        a j k * (∑ ℓ ∈ (Icc 1 M).filter (fun ℓ => M < ℓ + k), R ℓ *
          (if ℓ + k ≤ j + M + τ then T (j + M + τ - (ℓ + k)) else 0))
          + (if τ = 0 then a j k * R (M - k) * T j else 0) := by
      intro k hk
      rw [orient_inner R T M τ j k hτ (Finset.mem_range.mp hk), mul_add]
      congr 1
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    have h0 : ∑ k ∈ range M, (if τ = 0 then a j k * R (M - k) * T j else 0) = 0 := by
      by_cases hτ0 : τ = 0
      · simp only [if_pos hτ0]
        rw [← Finset.sum_mul, hrow j hj, zero_mul]
      · simp [hτ0]
    rw [h0, add_zero]
  exact (Finset.sum_congr rfl fun j hj => (this j hj).symm)

end SkewRibbonRecognition.Comparison
