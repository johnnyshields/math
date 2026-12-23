-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveCutoff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveCutoff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveCutoff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient2Rot

/-!
# The cutoff equation from the two coarse orientations

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: "after summing the two coarse orientations"
`∑_D C_{a,D} F_{D+a,i} + ∂_{x_i} S_a = 0`, `C_{a,D} = ∑_{j-k=D} 𝒜_V(j,k) ([k<a] - [j>M-a])`,
`S_a = ∑_{m=0}^{a} J_{a+τ+1-m} T_m`.

One coarse orientation of the numerator wave at cutoff `a` is
`∑_{j,k} ΔA(j,k) ([a ≤ k] F_{j-k+a} + ∑_ℓ R_ℓ T'_{j - (ℓ+k-M-τ)}) = 0`
(`landing_wave_numerator_orientation`, with `T'_n = ∂_i T_{n-(M-a)}`).  The half-turn orientation is
the same equation for the half-turn array `ΔA(M-k, M-j)`.  `cutoff_of_orientations` sums them: the
response parts combine into the coefficients `C_{a,D}` and the returned parts into the Jacobi
currents `J_{M-n+1+τ}` read against `T'`, by the duplicate-determinant relations.
`jacobi_shift_eq` reads the sum `∑_n T'_n J_{M-n+1+τ}` as `∑_m ∂_i T_m J_{a+τ+1-m}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Finset

section Cutoff

variable {K : Type*} [CommRing K]

/-- The response part of one coarse orientation at cutoff `a₀`. -/
def respPart (a : ℕ → ℕ → K) (F : ℤ → K) (M a₀ : ℕ) : K :=
  ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
    a j k * (if a₀ ≤ k then F ((j : ℤ) + a₀ - k) else 0)

/-- The half-turn orientation of the response part is the opposite cutoff read in the original
indices: `[a₀ ≤ M - j]`. -/
theorem respPart_rotate_reindex (a ar : ℕ → ℕ → K) (F : ℤ → K) (M a₀ : ℕ)
    (har : ∀ j k, 1 ≤ j → j ≤ M → k < M → ar j k = a (M - k) (M - j)) :
    respPart ar F M a₀ = ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      a j k * (if j + a₀ ≤ M then F ((j : ℤ) + a₀ - k) else 0) := by
  unfold respPart
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (M - p.2, M - p.1)) (fun p => (M - p.2, M - p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨j, k⟩ := p
    simp only at h1 h2 h3 ⊢
    rw [har _ _ h1 h2 h3]
    congr 1
    by_cases hc : a₀ ≤ k
    · rw [if_pos hc, if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg hc, if_neg (by omega)]

/-- **The cutoff equation from the two orientations.**  If one coarse orientation of the wave sum
vanishes for the array `a` and for its half-turn `ar j k = a (M - k) (M - j)`, with the same
responses `F`, returned coefficients `R` and record variation `T'`, then
`∑_{j,k} a(j,k) ([k < a₀] - [M - a₀ < j]) F_{j-k+a₀} + ∑_n T'_n J_{M-n+1+τ} = 0`.  The hypotheses
`hcol`, `hrow` are the duplicate determinants of `a`. -/
theorem cutoff_of_orientations (a ar : ℕ → ℕ → K) (F : ℤ → K) (R T : ℕ → K) (M τ a₀ : ℕ)
    (hτ : τ ≤ 1)
    (har : ∀ j k, 1 ≤ j → j ≤ M → k < M → ar j k = a (M - k) (M - j))
    (hcol : ∀ k₀ < M, ∑ j ∈ Finset.Icc 1 M,
      a j k₀ * (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) j = 0)
    (hrow : ∀ j₀ ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      a j₀ k * (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) ((M : ℤ) - k) = 0)
    (E1 : respPart a F M a₀ + orientationSum a R T M τ false = 0)
    (E1r : respPart ar F M a₀ + orientationSum ar R T M τ false = 0) :
    ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
        a j k * (((if k < a₀ then 1 else 0) - (if M < j + a₀ then 1 else 0)) *
          F ((j : ℤ) + a₀ - k))
      + ∑ n ∈ Finset.range (M + 1), T n *
        jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + τ) = 0 := by
  have hR : ∀ l < 0, (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) l = 0 := by
    intro l hl
    simp only [show ¬ 1 ≤ l by omega, if_false]
  have hre := orientationSum_rotate_reindex a ar R T M τ har
  have hrp := respPart_rotate_reindex a ar F M a₀ har
  rw [hre, hrp] at E1r
  have h1 := orientationSum_eq a R T M τ false
  have h2 := orientationSum_eq a R T M τ true
  simp only [orientForm_false, orientForm_true] at h1 h2
  have h4 : ∀ n ∈ Finset.range (M + 1), T n *
      (baselineForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M τ n -
        rotBaselineForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M τ n) =
      -(T n * jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + τ)) := by
    intro n hn
    rw [baseline_sub_rot_eq_neg_jacobi a _ hR M τ n hτ (by simpa [Nat.lt_succ_iff] using hn)
      hcol hrow]
    ring
  have h5 : orientationSum a R T M τ false - orientationSum a R T M τ true =
      -∑ n ∈ Finset.range (M + 1), T n *
        jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + τ) := by
    rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← mul_sub]
    exact h4 n hn
  have h6 : respPart a F M a₀ - ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      a j k * (if j + a₀ ≤ M then F ((j : ℤ) + a₀ - k) else 0) =
      -∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
        a j k * (((if k < a₀ then 1 else 0) - (if M < j + a₀ then 1 else 0)) *
          F ((j : ℤ) + a₀ - k)) := by
    unfold respPart
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← mul_neg]
    congr 1
    by_cases c1 : a₀ ≤ k <;> by_cases c2 : j + a₀ ≤ M
    · simp [c1, c2, show ¬ k < a₀ by omega, show ¬ M < j + a₀ by omega]
    · simp [c1, c2, show ¬ k < a₀ by omega, show M < j + a₀ by omega]
    · simp [c1, c2, show k < a₀ by omega, show ¬ M < j + a₀ by omega]
    · simp [c1, c2, show k < a₀ by omega, show M < j + a₀ by omega]
  linear_combination -E1 + E1r + h5 + h6

/-- **The shifted record against the Jacobi currents.**  `T'_n = ∂ T_{n - (M-a)}` for `n ≥ M - a`
and zero below gives `∑_n T'_n J_{M-n+1+τ} = ∑_{m=0}^{a} ∂ T_m J_{a+τ+1-m}`, the variation of the
potential `S_a` with the currents held fixed. -/
theorem jacobi_shift_eq (Jf : ℕ → K) (Dt : ℕ → K) (M a τ : ℕ) (ha : a ≤ M) :
    ∑ n ∈ Finset.range (M + 1), (if M - a ≤ n then Dt (n - (M - a)) else 0) *
        Jf (M - n + 1 + τ)
      = ∑ m ∈ Finset.range (a + 1), Dt m * Jf (a - m + 1 + τ) := by
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n - (M - a)) (fun m => m + (M - a)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    congr 2
    omega

end Cutoff

end SkewRibbonRecognition.Comparison
