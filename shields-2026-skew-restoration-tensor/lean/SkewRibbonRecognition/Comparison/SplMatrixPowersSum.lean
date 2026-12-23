-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplMatrixPowersSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplMatrixPowersSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplMatrixPowersSum.lean (dependency closure of the cell admission)
import Mathlib

/-!
# From the boundary identity to the sum equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: with the boundary
entries \(L_D=\kappa\,c_{M-D}\) and \(R^{bd}_D=\kappa\,g_{M-D}\) (\(c = C - C'\), \(g = G - G'\)
read off the coframe coefficients) and the coefficients \(\rho_k=[u^k]R(u)^p\) of a series with
\(\rho_0\ne0\), the identity
\[
 \rho_0 (L_d + R^{bd}_d) + \sum_{D>d}\rho_{D-d}\,L_D = 0,\qquad 1\le d\le M-1,
\]
is, after dividing by \(\kappa\rho_0\), the equation
\(g_m + \sum_{k<m}(\rho_k/\rho_0)\,c_{m-k}=0\) for \(1\le m\le M-1\): the degree-\(m\) coefficient of
\(G - G' + \bar H\,(C - C')\) with \(\bar H=\sum_k(\rho_k/\rho_0)z^k\) (`sum_equation_of_boundary`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [Field K]

/-- **The boundary identity gives the sum equation.** -/
theorem sum_equation_of_boundary (M : ℕ) (κ : K) (hκ : κ ≠ 0) (rho : ℕ → K) (hρ : rho 0 ≠ 0)
    (c g : ℕ → K)
    (hA : ∀ d, 1 ≤ d → d ≤ M - 1 →
      rho 0 * (κ * c (M - d) + κ * g (M - d))
        + ∑ D ∈ Finset.Ioo d M, rho (D - d) * (κ * c (M - D)) = 0)
    (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M - 1) :
    g m + ∑ k ∈ Finset.range m, (rho k / rho 0) * c (m - k) = 0 := by
  have h := hA (M - m) (by omega) (by omega)
  have e : M - (M - m) = m := by omega
  rw [e] at h
  -- reindex D = M - m + k, k = 1, ..., m - 1
  have hsum : ∑ D ∈ Finset.Ioo (M - m) M, rho (D - (M - m)) * (κ * c (M - D))
      = κ * ∑ k ∈ Finset.Ico 1 m, rho k * c (m - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun D => D - (M - m)) (fun k => k + (M - m)) ?_ ?_ ?_ ?_ ?_
    · intro D hD; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hD ⊢; omega
    · intro k hk; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hk ⊢; omega
    · intro D hD; simp only [Finset.mem_Ioo] at hD; omega
    · intro k hk; simp
    · intro D hD
      simp only [Finset.mem_Ioo] at hD
      have : m - (D - (M - m)) = M - D := by omega
      rw [this]; ring
  rw [hsum] at h
  have hr : ∑ k ∈ Finset.range m, (rho k / rho 0) * c (m - k)
      = c m + ∑ k ∈ Finset.Ico 1 m, (rho k / rho 0) * c (m - k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [div_self hρ]
  rw [hr]
  have hdiv : ∑ k ∈ Finset.Ico 1 m, (rho k / rho 0) * c (m - k)
      = (∑ k ∈ Finset.Ico 1 m, rho k * c (m - k)) / rho 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdiv]
  set S := ∑ k ∈ Finset.Ico 1 m, rho k * c (m - k) with hS
  have h2 : rho 0 * (c m + g m) + S = 0 := by
    apply mul_left_cancel₀ hκ
    linear_combination h
  have h3 : g m + (c m + S / rho 0) = (rho 0 * (c m + g m) + S) / rho 0 := by
    field_simp
    ring
  rw [h3, h2, zero_div]
