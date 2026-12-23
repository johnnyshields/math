-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamArithmetic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamArithmetic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamArithmetic.lean (dependency closure of the cell admission)
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of two empty seams

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `lem:empty-seams`, `prop:empty-exit`), the number-theoretic steps.

* the exponents `i ≡ A⁻¹ (mod B)`, `j = (AB - B + 1 - iA)/B` satisfy `1 ≤ j < A` and
  `i p + j q = N - (B-1) g` for `p = A g`, `q = B g`, `N = A B g`;
* a column action on `μ A` rows' worth of cells exceeds the row bound: `μ A (B-1) + 1 > μ B`;
* two periods that are coprime and both divide an index make their product divide it.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The residue `i` with `1 ≤ i < B` and `A i ≡ 1 (mod B)` exists when `A, B` are coprime and
`B ≥ 2`. -/
theorem exists_inverse_residue {A B : ℕ} (hAB : Nat.Coprime A B) (hB : 2 ≤ B) :
    ∃ i, 1 ≤ i ∧ i < B ∧ A * i % B = 1 := by
  obtain ⟨m, hm, hmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hAB (by omega : 1 < B)
  refine ⟨m, ?_, hm, hmod⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp at hmod
  · exact h

/-- The cofactor `j` for the annihilator index `i p + j q = N - (B-1) g`. -/
theorem exists_cofactor {A B : ℕ} (hAB : Nat.Coprime A B) (hB : 2 ≤ B) (hA : B < A) :
    ∃ i j, 1 ≤ i ∧ i < B ∧ 1 ≤ j ∧ j < A ∧ i * A + j * B + (B - 1) = A * B := by
  obtain ⟨i, hi1, hiB, hmod⟩ := exists_inverse_residue hAB hB
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  obtain ⟨q, hdm⟩ : ∃ q, (b + 1) * q + 1 = A * i := by
    have hdm := Nat.div_add_mod (A * i) (b + 1)
    rw [hmod] at hdm
    exact ⟨_, hdm⟩
  have hib : i ≤ b := by omega
  have hAi : A * i ≤ A * b := Nat.mul_le_mul_left _ hib
  have hqA : q + 2 ≤ A := by
    by_contra hc
    have h1 : (b + 1) * A ≤ (b + 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  refine ⟨i, A - 1 - q, hi1, hiB, by omega, by omega, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, A = q + 2 + k := ⟨A - (q + 2), by omega⟩
  have : A - 1 - q = k + 1 := by omega
  rw [this]
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- With `p = A g`, `q = B g`, `N = A B g`, the index `i p + j q` equals `N - (B-1) g`. -/
theorem index_eq {A B g i j : ℕ} (h : i * A + j * B + (B - 1) = A * B) :
    i * (A * g) + j * (B * g) + (B - 1) * g = A * B * g := by
  have := congrArg (· * g) h
  simp only [add_mul] at this
  nlinarith

/-- A column action gives strictly more rows than a row action allows. -/
theorem column_rows_gt {A B μ : ℕ} (hB : 2 ≤ B) (hA : B < A) :
    μ * B < μ * A * (B - 1) + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : b + 1 < A := hA
  have : (b + 1) ≤ A * b := by nlinarith
  nlinarith

/-- Coprime periods dividing an index make their product divide it. -/
theorem mul_dvd_of_coprime {A B n : ℕ} (hAB : Nat.Coprime A B) (hA : A ∣ n) (hB : B ∣ n) :
    A * B ∣ n :=
  hAB.mul_dvd_of_dvd_of_dvd hA hB

/-- **Integer parameters of two empty seams** (`lem:empty-seams`): from `p M = q J` with
`p = A g`, `q = B g` coprime quotients, and the area law `n = M e = J u`, there are `μ, ℓ ≥ 1` with
`M = μ B`, `J = μ A`, `N = μ A B g`, `e = A ℓ`, `u = B ℓ`, `n = μ A B ℓ`. -/
theorem empty_seams_integers {A B g M J e u n : ℕ} (hAB : Nat.Coprime A B) (hg : 0 < g)
    (hM : 0 < M) (hn : 0 < n) (hN : A * g * M = B * g * J) (hnD : n = M * e) (hnC : n = J * u) :
    ∃ μ ℓ : ℕ, 1 ≤ μ ∧ 1 ≤ ℓ ∧ M = μ * B ∧ J = μ * A ∧ A * g * M = μ * A * B * g ∧
      e = A * ℓ ∧ u = B * ℓ ∧ n = μ * A * B * ℓ := by
  have h1 : A * M = B * J := by
    have : g * (A * M) = g * (B * J) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hBM : B ∣ M := hAB.symm.dvd_of_dvd_mul_left (⟨J, h1⟩ : B ∣ A * M)
  obtain ⟨μ, hμ⟩ := hBM
  have hBpos : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at h1; omega
    · exact h
  have hJ : J = μ * A := by
    have : B * J = B * (μ * A) := by rw [← h1, hμ]; ring
    exact Nat.eq_of_mul_eq_mul_left hBpos this
  have hμpos : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · subst h; simp at hμ; omega
    · exact h
  have h2 : B * e = A * u := by
    have : μ * (B * e) = μ * (A * u) := by
      calc μ * (B * e) = M * e := by rw [hμ]; ring
        _ = J * u := by rw [← hnD, hnC]
        _ = μ * (A * u) := by rw [hJ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hAe : A ∣ e := hAB.dvd_of_dvd_mul_left (⟨u, h2⟩ : A ∣ B * e)
  obtain ⟨ℓ, hℓ⟩ := hAe
  have hApos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at hJ; subst hJ; simp at hnC; omega
    · exact h
  have hu : u = B * ℓ := by
    have : A * u = A * (B * ℓ) := by rw [← h2, hℓ]; ring
    exact Nat.eq_of_mul_eq_mul_left hApos this
  have hℓpos : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; simp at hℓ; subst hℓ; simp at hnD; omega
    · exact h
  refine ⟨μ, ℓ, hμpos, hℓpos, by rw [hμ]; ring, hJ, ?_, hℓ, hu, ?_⟩
  · rw [hμ]; ring
  · rw [hnD, hμ, hℓ]; ring

end SkewRibbonPeriod
