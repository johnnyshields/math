-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ClippedWaveColumns.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ClippedWaveColumns.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ClippedWaveColumns.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.DenWaves
import SkewRibbonRecognition.Comparison.ClippedRecord

/-!
# The support of a denominator wave below the unraised rows

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: "In the record `z^{kr} G_ε`, the wave column has label
`c = (M-a+k) r + g`.  It lies beyond `S = M r + v` exactly when `k ≥ a`, since `g > v`; otherwise
it is an actual fixed source column."

* `den_wave_column`: for a record index `y < a` the wave column `y r + (M - a) r + g` is the label
  of an actual fixed source column.
* `den_wave_beyond`: for `a ≤ y` the wave column exceeds `M r + v`.
* `waveG_shiftCoeff_coarse`: the wave never meets a coarse column of a shifted record.
* `fix_row_le`: every fixed row of the actual source is at most `M r + v`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

/-- A record index at least the cutoff puts the wave column beyond the source. -/
theorem den_wave_beyond (M r v a g y : ℕ) (hvg : v < g) (hya : a ≤ y) (haM : a ≤ M) :
    M * r + v < y * r + ((M - a) * r + g) := by
  have h : M * r ≤ y * r + (M - a) * r := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The wave column below the cutoff is an actual fixed source column.** -/
theorem den_wave_column {k' : ℕ} (M r v a g : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (haM : a ≤ M) (hvg : v < g)
    (hjc : ∃ c, g = C₀ c ∨ (g = r + C₀ c ∧ C₀ c ≤ v)) (y : ℕ) (hyM : y + 1 ≤ M)
    (hle : y * r + ((M - a) * r + g) ≤ M * r + v) :
    ∃ q : FixIdx M v B₀, q.1.1.val * r + C₀ q.1.2 = y * r + ((M - a) * r + g) := by
  have hya : y < a := by
    by_contra h
    have := den_wave_beyond M r v a g y hvg (by omega) haM
    omega
  obtain ⟨c₀, hc₀⟩ := hjc
  rcases hc₀ with hc | ⟨hc, hcv⟩
  · refine ⟨⟨(⟨y + (M - a), by omega⟩, c₀), Or.inl (by simp; omega)⟩, ?_⟩
    simp only
    rw [hc]; ring
  · refine ⟨⟨(⟨y + (M - a) + 1, by omega⟩, c₀), ?_⟩, ?_⟩
    · rcases Nat.lt_or_ge (y + (M - a) + 1) M with h | h
      · exact Or.inl h
      · exact Or.inr ((hlo c₀).mpr hcv)
    · simp only
      rw [hc]; ring

/-- Every fixed row of the actual source is at most `M r + v`. -/
theorem fix_row_le {k' : ℕ} (M r v : ℕ) (B₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (p : FixIdx M v B₀) : p.1.1.val * r + B₀ p.1.2 ≤ M * r + v := by
  have hp := p.1.1.isLt
  have hret := p.2
  have hb := hB p.1.2
  simp only [Retained] at hret
  rcases hret with h | h
  · have : (p.1.1.val + 1) * r ≤ M * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul] at this; omega
  · have : p.1.1.val * r ≤ M * r := Nat.mul_le_mul_right r (by omega)
    omega

section Wave

variable {L : Type*} [CommRing L] [Algebra ℚ L] {m : Type*} [DecidableEq m]

/-- **The wave never meets a coarse column of a shifted record.**  The wave column has phase
`C₀ c₀`, which is not the coarse phase `t`. -/
theorem waveG_shiftCoeff_coarse {k' : ℕ} (G₀ : L⟦X⟧) (M r v t a : ℕ) (C₀ : Fin k' → ℕ)
    (hC : ∀ c, C₀ c < r) (ht : t < r) (hCt : ∀ c, C₀ c ≠ t) (g : ℕ)
    (hjc : ∃ c, g = C₀ c ∨ (g = r + C₀ c ∧ C₀ c ≤ v)) (ky : m → ℕ)
    (hcoarse₀ : ∀ k₀ k, shiftCoeff G₀ (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (k₀ k : m) :
    shiftCoeff (waveG G₀ ((M - a) * r + g)) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0 := by
  obtain ⟨c₀, hc₀⟩ := hjc
  have h0 := hcoarse₀ k₀ k
  unfold shiftCoeff at h0 ⊢
  by_cases h1 : ky k₀ * r ≤ ky k * r + t
  · simp only [h1, ite_true] at h0 ⊢
    have hne : ky k * r + t - ky k₀ * r ≠ (M - a) * r + g := by
      intro hx
      have hkk : ky k₀ ≤ ky k := by
        by_contra hc
        have := Nat.mul_le_mul_right r (show ky k + 1 ≤ ky k₀ by omega)
        rw [add_mul, one_mul] at this
        omega
      have hmul : ky k₀ * r ≤ ky k * r := Nat.mul_le_mul_right r hkk
      have hmod : (ky k * r + t - ky k₀ * r) % r = t := by
        have : ky k * r + t - ky k₀ * r = (ky k - ky k₀) * r + t := by
          rw [Nat.sub_mul]; omega
        rw [this, Nat.mul_add_mod_of_lt ht]
      have hmod' : ((M - a) * r + g) % r = C₀ c₀ := by
        rcases hc₀ with hc | ⟨hc, _⟩
        · rw [hc, Nat.mul_add_mod_of_lt (hC c₀)]
        · rw [hc, ← add_assoc, show (M - a) * r + r = (M - a + 1) * r by ring,
            Nat.mul_add_mod_of_lt (hC c₀)]
      rw [hx, hmod'] at hmod
      exact hCt c₀ hmod
    rw [coeff_waveG, ite_eq_right_iff.mpr (fun h => absurd h hne), add_zero, h0]
    split_ifs <;> simp
  · have hk : k ≠ k₀ := by rintro rfl; omega
    simp [h1, hk]

end Wave

end SkewRibbonRecognition.Comparison
