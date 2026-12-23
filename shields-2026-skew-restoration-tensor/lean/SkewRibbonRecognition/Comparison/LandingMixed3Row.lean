-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed3Row.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed3Row.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed3Row.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.RowRecordSection
import SkewRibbonRecognition.Comparison.ReturnedChart
import SkewRibbonRecognition.Comparison.PulseVariation
import SkewRibbonRecognition.Comparison.DenominatorCrossing

/-!
# The row record of the mixed square baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` (mixed case) and the
response series before `ph:finite-block`: for a mixed finer the inverse of the square baseline
sends the column `k r + t` to the `j r + s` coefficient `R_{j-k}`, and the responses are read from
`ℓ = e_s^T D_s^{-1}`.

The fixed rows and baseline columns of the actual source are indexed by `FixIdx M v B₀`; the
baseline column list `C₀` contains the contact `s` at the position `σ`.  The coarse row `j` of the
mixed compression selects the baseline column `j r + s`, that is the index `(j, σ)`.

* `mixedCoarseRow`: the selection of the baseline columns `j r + s`.
* `mixed_rowRecord`: the row `(j, σ)` of the inverse of the actual baseline matrix, at the fixed
  row `j' r + b`, is `[u^{j - j'}] ℓ_b` for `j' ≤ j` and zero otherwise.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Row

variable {K : Type*} [CommRing K] {k : ℕ}

/-- The selection of the baseline columns `j r + s`: coarse row `j` picks the index `(j, σ)`. -/
def mixedCoarseRow (M v : ℕ) (B₀ : Fin k → ℕ) (σ : Fin k) :
    Matrix (Fin (M + 1)) (FixIdx M v B₀) K :=
  Matrix.of fun j q => if q.1 = (j, σ) then 1 else 0

/-- The symbol selecting the contact column. -/
noncomputable def selectSymbol (σ : Fin k) : Matrix Unit (Fin k) K⟦X⟧ :=
  Matrix.of fun _ c => if c = σ then 1 else 0

/-- **The row record of the mixed square baseline.**  With `det D(u)` and the actual baseline matrix
invertible, the row `(j, σ)` of the inverse of the actual baseline, at the fixed row `j' r + b`, is
`[u^{j - j'}] ℓ_b` for `j' ≤ j` and zero otherwise, `ℓ = e_σ^T D⁻¹` (`mixedEll`). -/
theorem mixed_rowRecord (H : K⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k → ℕ) (σ : Fin k)
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hDp : IsUnit (actualFixed H M r v B₀ C₀).det) (j : Fin (M + 1)) (p : FixIdx M v B₀) :
    (mixedCoarseRow (K := K) M v B₀ σ * (actualFixed H M r v B₀ C₀)⁻¹) j p
      = if p.1.1 ≤ j then
          coeff (j.val - p.1.1.val) (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ p.1.2)
        else 0 := by
  classical
  set h := alphabet H
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  set D := fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set ρ : Matrix Unit (Fin k) K⟦X⟧ := selectSymbol σ
  set Bf : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin k) K :=
    (toeplitzSection (M + 1) ρ).submatrix (fun j => (j, ())) id
  set Df := toeplitzSection (M + 1) D
  have hBp : mixedCoarseRow (K := K) M v B₀ σ = Bf.submatrix id Subtype.val := by
    ext j ⟨⟨j₂, c⟩, hq⟩
    simp only [mixedCoarseRow, Bf, ρ, selectSymbol, submatrix_apply, id,
      toeplitzSection_apply, of_apply]
    have hiff : (j₂ ≤ j ∧ j.val - j₂.val = 0) ↔ j₂ = j := by
      constructor
      · rintro ⟨h1, h2⟩
        exact Fin.ext (by rw [Fin.le_def] at h1; omega)
      · rintro rfl; simp
    by_cases hc : c = σ
    · subst hc
      by_cases hj : j₂ = j
      · subst hj; simp
      · have : ¬ (j₂ ≤ j ∧ j.val - j₂.val = 0) := fun h => hj (hiff.mp h)
        by_cases h1 : j₂ ≤ j
        · have h2 : ¬ j.val - j₂.val = 0 := fun h2 => this ⟨h1, h2⟩
          simp [hj, h1, coeff_one, h2]
        · simp [hj, h1]
    · simp [hc]
  have hDp' : actualFixed H M r v B₀ C₀ = Df.submatrix Subtype.val Subtype.val := by
    ext ⟨⟨j₁, b⟩, hp⟩ ⟨⟨j₂, c⟩, hq⟩
    simp only [actualFixed, Df, D, submatrix_apply, toeplitzSection_apply, fixedBlock, of_apply]
    rw [section_entry h hneg _ r ((B₀ b : ℤ) - C₀ c)
      (by have := hC c; have := hB b; omega), hEntry_eq_alphabet]
    congr 1; push_cast; ring
  have hDfu : IsUnit Df.det := by
    have hinv : Df * toeplitzSection (M + 1) D⁻¹ = 1 := by
      rw [← toeplitzSection_mul, Matrix.mul_nonsing_inv _ hDu, toeplitzSection_one]
    exact (Matrix.isUnit_det_of_right_inverse hinv)
  have hzeroD : ∀ p q, Retained M v B₀ p → ¬Retained M v B₀ q → Df p q = 0 := by
    rintro ⟨j₁, b⟩ ⟨j₂, c⟩ hp hq
    simp only [Retained, not_or, not_lt, not_le] at hp hq
    simp only [Df, D, toeplitzSection_apply, fixedBlock, of_apply]
    split_ifs with hle
    · rw [Fin.le_def] at hle
      have hj₁ : j₁.val = M := by have := j₁.isLt; omega
      have hj₂ : j₂.val = M := by have := j₂.isLt; omega
      rw [show j₁.val - j₂.val = 0 by omega, coeff_zero_eq_constantCoeff_apply]
      simp only [respSeries, PowerSeries.constantCoeff_mk, Nat.cast_zero, zero_mul, zero_add]
      refine hneg _ ?_
      have hc : v < C₀ c := by
        by_contra hh; have := (hlo c).mpr (by omega); omega
      rcases hp with hp | hp
      · omega
      · omega
    · rfl
  have hzeroB : ∀ j q, ¬Retained M v B₀ q → Bf j q = 0 := by
    rintro j ⟨j₂, c⟩ hq
    simp only [Retained, not_or, not_lt, not_le] at hq
    simp only [Bf, ρ, selectSymbol, submatrix_apply, id]
    rw [toeplitzSection_apply]
    by_cases hc : c = σ
    · exfalso
      have := (hlo c).mpr (by rw [hc]; exact hσ)
      omega
    · simp [hc]
  rw [hBp, hDp', mul_inv_submatrix_of_zero (Retained M v B₀) Bf Df hzeroD hzeroB hDfu
    (hDp' ▸ hDp) j p]
  simp only [Bf, Df]
  rw [← Matrix.submatrix_id_id (toeplitzSection (M + 1) D)⁻¹, ← Matrix.submatrix_mul _ _ _ id
    _ Function.bijective_id, toeplitzSection_rowRecord (M + 1) ρ D hDu, submatrix_apply,
    toeplitzSection_apply]
  simp only [id, ρ, selectSymbol, mixedEll, Matrix.mul_apply, of_apply]
  rw [Finset.sum_eq_single σ (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp
  rfl

/-- **The mixed record vanishes at `u = 0` above the width.**  `[u⁰] ℓ_b = 0` at every native row
`b > v`: the dropped rows of the partial end block carry no record. -/
theorem mixedEll_coeff_zero_of_high (H : K⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k → ℕ) (σ : Fin k)
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hDp : IsUnit (actualFixed H M r v B₀ C₀).det) (b : Fin k) (hb : v < B₀ b) :
    coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ b) = 0 := by
  classical
  set h := alphabet H
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  set D := fixedBlock h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set ρ : Matrix Unit (Fin k) K⟦X⟧ := selectSymbol σ
  set Bf : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin k) K :=
    (toeplitzSection (M + 1) ρ).submatrix (fun j => (j, ())) id
  set Df := toeplitzSection (M + 1) D
  have hDp' : actualFixed H M r v B₀ C₀ = Df.submatrix Subtype.val Subtype.val := by
    ext ⟨⟨j₁, b⟩, hp⟩ ⟨⟨j₂, c⟩, hq⟩
    simp only [actualFixed, Df, D, submatrix_apply, toeplitzSection_apply, fixedBlock, of_apply]
    rw [section_entry h hneg _ r ((B₀ b : ℤ) - C₀ c)
      (by have := hC c; have := hB b; omega), hEntry_eq_alphabet]
    congr 1; push_cast; ring
  have hDfu : IsUnit Df.det := by
    have hinv : Df * toeplitzSection (M + 1) D⁻¹ = 1 := by
      rw [← toeplitzSection_mul, Matrix.mul_nonsing_inv _ hDu, toeplitzSection_one]
    exact (Matrix.isUnit_det_of_right_inverse hinv)
  have hzeroD : ∀ p q, Retained M v B₀ p → ¬Retained M v B₀ q → Df p q = 0 := by
    rintro ⟨j₁, b⟩ ⟨j₂, c⟩ hp hq
    simp only [Retained, not_or, not_lt, not_le] at hp hq
    simp only [Df, D, toeplitzSection_apply, fixedBlock, of_apply]
    split_ifs with hle
    · rw [Fin.le_def] at hle
      have hj₁ : j₁.val = M := by have := j₁.isLt; omega
      have hj₂ : j₂.val = M := by have := j₂.isLt; omega
      rw [show j₁.val - j₂.val = 0 by omega, coeff_zero_eq_constantCoeff_apply]
      simp only [respSeries, PowerSeries.constantCoeff_mk, Nat.cast_zero, zero_mul, zero_add]
      refine hneg _ ?_
      have hc : v < C₀ c := by
        by_contra hh; have := (hlo c).mpr (by omega); omega
      rcases hp with hp | hp
      · omega
      · omega
    · rfl
  have hzeroB : ∀ j q, ¬Retained M v B₀ q → Bf j q = 0 := by
    rintro j ⟨j₂, c⟩ hq
    simp only [Retained, not_or, not_lt, not_le] at hq
    simp only [Bf, ρ, selectSymbol, submatrix_apply, id]
    rw [toeplitzSection_apply]
    by_cases hc : c = σ
    · exfalso
      have := (hlo c).mpr (by rw [hc]; exact hσ)
      omega
    · simp [hc]
  have hz := mul_inv_apply_eq_zero_of_not (Retained M v B₀) Bf Df hzeroD hzeroB hDfu
    (hDp' ▸ hDp) (Fin.last M) (Fin.last M, b)
    (by simp only [Retained, Fin.val_last, lt_self_iff_false, false_or, not_le]; exact hb)
  simp only [Bf, Df] at hz
  rw [← Matrix.submatrix_id_id (toeplitzSection (M + 1) D)⁻¹, ← Matrix.submatrix_mul _ _ _ id
    _ Function.bijective_id, toeplitzSection_rowRecord (M + 1) ρ D hDu, submatrix_apply,
    toeplitzSection_apply] at hz
  simp only [id, le_refl, ite_true, Nat.sub_self] at hz
  simp only [id, ρ, selectSymbol, Matrix.mul_apply, of_apply] at hz
  rw [Finset.sum_eq_single σ (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]
    at hz
  simpa [mixedEll] using hz

end Row

end SkewRibbonRecognition.Comparison
