-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed5Zero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed5Zero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed5Zero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Zero
import SkewRibbonRecognition.Comparison.LandingStageC2Whole
import SkewRibbonRecognition.Comparison.LandingMixed3Fine

/-!
# The mixed neutral order `F_0` is outside independent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`) and
`app:first-responses`: at order zero the fixed symbol of a mixed finer is the constant matrix
`D_0 = (h_{B_b - C_c})` on the rows `X_W ⊔ B_-` and the columns `(Y_W \ {t}) ∪ {s} ⊔ C_-`.  It is
block lower triangular for the splitting at the width `v`, and so is its inverse, so the record
`ℓ = e_σ^T D_0^{-1}` of the contact column `σ ≤ v` has zero private part and a derivation killing the
letters `h_m`, `m ≤ v`, kills it.  Hence the order-zero response of either kind is independent of
every outside coordinate (`der_coeffZ_zero_mixedKindF`, `fineMixedF_zero_outside`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Zero

variable {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ}
  {h : ℤ → K} {v : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem coeff_zero_mixedEll (r : ℕ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) :
    PowerSeries.constantCoeff (mixedEll h r B₀ C₀ σ b) = (fixedConst h B₀ C₀)⁻¹ σ b := by
  have hinv := map_nonsing_inv (PowerSeries.constantCoeff (R := K)) (fixedBlock h r B₀ C₀) hD
  rw [map_fixedBlock_constantCoeff] at hinv
  unfold mixedEll
  rw [← hinv]
  rfl

/-- The order-zero record of a low contact row vanishes at the high rows. -/
theorem coeff_zero_mixedEll_high (r : ℕ) (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k)
    (hσ : B₀ σ ≤ v) (hb : ¬ B₀ b ≤ v) :
    PowerSeries.constantCoeff (mixedEll h r B₀ C₀ σ b) = 0 := by
  have hD0 := isUnit_fixedConst h r B₀ C₀ hD
  haveI := Matrix.invertibleOfIsUnitDet _ hD0
  have hbt := Matrix.blockTriangular_inv_of_blockTriangular
    (fixedConst_blockTriangular h v B₀ C₀ hneg hv hlo)
  rw [coeff_zero_mixedEll r hD]
  exact hbt (i := σ) (j := b) (by simp [hσ, hb])

/-- A derivation killing the letters `h_m`, `m ≤ v`, kills the order-zero record of a low contact
row. -/
theorem der_coeff_zero_mixedEll (d : Derivation ℚ K K) (r : ℕ)
    (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v) (hz : ∀ m, m ≤ v → d (h m) = 0)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hC0 : ∀ c, 0 ≤ C₀ c)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) (hσ : B₀ σ ≤ v) :
    d (PowerSeries.constantCoeff (mixedEll h r B₀ C₀ σ b)) = 0 := by
  have hD0 := isUnit_fixedConst h r B₀ C₀ hD
  haveI := Matrix.invertibleOfIsUnitDet _ hD0
  have hbt := Matrix.blockTriangular_inv_of_blockTriangular
    (fixedConst_blockTriangular h v B₀ C₀ hneg hv hlo)
  set M := (fixedConst h B₀ C₀)⁻¹ with hM
  have hdD : ∀ x y, B₀ x ≤ v → d (fixedConst h B₀ C₀ x y) = 0 := fun x y hx => by
    simp only [fixedConst, Matrix.of_apply]
    exact hz _ (by have := hC0 y; omega)
  rw [coeff_zero_mixedEll r hD]
  have := derivation_inv d (fixedConst h B₀ C₀) hD0
  have h1 : derMatrix d M σ b = d (M σ b) := rfl
  rw [← h1, hM, this]
  simp only [Matrix.neg_apply, Matrix.mul_apply]
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun y _ => ?_
  have : ∀ x, M σ x * derMatrix d (fixedConst h B₀ C₀) x y = 0 := by
    intro x
    by_cases hx : B₀ x ≤ v
    · simp only [derMatrix, Matrix.map_apply]; rw [hdD x y hx, mul_zero]
    · rw [hbt (i := σ) (j := x) (by simp [hσ, hx]), zero_mul]
  rw [Finset.sum_eq_zero fun x _ => this x, zero_mul]

/-- **The mixed response of either kind at order zero is independent of a derivation killing the
low letters.** -/
theorem der_coeffZ_zero_mixedKindF (d : Derivation ℚ K K) (r : ℕ)
    (hneg : ∀ m, m < 0 → h m = 0) (hv : 0 ≤ v) (hz : ∀ m, m ≤ v → d (h m) = 0)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hC0 : ∀ c, 0 ≤ C₀ c)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (hσ : B₀ σ ≤ v) (κ : Bool) (δ i : ℤ)
    (hi : κ = false → 0 ≤ i - δ) :
    d (coeffZ 0 (mixedKindF κ h r B₀ C₀ σ δ i)) = 0 := by
  classical
  have h0 : ∀ f : K⟦X⟧, coeffZ 0 f = PowerSeries.constantCoeff f := fun f => by
    simp [coeffZ]
  rw [h0]
  cases κ
  · have hx := hi rfl
    simp only [mixedKindF, Bool.false_eq_true, ite_false, mixedFG, mixedTheta, map_neg, map_sum,
      map_mul, Derivation.leibniz, smul_eq_mul]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hr0 : PowerSeries.constantCoeff (respSeries h r (B₀ x - (i - δ))) = h (B₀ x - (i - δ)) := by
      simp [respSeries]
    rw [hr0, der_coeff_zero_mixedEll d r hneg hv hz hlo hC0 hD σ x hσ, mul_zero, add_zero]
    by_cases hbx : B₀ x ≤ v
    · rw [hz _ (by omega), mul_zero]
    · rw [coeff_zero_mixedEll_high r hneg hv hlo hD σ x hσ hbx, zero_mul]
  · simp only [mixedKindF, ite_true, mixedFP]
    split_ifs with hb
    · exact der_coeff_zero_mixedEll d r hneg hv hz hlo hC0 hD σ _ hσ
    · simp

end Zero

section Fine

variable {L : LandingData}

/-- **`F_0` of the fine mixed chart is independent of every outside coordinate.** -/
theorem fineMixedF_zero_outside (t r : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (hlo : ∀ b, B₀ b ≤ L.μ.width ↔ C₀ b ≤ L.μ.width) (hC0 : ∀ c, 0 ≤ C₀ c)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (hσ : B₀ σ ≤ L.μ.width)
    (hin : ∀ o : OutIn L, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (o j : OutIn L) :
    letI : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
    partialField (inFine L j) (fineMixedF L t r δ B₀ C₀ σ 0 o) = 0 := by
  letI : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  exact der_coeffZ_zero_mixedKindF (partialField (inFine L j)) r
    (fun m hm => alphabet_neg _ hm) (Int.natCast_nonneg _)
    (fun m hm => partialField_alphabet_outside j m hm) hlo hC0 hD σ hσ _ δ _
    (fun hk => hin o (by simpa using hk))

end Fine

end SkewRibbonRecognition.Comparison
