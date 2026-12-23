/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCompanion.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairFirstRow
import SkewRestorationClock.Compensation.Comp2AffineLine
import SkewRestorationClock.Compensation.Comp2PairSource

/-!
# `lem:native-pair`: the companion head lies on the native affine line

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The two native choices ... differ only in this matrix unit in the
two-sided normalization", "Subtraction leaves the companion on the native affine line, so
`eq:flags` identifies it too."

* `cornerUnit`, `eq_corner_of_off_support`: a matrix supported on the first row and on the last
  column is a multiple of the corner unit.
* `kBlock`: the matrix `M_{1/U} L M_{1/U'}` of a window.
* `kBlock_diff_corner`: two windows, each equal to the same first window block plus a gauge column
  times a row, and whose turns are equal to the same turned first window block plus a gauge column
  times a row, have `K`-matrices differing by a multiple of the corner unit.
* `companion_native_alg`: a padded inverse whose `K`-matrix differs from that of one native choice
  by a multiple of the corner unit is one of the two native choices.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewAreaInduction SkewGluing

section Corner

variable {w : ℕ}

/-- **The corner unit** `E_{0w}`. -/
noncomputable def cornerUnit (w : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField :=
  Matrix.single 0 (Fin.last w) 1

/-- **A matrix supported on the first row and on the last column is a multiple of the corner
unit.** -/
theorem eq_corner_of_off_support {X : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (hrow : ∀ i j, i ≠ 0 → X i j = 0) (hcol : ∀ i j, j ≠ Fin.last w → X i j = 0) :
    X = X 0 (Fin.last w) • cornerUnit w := by
  ext i j
  by_cases hi : i = 0
  · by_cases hj : j = Fin.last w
    · subst hi; subst hj
      simp [cornerUnit]
    · rw [hcol i j hj]
      simp only [cornerUnit, Matrix.smul_apply, Matrix.single_apply]
      rw [if_neg (fun h => hj h.2.symm)]
      simp
  · rw [hrow i j hi]
    simp only [cornerUnit, Matrix.smul_apply, Matrix.single_apply]
    rw [if_neg (fun h => hi h.1.symm)]
    simp

/-- **The matrix `M_{1/U} L M_{1/U'}`** of a window block. -/
noncomputable def kBlock (w : ℕ) (U U' : PhysicalCoframeField⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField :=
  mulMat w U⁻¹ * L * mulMat w U'⁻¹

theorem kBlock_antiT {w : ℕ} (U U' : PhysicalCoframeField⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    antiT (kBlock w U U' L) = kBlock w U' U (antiT L) := by
  unfold kBlock
  rw [antiT_kMatrix]

/-- A gauge column times a row has zero `K`-matrix below the first row. -/
theorem kBlock_gaugeCol_row {U U' : PhysicalCoframeField⟦X⟧} (hU : PowerSeries.constantCoeff U ≠ 0)
    (g : Fin (w + 1) → PhysicalCoframeField) {i : Fin (w + 1)} (hi : i ≠ 0) (j : Fin (w + 1)) :
    kBlock w U U' (Matrix.vecMulVec (coeffVec w U) g) i j = 0 := by
  have := kMatrix_firstRow (U' := U') hU (L := Matrix.vecMulVec (coeffVec w U) g) (LA := 0) g
    (by rw [zero_add]) hi j
  unfold kBlock
  rw [this]
  simp

theorem antiT_sub_ring {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R) :
    antiT (A - B) = antiT A - antiT B := by
  ext i j; simp [antiT_apply]

/-- **The `K`-matrices of two windows with the same first-window comparison blocks differ by a
multiple of the corner unit.**  `F` and `Y` are the windows; `FA`, `FAt` the first window blocks of
the two readings; `V, V'` and `U, U'` the gauges of the two sides, agreeing through degree `w`. -/
theorem kBlock_diff_corner {V V' U U' : PhysicalCoframeField⟦X⟧}
    (hV : PowerSeries.constantCoeff V ≠ 0) (hV' : PowerSeries.constantCoeff V' ≠ 0)
    (hU : PowerSeries.constantCoeff U ≠ 0) (hU' : PowerSeries.constantCoeff U' ≠ 0)
    (hVU : ∀ n ≤ w, PowerSeries.coeff n V = PowerSeries.coeff n U)
    (hVU' : ∀ n ≤ w, PowerSeries.coeff n V' = PowerSeries.coeff n U')
    {F Y FA FAt : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (g g' h h' : Fin (w + 1) → PhysicalCoframeField)
    (hF : F = FA + Matrix.vecMulVec (coeffVec w V) g)
    (hFt : antiT F = FAt + Matrix.vecMulVec (coeffVec w V') g')
    (hY : Y = FA + Matrix.vecMulVec (coeffVec w U) h)
    (hYt : antiT Y = FAt + Matrix.vecMulVec (coeffVec w U') h') :
    ∃ c : PhysicalCoframeField, kBlock w V V' F - kBlock w U U' Y = c • cornerUnit w := by
  have hmU : mulMat w U⁻¹ = mulMat w V⁻¹ := by
    rw [mulMat_inv_eq hU, mulMat_inv_eq hV, mulMat_congr (f := U) (g := V)
      (fun n hn => (hVU n hn).symm)]
  have hmU' : mulMat w U'⁻¹ = mulMat w V'⁻¹ := by
    rw [mulMat_inv_eq hU', mulMat_inv_eq hV', mulMat_congr (f := U') (g := V')
      (fun n hn => (hVU' n hn).symm)]
  have hcU : coeffVec w U = coeffVec w V := (coeffVec_ext hVU).symm
  have hcU' : coeffVec w U' = coeffVec w V' := (coeffVec_ext hVU').symm
  set Δ := kBlock w V V' F - kBlock w U U' Y with hΔ
  have hkU : kBlock w U U' Y = kBlock w V V' Y := by
    unfold kBlock; rw [hmU, hmU']
  have hD : F - Y = Matrix.vecMulVec (coeffVec w V) (g - h) := by
    rw [hF, hY, hcU, Matrix.vecMulVec_sub]
    abel
  have hDt : antiT F - antiT Y = Matrix.vecMulVec (coeffVec w V') (g' - h') := by
    rw [hFt, hYt, hcU', Matrix.vecMulVec_sub]
    abel
  have hΔ' : Δ = kBlock w V V' (F - Y) := by
    rw [hΔ, hkU]; unfold kBlock
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hrow : ∀ i j, i ≠ 0 → Δ i j = 0 := by
    intro i j hi
    rw [hΔ', hD]
    exact kBlock_gaugeCol_row hV _ hi j
  have hcol : ∀ i j, j ≠ Fin.last w → Δ i j = 0 := by
    intro i j hj
    have hj' : j.rev ≠ 0 := by
      intro h0; apply hj; simpa using congrArg Fin.rev h0
    have e1 : Δ i j = antiT Δ j.rev i.rev := by simp [antiT_apply]
    have e2 : antiT Δ = kBlock w V' V (Matrix.vecMulVec (coeffVec w V') (g' - h')) := by
      rw [hΔ', kBlock_antiT, antiT_sub_ring, hDt]
    rw [e1, e2]
    exact kBlock_gaugeCol_row hV' _ hj' _
  exact ⟨Δ 0 (Fin.last w), eq_corner_of_off_support hrow hcol⟩

end Corner

section Line

variable {w : ℕ}

/-- Padded inverses of one matrix with different flags are different. -/
theorem ne_of_flags_ne {M Z Z' : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {C₀ I₀ C₁ I₁ : Finset (Fin (w + 1))} (h₀ : IsPaddedInverse M Z C₀ I₀)
    (h₁ : IsPaddedInverse M Z' C₁ I₁) (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁) : Z ≠ Z' := by
  intro hZ
  subst hZ
  rcases hne with hC | hI
  · apply hC; ext j
    have e0 := h₀.flags_left j
    have e1 := h₁.flags_left j
    have : ((if j ∈ C₀ then (1 : PhysicalCoframeField) else 0)) = (if j ∈ C₁ then 1 else 0) := by
      rw [← e0, ← e1]
    by_cases a : j ∈ C₀ <;> by_cases b : j ∈ C₁ <;> simp [a, b] at this ⊢
  · apply hI; ext j
    have e0 := h₀.flags_right j
    have e1 := h₁.flags_right j
    have : ((if j ∈ I₀ then (1 : PhysicalCoframeField) else 0)) = (if j ∈ I₁ then 1 else 0) := by
      rw [← e0, ← e1]
    by_cases a : j ∈ I₀ <;> by_cases b : j ∈ I₁ <;> simp [a, b] at this ⊢

theorem kBlock_injective {V V' : PhysicalCoframeField⟦X⟧} (hV : PowerSeries.constantCoeff V ≠ 0)
    (hV' : PowerSeries.constantCoeff V' ≠ 0)
    {A B : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (h : kBlock w V V' A = kBlock w V V' B) : A = B := by
  have e : ∀ Q : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
      mulMat w V * kBlock w V V' Q * mulMat w V' = Q := by
    intro Q
    unfold kBlock
    calc mulMat w V * (mulMat w V⁻¹ * Q * mulMat w V'⁻¹) * mulMat w V'
        = (mulMat w V * mulMat w V⁻¹) * Q * (mulMat w V'⁻¹ * mulMat w V') := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [mulMat_mul_inv hV, mulMat_inv_mul hV', Matrix.one_mul, Matrix.mul_one]
  rw [← e A, ← e B, h]

/-- **`lem:native-pair`, the companion step.**  A padded inverse `H` of `M` whose `K`-matrix differs
from that of the native choice `Z` by a multiple of the corner unit, where the other native choice
`Z'` has flags different from those of `Z` and a `K`-matrix differing from that of `Z` by a multiple
of the corner unit, is `Z` or `Z'`. -/
theorem companion_native_alg
    {M Z Z' H : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {C I C₀ I₀ C₁ I₁ : Finset (Fin (w + 1))} (hH : IsPaddedInverse M H C I)
    (h₀ : IsPaddedInverse M Z C₀ I₀) (h₁ : IsPaddedInverse M Z' C₁ I₁)
    (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁) {V V' : PhysicalCoframeField⟦X⟧}
    (hV : PowerSeries.constantCoeff V ≠ 0) (hV' : PowerSeries.constantCoeff V' ≠ 0)
    (hd : ∃ d : PhysicalCoframeField, kBlock w V V' Z' - kBlock w V V' Z = d • cornerUnit w)
    (hc : ∃ c : PhysicalCoframeField, kBlock w V V' H - kBlock w V V' Z = c • cornerUnit w) :
    H = Z ∨ H = Z' := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨c, hc⟩ := hc
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at hd
    exact ne_of_flags_ne h₀ h₁ hne (kBlock_injective hV hV' hd).symm
  have hline : mulMat w V⁻¹ * H * mulMat w V'⁻¹ = mulMat w V⁻¹ * Z * mulMat w V'⁻¹ +
      (c / d) • (mulMat w V⁻¹ * Z' * mulMat w V'⁻¹ - mulMat w V⁻¹ * Z * mulMat w V'⁻¹) := by
    unfold kBlock at hd hc
    rw [hd, smul_smul, div_mul_cancel₀ _ hd0]
    rw [← hc]; abel
  rcases gauged_on_affine_line (Gl := mulMat w V⁻¹) (Gr := mulMat w V'⁻¹) (Gl' := mulMat w V)
    (Gr' := mulMat w V') (mulMat_mul_inv hV) (mulMat_inv_mul hV') hH h₀ h₁ hne (c / d) hline
    with h | h
  · exact Or.inl h
  · exact Or.inr h

end Line

end SkewRestorationClock.Compensation
