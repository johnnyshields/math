-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ThetaCoeffZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ThetaCoeffZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ThetaCoeffZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedBlockConst

/-!
# The order-zero residual at a column above the width vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:intercept-exclusion`,
`ph:coface-data`: for an alphabet `h` vanishing at negative indices, a fixed block whose rows and
columns split index-wise into the entries at most `v` and those above `v`, with the constant block
invertible, a phase `s ≤ v`, and a column value `d > v`, the constant term of the residual
`Θ_d = ℋ_{s - d} - ℓ ℋ_{B₀ - d}` is zero.  The constant block is lower-triangular for the split,
so `ℓ` vanishes on the rows above `v`, and every other term of `Θ_d(0)` has a negative index.

* `det_high_block_ne_zero`, `thetaSeries_coeff_zero_of_high`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

theorem det_high_block_ne_zero (h : ℤ → K) (B₀ C₀ : Fin k → ℤ) (p : Fin k → Prop)
    [DecidablePred p]
    (hzero : ∀ b c, p b → ¬ p c → h (B₀ b - C₀ c) = 0)
    (hdet : (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0) :
    (Matrix.of fun (b c : {i // ¬ p i}) => h (B₀ b - C₀ c)).det ≠ 0 := by
  classical
  set M := Matrix.of fun b c => h (B₀ b - C₀ c) with hM
  set e : {i // p i} ⊕ {i // ¬ p i} ≃ Fin k := Equiv.sumCompl p with he
  have hsub : M.submatrix e e = Matrix.fromBlocks (M.submatrix (fun i : {i // p i} => i.val)
      (fun i : {i // p i} => i.val)) 0
      (M.submatrix (fun i : {i // ¬ p i} => i.val) (fun i : {i // p i} => i.val))
      (M.submatrix (fun i : {i // ¬ p i} => i.val) (fun i : {i // ¬ p i} => i.val)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp [he, Equiv.sumCompl, hM, Matrix.fromBlocks]
    · simp [he, Equiv.sumCompl, hM, Matrix.fromBlocks, hzero _ _ x.property y.property]
    · simp [he, Equiv.sumCompl, hM, Matrix.fromBlocks]
    · simp [he, Equiv.sumCompl, hM, Matrix.fromBlocks]
  have h1 : (M.submatrix e e).det = M.det := Matrix.det_submatrix_equiv_self e M
  rw [hsub, Matrix.det_fromBlocks_zero₁₂] at h1
  intro h0
  apply hdet
  rw [← h1]
  have : (M.submatrix (fun i : {i // ¬ p i} => i.val) (fun i : {i // ¬ p i} => i.val)) =
      Matrix.of fun (b c : {i // ¬ p i}) => h (B₀ b - C₀ c) := by
    ext x y; simp [hM]
  rw [this, h0, mul_zero]

theorem thetaSeries_coeff_zero_of_high (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r : ℕ) (s v d : ℤ)
    (B₀ C₀ : Fin k → ℤ) (halign : ∀ i, B₀ i ≤ v ↔ C₀ i ≤ v)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (hs : s ≤ v) (hd : v < d) :
    coeff 0 (thetaSeries h r s B₀ C₀ d) = 0 := by
  classical
  have hdet : (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0 := by
    have h1 : constantCoeff (fixedBlock h r B₀ C₀).det =
        ((fixedBlock h r B₀ C₀).map (constantCoeff : PowerSeries K →+* K)).det :=
      RingHom.map_det _ _
    rw [constantCoeff_fixedBlock] at h1
    rw [← h1]
    exact (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hD))
  have hzero : ∀ b c, B₀ b ≤ v → ¬ B₀ c ≤ v → h (B₀ b - C₀ c) = 0 := by
    intro b c hb hc
    have : ¬ C₀ c ≤ v := fun h' => hc ((halign c).mpr h')
    exact hneg _ (by omega)
  have hrhs : ∀ c, ¬ B₀ c ≤ v → h (s - C₀ c) = 0 := by
    intro c hc
    have : ¬ C₀ c ≤ v := fun h' => hc ((halign c).mpr h')
    exact hneg _ (by omega)
  have hB := det_high_block_ne_zero h B₀ C₀ (fun i => B₀ i ≤ v) hzero hdet
  unfold thetaSeries
  rw [map_sub, map_sum]
  have hsd : coeff 0 (respSeries h r (s - d)) = 0 := by
    simp only [respSeries, coeff_mk]; simpa using hneg _ (by omega)
  rw [hsd, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  by_cases hb : B₀ b ≤ v
  · have : constantCoeff (respSeries h r (B₀ b - d)) = 0 := by
      simp only [respSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simpa using hneg _ (by omega)
    rw [this, mul_zero]
  · have := leftRecord_coeff_zero_lower h r s B₀ C₀ (fun i => B₀ i ≤ v) hD hzero hrhs hB b hb
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, this, zero_mul]

end SkewRibbonRecognition
