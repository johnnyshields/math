-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedEllRing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedEllRing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedEllRing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedThetaRestricted

/-!
# The private-row vanishing of the mixed row record over a commutative ring

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`, over an arbitrary
commutative coefficient ring (the wave ring), with the constant block assumed invertible instead
of having a nonzero determinant.

* `mixedEll_coeff_zero_private_ring`: `[u⁰] ℓ_b = 0` for a private `b`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] {k : ℕ}

theorem mixedEll_coeff_zero_private_ring (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (p : Fin k → Prop) [DecidablePred p]
    (hzero : ∀ b c, p b → ¬ p c → h (B₀ b - C₀ c) = 0)
    (hD0 : IsUnit (Matrix.of fun b c => h (B₀ b - C₀ c)).det) (σ : Fin k) (hσ : p σ) (b : Fin k)
    (hb : ¬ p b) : coeff 0 (mixedEll h r B₀ C₀ σ b) = 0 := by
  classical
  have hmap : (fixedBlock h r B₀ C₀).map (constantCoeff : PowerSeries K →+* K) =
      Matrix.of fun b c => h (B₀ b - C₀ c) := by
    ext b c; simp [fixedBlock, respSeries]
  have hD : IsUnit (fixedBlock h r B₀ C₀).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : constantCoeff (fixedBlock h r B₀ C₀).det =
        ((fixedBlock h r B₀ C₀).map (constantCoeff : PowerSeries K →+* K)).det :=
      RingHom.map_det _ _
    rw [h1, hmap]; exact hD0
  set D := fixedBlock h r B₀ C₀ with hDdef
  set D0 : Matrix (Fin k) (Fin k) K := Matrix.of fun b c => h (B₀ b - C₀ c) with hD0def
  have h1 : D0 * (D⁻¹.map (constantCoeff : PowerSeries K →+* K)) = 1 := by
    rw [← hmap]
    have := congrArg (fun M => M.map (constantCoeff : PowerSeries K →+* K))
      (Matrix.mul_nonsing_inv D hD)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  have hinv : D⁻¹.map (constantCoeff : PowerSeries K →+* K) = D0⁻¹ := by
    have := Matrix.inv_eq_right_inv h1
    exact this.symm
  letI : Invertible D0 := Matrix.invertibleOfIsUnitDet D0 hD0
  have htri : Matrix.BlockTriangular D0 (fun x : Fin k => if p x then 1 else 0) := by
    intro i j hij
    simp only at hij
    by_cases hj : p j
    · rw [if_pos hj] at hij; split_ifs at hij <;> omega
    · by_cases hi : p i
      · simp only [hD0def, Matrix.of_apply]; exact hzero i j hi hj
      · rw [if_neg hj, if_neg hi] at hij; omega
  have hinvtri := Matrix.blockTriangular_inv_of_blockTriangular htri
  have hlt : (fun x : Fin k => if p x then 1 else 0) b <
      (fun x : Fin k => if p x then 1 else 0) σ := by
    show (if p b then 1 else 0) < (if p σ then 1 else 0)
    rw [if_neg hb, if_pos hσ]; exact Nat.zero_lt_one
  have h0 : D0⁻¹ σ b = 0 := hinvtri hlt
  have : coeff 0 (mixedEll h r B₀ C₀ σ b) =
      (D⁻¹.map (constantCoeff : PowerSeries K →+* K)) σ b := by
    simp only [mixedEll, Matrix.map_apply, coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [this, hinv, h0]

end SkewRibbonRecognition
