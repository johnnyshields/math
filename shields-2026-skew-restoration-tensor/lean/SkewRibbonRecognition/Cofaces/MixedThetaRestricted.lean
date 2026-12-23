-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaRestricted.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaRestricted.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaRestricted.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PolyphaseJt
import SkewRibbonRecognition.Cofaces.RowRestrict
import SkewRibbonRecognition.Cofaces.FixedBlockConst
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The second coefficient of the mixed residual is the baseline solution at the contact

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: with
`ℓ = e_σᵀ D(u)⁻¹`, `ℓ_b(0) = 0` at a private row `b` (the constant term `D₀` is block
lower-triangular, so is `D₀⁻¹`), so the row `e_{(2,σ)}ᵀ T⁻¹` of the three-copy Toeplitz matrix
vanishes at the private rows of the top copy; it is then the row of the inverse of the baseline
`B_s`, the three copies with only the marks in the top copy, and

`[u²] Θ_d = (B_s⁻¹ b_d)_{(2,σ)}`.

* `mixedEll_coeff_zero_private`: `[u⁰] ℓ_b = 0` for a private `b`.
* `coeff_two_mixedTheta_restricted`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

theorem mixedEll_coeff_zero_private (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (p : Fin k → Prop) [DecidablePred p]
    (hzero : ∀ b c, p b → ¬ p c → h (B₀ b - C₀ c) = 0)
    (hD0 : (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0) (σ : Fin k) (hσ : p σ) (b : Fin k)
    (hb : ¬ p b) : coeff 0 (mixedEll h r B₀ C₀ σ b) = 0 := by
  classical
  have hD := isUnit_det_fixedBlock h r B₀ C₀ hD0
  set D := fixedBlock h r B₀ C₀ with hDdef
  set D0 : Matrix (Fin k) (Fin k) K := Matrix.of fun b c => h (B₀ b - C₀ c) with hD0def
  have hmap : D.map (constantCoeff : PowerSeries K →+* K) = D0 := constantCoeff_fixedBlock h r B₀ C₀
  have h1 : D0 * (D⁻¹.map (constantCoeff : PowerSeries K →+* K)) = 1 := by
    rw [← hmap]
    have := congrArg (fun M => M.map (constantCoeff : PowerSeries K →+* K))
      (Matrix.mul_nonsing_inv D hD)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  have hinv : D⁻¹.map (constantCoeff : PowerSeries K →+* K) = D0⁻¹ := by
    have := Matrix.inv_eq_right_inv h1
    exact this.symm
  letI : Invertible D0 := Matrix.invertibleOfIsUnitDet D0 (isUnit_iff_ne_zero.mpr hD0)
  have htri : Matrix.BlockTriangular D0 (fun x : Fin k => if p x then 1 else 0) := by
    intro i j hij
    simp only at hij
    by_cases hj : p j
    · rw [if_pos hj] at hij; split_ifs at hij <;> omega
    · by_cases hi : p i
      · simp only [hD0def, Matrix.of_apply]; exact hzero i j hi hj
      · rw [if_neg hj, if_neg hi] at hij; omega
  have hinvtri := Matrix.blockTriangular_inv_of_blockTriangular htri
  have hlt : (fun x : Fin k => if p x then 1 else 0) b < (fun x : Fin k => if p x then 1 else 0) σ := by
    show (if p b then 1 else 0) < (if p σ then 1 else 0)
    rw [if_neg hb, if_pos hσ]; exact Nat.zero_lt_one
  have h0 : D0⁻¹ σ b = 0 := hinvtri hlt
  have : coeff 0 (mixedEll h r B₀ C₀ σ b) = (D⁻¹.map (constantCoeff : PowerSeries K →+* K)) σ b := by
    simp only [mixedEll, Matrix.map_apply, coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [this, hinv, h0]

/-- The kept index set of the baseline: all of the three copies except the private entries of the
top copy. -/
def keptIdx (p : Fin k → Prop) (x : Fin 3 × Fin k) : Prop := ¬ (x.1 = 2 ∧ ¬ p x.2)

/-- **`[u²] Θ_d` is the baseline solution at the contact.** -/
theorem coeff_two_mixedTheta_restricted (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (hrc : ∀ b c, B₀ b - C₀ c < r) (p : Fin k → Prop) [DecidablePred p]
    (hzero : ∀ b c, p b → ¬ p c → h (B₀ b - C₀ c) = 0)
    (hD0 : (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0) (σ : Fin k) (hσ : p σ) (d : ℤ) {N : ℕ}
    (eR : {x // keptIdx p x} ≃ Fin N) (eC : {x // keptIdx p x} ≃ Fin N)
    (B : Matrix (Fin N) (Fin N) K)
    (hB : ∀ i j, B (eR i) (eC j) =
      jtLab h (copyVal 3 r B₀) (copyVal 3 r C₀) i.val j.val) (hdetB : IsUnit B.det)
    (bvec : Fin N → K) (hbvec : ∀ x, bvec (eR x) = h (copyVal 3 r B₀ x.val - d)) :
    coeff 2 (mixedTheta h r B₀ C₀ σ d) =
      (B⁻¹ *ᵥ bvec) (eC ⟨((2 : Fin 3), σ), by simp [keptIdx, hσ]⟩) := by
  classical
  have hD := isUnit_det_fixedBlock h r B₀ C₀ hD0
  have hT := polyMat_fixedBlock h hneg 3 r B₀ C₀ hrc
  set D := fixedBlock h r B₀ C₀ with hDdef
  set T := jtLab h (copyVal 3 r B₀) (copyVal 3 r C₀) with hTdef
  have hTunit : IsUnit T.det := by
    rw [← hT]
    have h2 : polyMat 3 D * polyMat 3 D⁻¹ = 1 := by
      rw [← polyMat_mul, Matrix.mul_nonsing_inv D hD, polyMat_one]
    exact Matrix.isUnit_det_of_right_inverse h2
  have hinv : T⁻¹ = (polyMat 3 D)⁻¹ := by rw [← hT]
  have hmain := coeff_two_mixedTheta h hneg r B₀ C₀ hrc hD σ d
  rw [hmain]
  set ρ : {x // keptIdx p x} := ⟨((2 : Fin 3), σ), by simp [keptIdx, hσ]⟩ with hρ
  set w : Fin 3 × Fin k → K := fun x => T⁻¹ ((2 : Fin 3), σ) x with hw
  have hsupp : ∀ x, ¬ keptIdx p x → w x = 0 := by
    intro x hx
    simp only [keptIdx, not_not] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨i, b⟩ := x
    simp only at hx1 hx2
    subst hx1
    simp only [hw]
    rw [hinv, polyMat_inv_apply 3 D hD]
    simp only [le_refl, if_true, Nat.sub_self]
    exact mixedEll_coeff_zero_private h r B₀ C₀ p hzero hD0 σ hσ b hx2
  have hw1 : ∀ j : {x // keptIdx p x}, ∑ x, w x * T x j.val = if j = ρ then 1 else 0 := by
    intro j
    have := congrFun (congrFun (Matrix.nonsing_inv_mul T hTunit) ((2 : Fin 3), σ)) j.val
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    rw [show (∑ x, w x * T x j.val) = ∑ x, T⁻¹ ((2 : Fin 3), σ) x * T x j.val from rfl, this]
    simp [hρ, Subtype.ext_iff, eq_comm]
  rw [row_restrict T (keptIdx p) (keptIdx p) eR eC B hB hdetB w hsupp ρ hw1 bvec]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (keptIdx p)
    (fun x => T⁻¹ ((2 : Fin 3), σ) x * h (copyVal 3 r B₀ x - d))]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {x // ¬ keptIdx p x}))
    (fun x _ => by
      have := hsupp x.val x.property
      simp only [hw] at this
      rw [this, zero_mul]), add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hbvec]

end SkewRibbonRecognition
