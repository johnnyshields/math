-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/FourSum.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/FourSum.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/FourSum.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.WittEval

/-!
# The Witt annihilator at the contact generators

Supports `prop:empty-exit` in `shields-2026-skew-ribbon-period.tex` (`app:empty`), the case
`μ = 1`.

For a letter function `h : ℤ → K` and lists `I`, `C` put `A = (h_{I_i - C_j})`, `u = A⁻¹ (h_{I_i})`,
`v = (h_{N - C_j}) A⁻¹` and `ψ(z) = (z - N) h_{z-s}`.  `fourSum` is
`ψ(N) - ∑_j ψ(N - C_j) u_j - ∑_i v_i ψ(I_i) + ∑_{i,j} v_i ψ(I_i - C_j) u_j`, the value of
`𝓛_s f_S` on the entries of the Schur complement.

* `wittK_srcF_eq_fourSum`: over the fraction field of `Λ`, `𝓛_s f_S` is `fourSum` at `h_z`.
* `fourSum_eq_zero_of_witt`: `𝓛_s f_S = 0` gives `fourSum = 0` at the images `e (h_z)` under every
  ring homomorphism `e : Λ → K` into a field with `e (det A) ≠ 0` (cleared by the adjugate).
* `fourSum_smul`: `fourSum` is homogeneous of degree one in the letters.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ) (s : ℕ)

section Letters

variable {K : Type*} [Field K] (hL : ℤ → K)

/-- The Jacobi--Trudi matrix of the lists `I`, `C` on the letters `hL`. -/
def lMat : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => hL (I i - C j)

/-- `u = A⁻¹ b`. -/
noncomputable def lU : Fin n → K := (lMat I C hL)⁻¹ *ᵥ fun i => hL (I i)

/-- `v = w A⁻¹`. -/
noncomputable def lV : Fin n → K := (fun j => hL (N - C j)) ᵥ* (lMat I C hL)⁻¹

/-- The Witt operator on one entry: `ψ(z) = (z - N) h_{z-s}`. -/
def lPsi (z : ℤ) : K := ((z - N : ℤ) : K) * hL (z - s)

/-- The Witt operator applied to the Schur complement `h_N - w A⁻¹ b`, entrywise. -/
noncomputable def fourSum : K :=
  lPsi N s hL N - ∑ j, lPsi N s hL (N - C j) * lU I C hL j
    - ∑ i, lV I C N hL i * lPsi N s hL (I i)
    + ∑ i, ∑ j, lV I C N hL i * lPsi N s hL (I i - C j) * lU I C hL j

theorem inv_smul_field {c : K} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) K) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases h : IsUnit M.det
  · rw [show c = ((Units.mk0 c hc : Kˣ) : K) from rfl, ← Units.smul_def, Matrix.inv_smul' M _ h]
    rfl
  · have h2 : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h2,
      smul_zero]

/-- **Homogeneity of degree one.** -/
theorem fourSum_smul {c : K} (hc : c ≠ 0) :
    fourSum I C N s (fun z => c * hL z) = c * fourSum I C N s hL := by
  have hM : lMat I C (fun z => c * hL z) = c • lMat I C hL := by
    ext i j; simp [lMat]
  have hU : lU I C (fun z => c * hL z) = lU I C hL := by
    unfold lU
    rw [hM, inv_smul_field hc]
    ext i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have : (fun i => c * hL (I i)) = c • fun i => hL (I i) := by ext; simp
    rw [this, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hV : lV I C N (fun z => c * hL z) = lV I C N hL := by
    unfold lV
    rw [hM, inv_smul_field hc]
    have : (fun j => c * hL (N - C j)) = c • fun j => hL (N - C j) := by ext; simp
    rw [this, Matrix.vecMul_smul, Matrix.smul_vecMul]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hP : ∀ z, lPsi N s (fun z => c * hL z) z = c * lPsi N s hL z := fun z => by
    simp only [lPsi]; ring
  unfold fourSum
  simp only [hU, hV, hP, mul_sub, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Letters

section Clear

/-- The Witt operator on one entry, over `Λ`. -/
noncomputable def psiL (z : ℤ) : Lambda := ((z - N : ℤ) : Lambda) * hh (z - s)

/-- `det² ·` the Witt operator on the Schur complement, cleared by the adjugate. -/
noncomputable def clearedFour : Lambda :=
  (jtMatrix I C).det ^ 2 * psiL N s N
    - (jtMatrix I C).det * ∑ j, psiL N s (N - C j) * adjU I C j
    - (jtMatrix I C).det * ∑ i, adjV I C N i * psiL N s (I i)
    + ∑ i, ∑ j, adjV I C N i * psiL N s (I i - C j) * adjU I C j

variable {K : Type*} [Field K] (e : Lambda →+* K)

theorem lMat_comp : lMat I C (fun z => e (hh z)) = (jtMatrix I C).map e := by
  ext i j; simp [lMat, jtMatrix]

theorem lU_comp : lU I C (fun z => e (hh z)) = evU I C e := by
  unfold lU evU; rw [lMat_comp]

theorem lV_comp : lV I C N (fun z => e (hh z)) = evV I C N e := by
  unfold lV evV; rw [lMat_comp]

theorem lPsi_comp (z : ℤ) : lPsi N s (fun z => e (hh z)) z = e (psiL N s z) := by
  simp [lPsi, psiL, map_intCast]

/-- **The evaluated `fourSum` is `(e det)⁻²` times the image of the cleared polynomial.** -/
theorem fourSum_comp (hd : e (jtMatrix I C).det ≠ 0) :
    fourSum I C N s (fun z => e (hh z)) =
      ((e (jtMatrix I C).det)⁻¹) ^ 2 * e (clearedFour I C N s) := by
  set δ := (e (jtMatrix I C).det)⁻¹ with hδ
  have hδd : δ * e (jtMatrix I C).det = 1 := inv_mul_cancel₀ hd
  unfold fourSum
  simp only [lU_comp, lV_comp, lPsi_comp, evU_eq I C e hd, evV_eq I C N e hd]
  unfold clearedFour
  simp only [map_add, map_sub, map_mul, map_pow, map_sum, mul_add, mul_sub, Finset.mul_sum]
  rw [← hδ]
  have e1 : δ ^ 2 * (e (jtMatrix I C).det ^ 2 * e (psiL N s N)) = e (psiL N s N) := by
    linear_combination (δ * e (jtMatrix I C).det + 1) * e (psiL N s N) * hδd
  rw [e1]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (-(δ * e (psiL N s (N - C j)) * e (adjU I C j))) * hδd
    · refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (-(δ * e (adjV I C N i) * e (psiL N s (I i)))) * hδd
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Over the fraction field, the Witt operator on `f_S` is `fourSum` at `h_z`. -/
theorem wittK_srcF_eq_fourSum (hs : 1 ≤ s) (hκ : (jtMatrix I C).det ≠ 0) :
    wittK N s (srcF I C N) = fourSum I C N s (fun z => iota (hh z)) := by
  rw [derivation_srcF I C N (wittK N s) (fun z => lPsi N s (fun z => iota (hh z)) z)
    (fun z => by
      rw [wittK_iota_hh N hs]
      simp only [lPsi]
      have e : (((z - N : ℤ) : ℚ) • iota (hh (z - s))) =
          ((z - N : ℤ) : LamK) * iota (hh (z - s)) := by
        rw [Algebra.smul_def]
        congr 1
        exact map_intCast (algebraMap ℚ LamK) _
      exact e) hκ]
  unfold schurSum fourSum
  have hU : srcU I C = lU I C (fun z => iota (hh z)) := by rw [lU_comp]; rfl
  have hV : srcV I C N = lV I C N (fun z => iota (hh z)) := by rw [lV_comp]; rfl
  rw [hU, hV]

/-- **Transfer of the annihilator.**  `𝓛_s f_S = 0` gives `fourSum = 0` at the images of the `h_z`
under every ring homomorphism into a field not killing `det A`. -/
theorem fourSum_eq_zero_of_witt (hs : 1 ≤ s) (hW : wittK N s (srcF I C N) = 0)
    (hd : e (jtMatrix I C).det ≠ 0) : fourSum I C N s (fun z => e (hh z)) = 0 := by
  have hκ : (jtMatrix I C).det ≠ 0 := fun h => hd (by rw [h, map_zero])
  have hdι : iota (jtMatrix I C).det ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hκ
  have h1 := wittK_srcF_eq_fourSum I C N s hs hκ
  rw [hW, fourSum_comp I C N s iota hdι] at h1
  have h2 : iota (clearedFour I C N s) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) (inv_ne_zero hdι)
    · exact h
  have h3 : clearedFour I C N s = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective Lambda LamK)).mp h2
  rw [fourSum_comp I C N s e hd, h3, map_zero, mul_zero]

end Clear


end SkewRibbonPeriod.Response
