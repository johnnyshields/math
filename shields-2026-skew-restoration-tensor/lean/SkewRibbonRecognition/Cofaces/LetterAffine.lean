-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LetterAffine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LetterAffine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LetterAffine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LetterInvariance

/-!
# An affine function of the clock that is a rational function of it has coefficients below

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the value of a mixed response at the
coherent point is `x + z R` with `R = c₀ h_N + ρ` the returned coordinate and `x, z` in
`letterField N`.  If the value is also a quotient `P(R) / Q(R)` of polynomials in `R` with
coefficients in `letterField m`, both `x` and `z` lie in `letterField m`.

* `poly_eq_zero_of_clock`: a polynomial with coefficients in `letterField N` vanishing at the
  clock is zero.
* `mem_of_clock_affine`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

/-- **A polynomial over `letterField N` vanishing at the clock `c₀ h_N + ρ` is zero.** -/
theorem poly_eq_zero_of_clock {N : ℕ} {c0 ρ : CohField} (hc0 : c0 ∈ letterField N)
    (hc0ne : c0 ≠ 0) (hρ : ρ ∈ letterField N) (U : Polynomial CohField)
    (hU : ∀ i, U.coeff i ∈ letterField N) (h : U.eval (c0 * cohLetters N + ρ) = 0) : U = 0 := by
  set T : Polynomial CohField := U.comp (Polynomial.C c0 * Polynomial.X + Polynomial.C ρ) with hT
  have hTc : ∀ i, T.coeff i ∈ letterField N := fun i =>
    coeff_comp_affine_mem _ U hU hc0 hρ i
  have hTev : T.eval (cohLetters N) = 0 := by
    rw [hT, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact h
  have hT0 : T = 0 := eq_zero_of_eval_top N T hTc hTev
  have hinv : (Polynomial.C c0 * Polynomial.X + Polynomial.C ρ).comp
      (Polynomial.C c0⁻¹ * Polynomial.X - Polynomial.C (c0⁻¹ * ρ)) = Polynomial.X := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    have : Polynomial.C c0 * (Polynomial.C c0⁻¹ * Polynomial.X - Polynomial.C (c0⁻¹ * ρ)) +
        Polynomial.C ρ = Polynomial.C (c0 * c0⁻¹) * Polynomial.X -
        Polynomial.C (c0 * (c0⁻¹ * ρ)) + Polynomial.C ρ := by
      simp only [Polynomial.C_mul]; ring
    rw [this, mul_inv_cancel₀ hc0ne, ← mul_assoc, mul_inv_cancel₀ hc0ne]
    simp
  have := congrArg (fun q => q.comp (Polynomial.C c0⁻¹ * Polynomial.X -
    Polynomial.C (c0⁻¹ * ρ))) hT0
  simp only [hT, Polynomial.comp_assoc, hinv, Polynomial.comp_X, Polynomial.zero_comp] at this
  exact this

/-- **An affine function of the clock equal to a rational function of it.**  If
`(x + z R) · Q(R) = P(R)` at `R = c₀ h_N + ρ`, with `x, z, c₀, ρ ∈ letterField N`, `c₀ ≠ 0`,
`Q(R) ≠ 0`, and the coefficients of `P`, `Q` in `letterField m`, `m ≤ N`, then `x` and `z` lie in
`letterField m`. -/
theorem mem_of_clock_affine {m N : ℕ} (hmN : m ≤ N) {c0 ρ x z : CohField}
    (hc0 : c0 ∈ letterField N) (hc0ne : c0 ≠ 0) (hρ : ρ ∈ letterField N)
    (hx : x ∈ letterField N) (hz : z ∈ letterField N) {P Q : Polynomial CohField}
    (hP : ∀ i, P.coeff i ∈ letterField m) (hQ : ∀ i, Q.coeff i ∈ letterField m)
    (hQR : Q.eval (c0 * cohLetters N + ρ) ≠ 0)
    (hrel : (x + z * (c0 * cohLetters N + ρ)) * Q.eval (c0 * cohLetters N + ρ) =
      P.eval (c0 * cohLetters N + ρ)) :
    x ∈ letterField m ∧ z ∈ letterField m := by
  set U : Polynomial CohField := P - (Polynomial.C x + Polynomial.C z * Polynomial.X) * Q
    with hUdef
  have hUc : ∀ i, U.coeff i ∈ letterField N := by
    intro i
    have hcoef : ((Polynomial.C x + Polynomial.C z * Polynomial.X) * Q).coeff i =
        x * Q.coeff i + (if i = 0 then 0 else z * Q.coeff (i - 1)) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul]
      congr 1
      rcases i with _ | i
      · simp
      · simp [Polynomial.coeff_X_mul]
    rw [hUdef, Polynomial.coeff_sub, hcoef]
    refine Subfield.sub_mem _ (letterField_mono hmN (hP i)) (Subfield.add_mem _
      (Subfield.mul_mem _ hx (letterField_mono hmN (hQ i))) ?_)
    split_ifs
    · exact Subfield.zero_mem _
    · exact Subfield.mul_mem _ hz (letterField_mono hmN (hQ _))
  have hU0 : U = 0 := by
    refine poly_eq_zero_of_clock hc0 hc0ne hρ U hUc ?_
    rw [hUdef]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [← hrel]; ring
  have hPQ : P = (Polynomial.C x + Polynomial.C z * Polynomial.X) * Q := sub_eq_zero.1 hU0
  have hQne : Q ≠ 0 := fun h => hQR (by rw [h]; simp)
  set k := Q.natTrailingDegree with hk
  have hk0 : Q.coeff k ≠ 0 := by
    have := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hQne
    exact this
  have hlow : ∀ j < k, Q.coeff j = 0 := fun j hj => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  have hPk : P.coeff k = x * Q.coeff k := by
    rw [hPQ, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul]
    rcases k with _ | k'
    · simp
    · rw [Polynomial.coeff_X_mul, hlow k' (by omega)]; simp
  have hPk1 : P.coeff (k + 1) = x * Q.coeff (k + 1) + z * Q.coeff k := by
    rw [hPQ, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  have hxm : x ∈ letterField m := by
    have : x = P.coeff k / Q.coeff k := by rw [hPk]; field_simp
    rw [this]; exact Subfield.div_mem _ (hP k) (hQ k)
  refine ⟨hxm, ?_⟩
  have : z = (P.coeff (k + 1) - x * Q.coeff (k + 1)) / Q.coeff k := by
    rw [hPk1]; field_simp; ring
  rw [this]
  exact Subfield.div_mem _ (Subfield.sub_mem _ (hP _) (Subfield.mul_mem _ hxm (hQ _))) (hQ k)

end SkewRibbonRecognition
