-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ClockPoly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ClockPoly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ClockPoly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LetterAffine
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Polynomials in coordinates that are mark letters or the clock

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): if every variable of a polynomial takes
a value in a subfield `F` or equals a fixed element `R`, the value of the polynomial is a
polynomial in `R` with coefficients in `F`.

* `clockSubalgebra F R`: the values `P(R)` of polynomials with coefficients in `F`.
* `aeval_mem_clock`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCoframeRigidity SkewCoframeRigidity.Coframe

/-- The `ℚ`-subalgebra of values `P(R)` of polynomials with coefficients in `F`. -/
def clockSubalgebra (F : Subfield CohField) (R : CohField) : Subalgebra ℚ CohField where
  carrier := {a | ∃ P : Polynomial CohField, (∀ i, P.coeff i ∈ F) ∧ P.eval R = a}
  mul_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, fun i => ?_, by simp⟩
    rw [Polynomial.coeff_mul]
    exact F.sum_mem fun _ _ => F.mul_mem (hP _) (hQ _)
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P + Q, fun i => by rw [Polynomial.coeff_add]; exact F.add_mem (hP i) (hQ i), by simp⟩
  algebraMap_mem' := fun q => by
    refine ⟨Polynomial.C (algebraMap ℚ CohField q), fun i => ?_, by simp⟩
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F q
    · exact F.zero_mem

theorem aeval_mem_clock {ι : Type*} (F : Subfield CohField) (R : CohField) (c : ι → CohField)
    (j0 : ι) (hj0 : c j0 = R) (p : MvPolynomial ι ℚ)
    (hp : ∀ j ∈ p.vars, j = j0 ∨ c j ∈ F) :
    MvPolynomial.aeval c p ∈ clockSubalgebra F R := by
  have hmem : p ∈ MvPolynomial.supported ℚ {j | j = j0 ∨ c j ∈ F} := by
    rw [MvPolynomial.mem_supported]
    intro j hj
    exact hp j (by simpa using hj)
  rw [MvPolynomial.supported_eq_adjoin_X] at hmem
  have key : ∀ q ∈ Algebra.adjoin ℚ ((MvPolynomial.X : ι → MvPolynomial ι ℚ) ''
      {j : ι | j = j0 ∨ c j ∈ F}),
      MvPolynomial.aeval c q ∈ clockSubalgebra F R := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [MvPolynomial.aeval_X]
      rcases hj with rfl | hj
      · exact ⟨Polynomial.X, fun i => by
          rw [Polynomial.coeff_X]; split_ifs
          · exact F.one_mem
          · exact F.zero_mem, by simp [hj0]⟩
      · exact ⟨Polynomial.C (c j), fun i => by
          rw [Polynomial.coeff_C]; split_ifs
          · exact hj
          · exact F.zero_mem, by simp⟩
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  exact key p hmem

end SkewRibbonRecognition
