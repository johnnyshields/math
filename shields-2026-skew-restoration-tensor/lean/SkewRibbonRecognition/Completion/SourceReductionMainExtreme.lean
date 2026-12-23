-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainExtreme.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainExtreme.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainExtreme.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionCritical
import SkewRibbonRecognition.Completion.SourceReductionKernelTop

/-!
# The weight-zero coefficient of the derivative of the kernel at the extreme

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): at the extreme `q = -d` the part of weight zero of `∂_{t_*}` of the cleared kernel entry
`(x, y)` is the sum over the tight pairs of vertices `(a, b)`, those with potentials
`ρ' a = π_r x` and `ρ' b = π_c y`, of the product of the weight-zero leading forms of the row, of
`∂_{t_*} K_{ab}` and of the column (`ztop_dh_kernelNum_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section extreme

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {r v : ℤ} {k : ℕ+} {lam c0 : ℤ} {N : Matrix n n Lambda} {P : Matrix m n Lambda}
  {Q0 : Matrix n m Lambda} {Kr : Matrix (n ⊕ m) (n ⊕ m) Lambda} {ρ : n → ℤ} {πr πc : m → ℤ}

/-- **The weight-zero part of the derivative of the kernel at the extreme.** -/
theorem GradedKernel.ztop_dh_kernelNum_zero (G : GradedKernel r v k lam c0 N P Q0 Kr ρ πr πc)
    (x y : m) (h0 : c0 + πr x - πc y - lam = 0) :
    ztop (pivW r v) 0 (dh k (kernelNum N Q0 P N.det Kr x y)) =
      ∑ a, ∑ b, if Sum.elim ρ πr a = πr x ∧ Sum.elim ρ πc b = πc y then
        ztop (pivW r v) 0 (ellNum N P N.det x a) * ztop (pivW r v) 0 (dh k (Kr a b)) *
          ztop (pivW r v) 0 (uNum N Q0 N.det y b) else 0 := by
  have := G.ztop_dh_kernelNum x y
  rw [h0] at this
  rw [this]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : Sum.elim ρ πr a = πr x ∧ Sum.elim ρ πc b = πc y
  · rw [if_pos hab]
    obtain ⟨h1, h2⟩ := hab
    have e1 : πr x - Sum.elim ρ πr a = 0 := by omega
    have e2 : Sum.elim ρ πc b - πc y = 0 := by omega
    have e3 : c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam = 0 := by omega
    rw [e1, e2, e3]
  · rw [if_neg hab]
    have hneg : πr x - Sum.elim ρ πr a < 0 ∨
        c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam < 0 ∨ Sum.elim ρ πc b - πc y < 0 := by
      by_contra hcon
      push Not at hcon
      apply hab
      omega
    rcases hneg with h | h | h
    · rw [ztop_of_neg h]; simp
    · rw [ztop_of_neg h]; simp
    · rw [ztop_of_neg h]; simp

end extreme

end SkewRibbonRecognition
