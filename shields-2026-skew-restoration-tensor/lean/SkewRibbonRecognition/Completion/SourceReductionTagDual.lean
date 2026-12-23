-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagDual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagDual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagDual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetEq

/-!
# The derivation `∂_n` on the fraction field of `Λ`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): for a spectator `t`, "a dot means its derivative with all `f_k` and the other
spectators fixed."  The derivation `dh n` of `Λ` extends to its fraction field `K` by the quotient
rule.  It is built here through the dual numbers: `dualHom n : K →+* K ⊕ ε K` extends
`λ ↦ (λ, ∂_n λ)` (the images of nonzero elements are units because their first coordinate is), and
`dK n x` is its second coordinate.  Then `dK n` is additive, satisfies the Leibniz rule
(`dK_mul`), and restricts to `dh n` on `Λ` (`dK_alg`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison TrivSqZeroExt

section dual

/-- The ring of dual numbers over the fraction field of `Λ`. -/
abbrev DualK := TrivSqZeroExt (FractionRing Lambda) (FractionRing Lambda)

/-- `λ ↦ (λ, ∂_n λ)`. -/
noncomputable def dualBase (n : ℕ+) : Lambda →+* DualK where
  toFun x := TrivSqZeroExt.inl (algebraMap Lambda (FractionRing Lambda) x) +
    TrivSqZeroExt.inr (algebraMap Lambda (FractionRing Lambda) (dh n x))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Derivation.map_one_eq_zero]
  map_mul' x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [Derivation.leibniz, Algebra.smul_def]; ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Algebra.smul_def]

theorem dualBase_units (n : ℕ+) :
    ∀ y : nonZeroDivisors Lambda, IsUnit (dualBase n y) := by
  intro y
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have : algebraMap Lambda (FractionRing Lambda) y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2
      (nonZeroDivisors.coe_ne_zero y)
  have e : (dualBase n y).fst = algebraMap Lambda (FractionRing Lambda) y := by simp [dualBase]
  rw [e]
  exact (isUnit_iff_ne_zero.2 this)

/-- The extension of `λ ↦ (λ, ∂_n λ)` to the fraction field. -/
noncomputable def dualHom (n : ℕ+) : FractionRing Lambda →+* DualK :=
  IsLocalization.lift (M := nonZeroDivisors Lambda) (dualBase_units n)

theorem dualHom_alg (n : ℕ+) (x : Lambda) :
    dualHom n (algebraMap Lambda (FractionRing Lambda) x) = dualBase n x :=
  IsLocalization.lift_eq _ x

theorem fst_dualHom (n : ℕ+) (x : FractionRing Lambda) : (dualHom n x).fst = x := by
  have : (TrivSqZeroExt.fstHom (FractionRing Lambda) (FractionRing Lambda) (FractionRing Lambda)
      : DualK →+* FractionRing Lambda).comp (dualHom n) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Lambda)
    refine RingHom.ext fun x => ?_
    simp [dualHom_alg, dualBase]
  exact congrArg (fun f => f x) this

/-- The extension of `∂_n` to the fraction field of `Λ`. -/
noncomputable def dK (n : ℕ+) (x : FractionRing Lambda) : FractionRing Lambda :=
  (dualHom n x).snd

theorem dK_alg (n : ℕ+) (x : Lambda) :
    dK n (algebraMap Lambda (FractionRing Lambda) x) = algebraMap Lambda (FractionRing Lambda) (dh n x) := by
  simp [dK, dualHom_alg, dualBase, Algebra.smul_def]

theorem dK_add (n : ℕ+) (x y : FractionRing Lambda) : dK n (x + y) = dK n x + dK n y := by
  simp [dK]

theorem dK_zero (n : ℕ+) : dK n 0 = 0 := by simp [dK]

theorem dK_neg (n : ℕ+) (x : FractionRing Lambda) : dK n (-x) = -dK n x := by simp [dK]

theorem dK_sub (n : ℕ+) (x y : FractionRing Lambda) : dK n (x - y) = dK n x - dK n y := by
  simp [dK]

theorem dK_mul (n : ℕ+) (x y : FractionRing Lambda) :
    dK n (x * y) = x * dK n y + y * dK n x := by
  simp only [dK, map_mul, TrivSqZeroExt.snd_mul, fst_dualHom]
  simp [mul_comm]

end dual

end SkewRibbonRecognition
