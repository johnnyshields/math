-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/PolyphaseJt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/PolyphaseJt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/PolyphaseJt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PolyphaseInverse
import SkewRibbonRecognition.Cofaces.MixedZReplacement
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The polyphase matrix of the fixed block is the labelled Jacobi-Trudi matrix of `n` copies

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`,
`ph:ordinary-two-copy`: for rows `B₀` and columns `C₀` with every `B₀ b - C₀ c < r`, the
polyphase matrix of `D(u) = fixedBlock h r B₀ C₀` is the Jacobi-Trudi matrix with row values
`i r + B₀ b` and column values `j r + C₀ c` on `Fin n × Fin k`.

* `copyVal`, `polyMat_fixedBlock`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

/-- The value `i r + B₀ b` of the entry `b` in the copy `i`. -/
def copyVal (n r : ℕ) (B₀ : Fin k → ℤ) : Fin n × Fin k → ℤ :=
  fun x => (x.1.val : ℤ) * r + B₀ x.2

theorem polyMat_fixedBlock (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (n r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hrc : ∀ b c, B₀ b - C₀ c < r) :
    polyMat n (fixedBlock h r B₀ C₀) = jtLab h (copyVal n r B₀) (copyVal n r C₀) := by
  ext ⟨i, b⟩ ⟨j, c⟩
  simp only [polyMat, Matrix.of_apply, jtLab, copyVal, fixedBlock, respSeries, coeff_mk]
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    have : (((i.val - j.val : ℕ) : ℤ)) = (i.val : ℤ) - j.val := by
      have := Fin.le_def.mp hji; omega
    rw [this]; congr 1; ring
  · rw [if_neg hji]
    have hlt : i.val < j.val := by
      by_contra hh; exact hji (Fin.le_def.mpr (by omega))
    refine (hneg _ ?_).symm
    have := hrc b c
    have h2 : (i.val : ℤ) + 1 ≤ j.val := by exact_mod_cast hlt
    nlinarith [show (0:ℤ) ≤ r from Int.natCast_nonneg r]

/-- **The second coefficient of the mixed residual is the baseline solution at the contact.**
`[u²] Θ_d = (T⁻¹ b_d)_{(2, σ)}`, with `T` the labelled Jacobi-Trudi matrix of three copies of the
native block and `b_d` the column of letters `h(value - d)`. -/
theorem coeff_two_mixedTheta (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hrc : ∀ b c, B₀ b - C₀ c < r) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (d : ℤ) :
    coeff 2 (mixedTheta h r B₀ C₀ σ d) =
      ((jtLab h (copyVal 3 r B₀) (copyVal 3 r C₀))⁻¹ *ᵥ
        fun x => h (copyVal 3 r B₀ x - d)) (2, σ) := by
  have hT := polyMat_fixedBlock h hneg 3 r B₀ C₀ hrc
  rw [← hT]
  simp only [mixedTheta, mixedEll, map_sum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    polyMat_inv_apply 3 _ hD, coeff_mul, copyVal, respSeries, coeff_mk]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hA : (Finset.HasAntidiagonal.antidiagonal (2 : ℕ) : Finset (ℕ × ℕ)) = ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [hA]
  simp [Fin.sum_univ_three, Fin.le_def]
  ring_nf

end SkewRibbonRecognition
