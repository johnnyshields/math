-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyLow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyLow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyLow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyLambda

/-!
# The native low block is onto

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": the low
matrix `K(0) = (h_{i-c})_{i ∈ I, c ∈ C}` is a Jacobi--Trudi matrix with nonzero determinant, so the
native row equations are solvable level by level (`chartLow_onto`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

/-- **The low block is onto when its Jacobi--Trudi determinant is nonzero.**  Let `ρ, κ : Fin k → ℕ`
be injective with images `I`, `C`, and `hl : ℤ → F` the letters (`hl n = h n` for `n ≥ 0`, `0` below).
If `det (hl (ρ a - κ b)) ≠ 0` then for every `b` there is `x` with `chartLow C h x = b` on `I`. -/
theorem chartLow_onto {F : Type} [Field F] {k : ℕ} (h : ℕ → F) (hl : ℤ → F)
    (hl_nat : ∀ n : ℕ, hl n = h n) (hl_neg : ∀ n : ℤ, n < 0 → hl n = 0)
    (ρ κ : Fin k → ℕ) (hκ : Function.Injective κ)
    (hdet : (Matrix.of fun a b : Fin k => hl ((ρ a : ℤ) - κ b)).det ≠ 0) (b : ℕ → F) :
    ∃ x : ℕ → F, ∀ i ∈ Finset.univ.image ρ,
      chartLow (Finset.univ.image κ) h x i = b i := by
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨fun _ => 0, fun i hi => by simp at hi⟩
  set M : Matrix (Fin k) (Fin k) F := Matrix.of fun a b => hl ((ρ a : ℤ) - κ b) with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let x' : Fin k → F := M⁻¹ *ᵥ fun a => b (ρ a)
  have hx' : M *ᵥ x' = fun a => b (ρ a) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  refine ⟨fun c => x' (Function.invFun κ c), fun i hi => ?_⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
  unfold chartLow
  rw [Finset.sum_image (fun p _ q _ hpq => hκ hpq)]
  have := congrFun hx' a
  simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun c _ => ?_
  show _ * x' (Function.invFun κ (κ c)) = _
  rw [Function.leftInverse_invFun hκ c]
  congr 1
  by_cases hc : κ c ≤ ρ a
  · rw [if_pos hc, ← hl_nat]; congr 1; omega
  · rw [if_neg hc, hl_neg _ (by omega)]

end SkewRibbonRecognition
