-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyMain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyScalar
import SkewRibbonRecognition.Completion.SelfEmptyHook

/-!
# The global scalar of the empty finer through the restoration kernel

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": at
`W = ∅` the left and right records are `α V₀` and `U₀ β` with coarse vectors `α, β`, so the
double sum against `K_Q` is the coarse bilinear form of the restoration kernel
`V₀ K U₀` (`bilinear_restore`, `e_globalScalar_kernelH`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section bilinear

variable {n m F : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Field F]

/-- **The bilinear form of two restored vectors is the restoration kernel's.** -/
theorem bilinear_restore (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (K : Matrix (n ⊕ m) (n ⊕ m) F) (α : Matrix Unit m F) (β : Matrix m Unit F) :
    ∑ a, ∑ b, (α * rowsV0 N P) () a * K a b * (colsU0 N Q0 * β) b () =
      ∑ x, ∑ y, α () x * restoreKernel N Q0 P K x y * β y () := by
  have h1 : ∑ a, ∑ b, (α * rowsV0 N P) () a * K a b * (colsU0 N Q0 * β) b () =
      ((α * rowsV0 N P) * K * (colsU0 N Q0 * β)) () () := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1]
  have h2 : (α * rowsV0 N P) * K * (colsU0 N Q0 * β) = α * restoreKernel N Q0 P K * β := by
    unfold restoreKernel
    simp only [Matrix.mul_assoc]
  rw [h2]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

end bilinear

section chain

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases 0 0)
  {V : Diagram}

/-- **The global scalar of the source of an empty finer, through the restoration kernel.** -/
theorem e_globalScalar_kernelH (hW : μ.W = ∅) (hV : IsConnectedSkew V) (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0H hl hc hph (V := V) ^ 2 *
        ∑ x, ∑ y,
          ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
              if y = y0 then (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) 0)⁻¹
              else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portXs V)
              (portYs V) 0 0) *
            (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portXs V))⁻¹) () x *
          eKernelH hl hc hph (V := V) (eRaisedH hl hc hph (V := V) Q) x y *
          ((natS hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portXs V)
              (portYs V) 0 0) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V))⁻¹
                else 0))) y () := by
  rw [e_globalScalar_emptyH hl hc hW hV Q y0 hy0 x0 hx0 hph]
  congr 1
  symm
  unfold eKernelH
  refine (bilinear_restore (F := FractionRing Lambda) _ _ _ _ _ _).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold eLeftVecSelH eRightVecSelH borderV borderU
  simp only [Matrix.mul_assoc]
  rfl

end chain

end SkewRibbonRecognition
