-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannelCleared.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannelCleared.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannelCleared.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMainChannel
import SkewRibbonRecognition.Completion.SourceReductionMaskOrd

/-!
# The restoration kernel of the raised source as a scaled cleared kernel

Appendix E.7 (`rt:principal-star`).  The matrix `eKernel (eRaised Q)` is the cleared kernel
`eKernelNum Q` mapped into the fraction field and scaled by `(det N)⁻²`; this is the form in which
the main channel `e_mainChannel_kernel` meets the normalized mask budget.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section clearedChannel

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hV in
/-- **The raised kernel is `(det N)⁻²` times the image of the cleared kernel.** -/
theorem eKernel_raised_matrix (Q : ℤ) :
    eKernel hl hc hph hW (V := V) (eRaised hl hc hph hW (V := V) Q) =
      ((algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det)⁻¹ ^ 2) •
        Matrix.of fun x y =>
          algebraMap Lambda (FractionRing Lambda) (eKernelNum hl hc hph hW (V := V) Q x y) := by
  ext x y
  rw [eKernel_raised_eq hl hc hph hW hV]
  simp

end clearedChannel

end SkewRibbonRecognition
