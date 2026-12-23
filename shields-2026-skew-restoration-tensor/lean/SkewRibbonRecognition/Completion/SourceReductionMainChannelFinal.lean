-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannelFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannelFinal.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannelFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMainChannelCleared

/-!
# The main channel of the raised source in cleared form

Appendix E.7 (`rt:principal-star`).  For the raised restoration kernel `eRaised Q` the main-channel
term of the sandwich is `(det N)⁻²` times the two port scalars times the `(y₀, x₀)` entry of
`(adj 𝖳) 𝖱⁻¹ (map (eKernelNum Q)) 𝖲⁻¹ (adj 𝖳)`, with the cleared kernel `eKernelNum Q` mapped
into the fraction field.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section finalChannel

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hV in
/-- **The kernel entry of the main channel of the raised source, cleared.** -/
theorem eKernel_raised_entry (Q : ℤ) (y0 x0 : Fin (betaX V).card) :
    (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t) *
          (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
          eKernel hl hc hph hW (V := V) (eRaised hl hc hph hW (V := V) Q) *
          (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
          adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t)) y0 x0 =
      (algebraMap Lambda (FractionRing Lambda)
          (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det)⁻¹ ^ 2 *
        (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t) *
          (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
          Matrix.of (fun x y => algebraMap Lambda (FractionRing Lambda)
            (eKernelNum hl hc hph hW (V := V) Q x y)) *
          (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
          adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t)) y0 x0 := by
  rw [eKernel_raised_matrix hl hc hph hW hV Q]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

end finalChannel

end SkewRibbonRecognition
