-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannel.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainChannel.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionChannelFlags
import SkewRibbonRecognition.Completion.SourceReductionChannelScalar

/-!
# The main channel of the global scalar in kernel form

Appendix E.7 (`rt:principal-star`).  The main-channel term `Lm K Rm` of the sandwich is the
`(y₀, x₀)` entry of `(adj 𝖳) 𝖱⁻¹ (V₀ K U₀) 𝖲⁻¹ (adj 𝖳)`, times the two port scalars.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

section mainChannel

variable {m n F : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field F]

/-- **The main channel as a kernel entry.** -/
theorem main_channel_generic (N : Matrix m m F) (P : Matrix n m F) (Q0 : Matrix m n F)
    (K : Matrix (m ⊕ n) (m ⊕ n) F) (A Rinv Sinv B : Matrix n n F) (y0 x0 : n) (c d : F) :
    ((Matrix.of fun (_ : Unit) (y : n) => if y = y0 then c else 0) * A *
        (Rinv * borderV N P)) * K *
      (borderU N Q0 * Sinv * (B * Matrix.of fun (x : n) (_ : Unit) => if x = x0 then d else 0)) =
    Matrix.of fun _ _ => c * d * (A * Rinv * (borderV N P * K * borderU N Q0) * Sinv * B) y0 x0 := by
  have h : ((Matrix.of fun (_ : Unit) (y : n) => if y = y0 then c else 0) * A *
        (Rinv * borderV N P)) * K *
      (borderU N Q0 * Sinv * (B * Matrix.of fun (x : n) (_ : Unit) => if x = x0 then d else 0)) =
      (Matrix.of fun (_ : Unit) (y : n) => if y = y0 then c else 0) *
        (A * Rinv * (borderV N P * K * borderU N Q0) * Sinv * B) *
        Matrix.of fun (x : n) (_ : Unit) => if x = x0 then d else 0 := by
    simp only [Matrix.mul_assoc]
  rw [h]
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

end mainChannel


section eMain

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram}

/-- **The main channel of the actual source.**  `Lm K Rm` is the `(y₀, x₀)` entry of
`(adj 𝖳) 𝖱⁻¹ (V₀ K U₀) 𝖲⁻¹ (adj 𝖳)` times the two port scalars, for the restoration kernel
`eKernel K` of the source. -/
theorem e_mainChannel_kernel (y0 x0 : Fin (betaX V).card) (i0 : Fin (cutBp μ).card)
    (q' : Fin (cutBp μ).card)
    (K : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda)) :
    ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
                  (portXs V) s))) * K *
      (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0))) =
    Matrix.of fun _ _ =>
      (onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
          (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹) *
        (onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
          (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹) *
        (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t) *
          (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
          eKernel hl hc hph hW (V := V) K *
          (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
          adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t)) y0 x0 :=
  main_channel_generic _ _ _ K _ _ _ _ y0 x0 _ _

end eMain

end SkewRibbonRecognition
