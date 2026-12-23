-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionChannelExpand.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionChannelExpand.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionChannelExpand.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionChannelScalar

/-!
# The four channels of the global scalar

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and
the tail observation"): the left record is a main part `σ₀⁻¹ e_{y₀} (adj 𝖳) 𝖱⁻¹ V₀` plus the native
seed `η det 𝖳 · e_p E_N`, and likewise on the right.  The double sum
`Σ Lv_i (K_Q)_{ij} Rv_j` is therefore the sum of four bilinear forms
(`e_globalScalar_channels`): main (`LE_LK_QE_RR`), native-left, native-right and native/native.  The
main channel is `(row)(V₀ K_Q U₀)(col)`, that is, the restoration kernel `eKernel` sandwiched
between port vectors.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-- A double sum against a row and a column is the corresponding matrix entry. -/
theorem sum_bilinear_matrix {ι F : Type*} [Fintype ι] [CommSemiring F] (A : Matrix Unit ι F)
    (K : Matrix ι ι F) (C : Matrix ι Unit F) :
    ∑ i, ∑ j, A () i * K i j * C j () = (A * K * C) () () := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Four channels of a bilinear form against a sum of two rows and a sum of two columns. -/
theorem sum_bilinear_four {ι F : Type*} [Fintype ι] [CommSemiring F]
    (A B : Matrix Unit ι F) (K : Matrix ι ι F) (C D : Matrix ι Unit F) (a b : F) :
    ∑ i, ∑ j, (A + a • B) () i * K i j * (C + b • D) j () =
      (A * K * C) () () + b * (A * K * D) () () + a * (B * K * C) () () +
        a * b * (B * K * D) () () := by
  rw [sum_bilinear_matrix]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

section channelExpand

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV

/-- **S1b, the four channels at native flags.**  With `Lm`, `Ln` the main and native parts of the
left record and `Rm`, `Rn` those of the right record, `𝒢_Q(E) = K₀² (Lm K Rm + … )`. -/
theorem e_globalScalar_channels (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hqflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (ha : eRows (μ := μ) (s := s) V (Sum.inl q) = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inl p) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    ∃ (Lm Ln : Matrix Unit ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda))
      (Rm Rn : Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) Unit (FractionRing Lambda))
      (a b : FractionRing Lambda),
      (∀ i, eLeftVec hl hc hph hW y0 i0 p i = (Lm + a • Ln) () i) ∧
      (∀ j, eRightVec hl hc hph hW x0 q' q j = (Rm + b • Rn) j ()) ∧
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
        eK0 hl hc hph hW (V := V) ^ 2 *
          ((Lm * eRaised hl hc hph hW (V := V) Q * Rm) () () +
            b * (Lm * eRaised hl hc hph hW (V := V) Q * Rn) () () +
            a * (Ln * eRaised hl hc hph hW (V := V) Q * Rm) () () +
            a * b * (Ln * eRaised hl hc hph hW (V := V) Q * Rn) () ()) := by
  refine ⟨_, _, _, _, _, _, fun i => rfl, fun j => rfl, ?_⟩
  rw [e_globalScalar_records hl hc hph hW hV Q y0 hy0 i0 p hp hflag x0 hx0 q' q hq hqflag ha hb,
    ← sum_bilinear_four]
  rfl

end channelExpand

end SkewRibbonRecognition
