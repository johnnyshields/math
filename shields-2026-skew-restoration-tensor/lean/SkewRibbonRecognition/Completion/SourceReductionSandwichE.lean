-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichE.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichE.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichE.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSandwich
import SkewRibbonRecognition.Completion.SourceReductionMaskBordered
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The global scalar of the actual source as a sandwich of the bordered matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The whole negative
mask"): the global scalar `𝒢_Q` of the source `E = V ∘_μ J` is
`(adj 𝐌 · K_Q · adj 𝐌)(b, a)` for the bordered matrix `𝐌` and its raised matrix `K_Q`, at the
column `b` of the least column beta value and the row `a` of the greatest row beta value
(`e_globalScalar_sandwich`).  Over the fraction field, when `det 𝐌 ≠ 0`, this is
`(det 𝐌)² (𝐌⁻¹ K_Q 𝐌⁻¹)(b, a)` (`e_globalScalar_inv`), to which the four-channel splitting
`e_four_channels` applies.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section sandwichE

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **The global scalar of the source is the sandwich of its bordered matrix.** -/
theorem e_globalScalar_sandwich (Q : ℤ)
    (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      (adjugate (eBordered hl hc hph hW V) * eRaised hl hc hph hW (V := V) Q *
        adjugate (eBordered hl hc hph hW V)) b a := by
  unfold diagramGlobalScalar
  rw [globalScalar_eq_sandwich (cellProfile (μ.compose V)).2
    (eRows (μ := μ) (s := s) V) (eCols (μ := μ) (s := s) (t := t) V hl hc hph hW)
    (eRows_injective hl hc hph hW hV) (eCols_injective hl hc hph hW hV)
    (eRows_image hl hc hph hW hV) (eCols_image hl hc hph hW hV) Q a b ha hb]
  set f := algebraMap Lambda (FractionRing Lambda)
  have hM : eBordered hl hc hph hW V =
      (Matrix.of fun a b => hh (eRows (μ := μ) (s := s) V a -
        eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b)).map f := by
    rw [eBordered_eq_ofLabels hl hc hph hW]
    ext a b; simp [hΛ, f]
  have hK : eRaised hl hc hph hW (V := V) Q =
      (Matrix.of fun a b => hh (Q + eRows (μ := μ) (s := s) V a -
        eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b)).map f := by
    ext a b; simp [eRaised, hΛ, f]
  rw [hM, hK, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
    ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

include hl hc hph hW hV in
/-- **The global scalar through the inverse of the bordered matrix.** -/
theorem e_globalScalar_inv (hM : IsUnit (eBordered hl hc hph hW V).det) (Q : ℤ)
    (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      (eBordered hl hc hph hW V).det ^ 2 *
        ((eBordered hl hc hph hW V)⁻¹ * eRaised hl hc hph hW (V := V) Q *
          (eBordered hl hc hph hW V)⁻¹) b a := by
  rw [e_globalScalar_sandwich hl hc hph hW hV Q a b ha hb]
  have hadj : adjugate (eBordered hl hc hph hW V) =
      (eBordered hl hc hph hW V).det • (eBordered hl hc hph hW V)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hM, one_smul]
  rw [hadj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end sandwichE

end SkewRibbonRecognition
