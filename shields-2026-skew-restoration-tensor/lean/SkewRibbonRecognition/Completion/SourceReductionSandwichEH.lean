-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichEH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichEH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSandwichEH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSandwich
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Completion.SourceReductionMaskBorderedH
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The global scalar of the actual source as a sandwich of the bordered matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The whole negative
mask"): the global scalar `𝒢_Q` of the source `E = V ∘_μ J` is
`(adj 𝐌 · K_Q · adj 𝐌)(b, a)` for the bordered matrix `𝐌` and its raised matrix `K_Q`, at the
column `b` of the least column beta value and the row `a` of the greatest row beta value
(`e_globalScalar_sandwichH`).  Over the fraction field, when `det 𝐌 ≠ 0`, this is
`(det 𝐌)² (𝐌⁻¹ K_Q 𝐌⁻¹)(b, a)` (`e_globalScalar_invH`), to which the four-channel splitting
`e_four_channelsH` applies.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section sandwichE

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
  {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hV in
/-- **The global scalar of the source is the sandwich of its bordered matrix.** -/
theorem e_globalScalar_sandwichH (Q : ℤ)
    (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eColsH (μ := μ) (s := s) (t := t) V hl hc hph b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      (adjugate (eBorderedH hl hc hph V) * eRaisedH hl hc hph (V := V) Q *
        adjugate (eBorderedH hl hc hph V)) b a := by
  unfold diagramGlobalScalar
  rw [globalScalar_eq_sandwich (cellProfile (μ.compose V)).2
    (eRows (μ := μ) (s := s) V) (eColsH (μ := μ) (s := s) (t := t) V hl hc hph)
    (eRows_injectiveH hl hc hph hV) (eCols_injectiveH hl hc hph hV)
    (eRows_imageH hl hc hph hV) (eCols_imageH hl hc hph hV) Q a b ha hb]
  set f := algebraMap Lambda (FractionRing Lambda)
  have hM : eBorderedH hl hc hph V =
      (Matrix.of fun a b => hh (eRows (μ := μ) (s := s) V a -
        eColsH (μ := μ) (s := s) (t := t) V hl hc hph b)).map f := by
    rw [eBordered_eq_ofLabelsH hl hc hph]
    ext a b; simp [hΛ, f]
  have hK : eRaisedH hl hc hph (V := V) Q =
      (Matrix.of fun a b => hh (Q + eRows (μ := μ) (s := s) V a -
        eColsH (μ := μ) (s := s) (t := t) V hl hc hph b)).map f := by
    ext a b; simp [eRaisedH, hΛ, f]
  rw [hM, hK, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
    ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

include hl hc hph hV in
/-- **The global scalar through the inverse of the bordered matrix.** -/
theorem e_globalScalar_invH (hM : IsUnit (eBorderedH hl hc hph V).det) (Q : ℤ)
    (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eColsH (μ := μ) (s := s) (t := t) V hl hc hph b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      (eBorderedH hl hc hph V).det ^ 2 *
        ((eBorderedH hl hc hph V)⁻¹ * eRaisedH hl hc hph (V := V) Q *
          (eBorderedH hl hc hph V)⁻¹) b a := by
  rw [e_globalScalar_sandwichH hl hc hph hV Q a b ha hb]
  have hadj : adjugate (eBorderedH hl hc hph V) =
      (eBorderedH hl hc hph V).det • (eBorderedH hl hc hph V)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hM, one_smul]
  rw [hadj]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

end sandwichE

end SkewRibbonRecognition
