-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyScalar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyScalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyScalar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionChannelScalarH

/-!
# The global scalar of the source of an empty finer through the two records

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer", with the
source records of `rt:principal-star` ("All four channels and the tail observation") run at
`HasPhases 0 0`: for a legal case-(a) mark with `W = ∅` the phases are `s = t = 0 = v`, so both
extreme flags of `E = V ∘_μ J` are coarse ports and the selected records apply.

* `e_globalScalar_emptyH`: `𝒢_Q(E) = K₀² · (left record) K_Q (right record)`, with the explicit
  coarse records `eLeftVecSelH`, `eRightVecSelH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-- **The global scalar of the source of an empty finer.** -/
theorem e_globalScalar_emptyH {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    (hW : μ.W = ∅) {V : Diagram} (hV : IsConnectedSkew V) (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (hph : μ.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0H hl hc hph (V := V) ^ 2 *
        ∑ i, ∑ j, eLeftVecSelH hl hc hph y0 i * eRaisedH hl hc hph (V := V) Q i j *
          eRightVecSelH hl hc hph x0 j := by
  have hv0 : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
  obtain ⟨hr, hsp⟩ := period_span hl
  refine e_globalScalar_vectorsH hl hc hph hV Q (Sum.inr x0) (Sum.inr y0) ?_ ?_ _ _
    (eLeft_adj_selH hl hc hph hV rfl y0 hy0) (eRight_adj_selH hl hc hph hV (by rw [hv0]; rfl) x0 hx0)
  · have hE : IsConnectedSkew (μ.compose V) := hl.isConnectedSkew_compose hV
    have h1 := Comparison.span_eq_xi_zero hE
    have h2 := MarkedInner.span_compose hV hl
    rw [← h1, h2]
    simp [eRows, hx0, hv0, mul_comm]
  · rw [(cellProfile (μ.compose V)).2.zeta_last]
    simp [eColsH, hy0]

end SkewRibbonRecognition
