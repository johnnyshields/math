-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofsTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofsTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofsTransfer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs
import SkewRibbonRecognition.Reduction.OrdinaryTransfer

/-!
# The matched upper mark of a landing, from the mark transfer of `rt:preprocessing`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("the complete windows
agree as cell sets ... the mark-locality lemma transfers the full upper mark") as used by
`ph:activation` (`sec:comparison`).

What `rt:preprocessing` hands over, in the terms of this tree, is
`SkewGluing.MarkedInner.IsLegal.legal_transfer_of_cellSchur_eq`: for Schur-equal connected outers
`V`, `V'` of span at least two, the southwest-normalized composites `V ∘_μ J` and `V' ∘_μ J`
carry the same legal marks of each width `u < q`, with the same cells `W₋`, displacement `v` and
attachment case.

* `LandingData.transferMark L ω` is the mark on `U` obtained from a mark `ω` on `E`: the same
  displacement and case, and the cells `W₋` moved by `sw U - sw E`, the difference of the two
  southwest corners that the normalization removes.
* `transferMark_isLegal` is the transfer: it is legal exactly when `ω` is.
* `activationHyp_of_transfer` assembles `ActivationHyp` from a legal mark `ω` of width `w` on `E`,
  the whole-parent equality and the nonempty-upper condition, which are the two clauses of
  `ActivationHyp` that no mark transfer supplies.
* `activationHyp'_of_transfer` is the shared-overlap form `ActivationHyp'`, under
  `sw E = sw U`.  Without that equality the transferred cells `W₋` agree after the translation
  `transferShift`, which is the form the southwest-normalized paper reads
  (`transferMark_W`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

namespace Comparison

namespace LandingData

/-- The translation between the normalizations of `E` and `U`. -/
def transferShift (L : LandingData) : ℤ × ℤ := sw L.U - sw L.E

/-- The mark on `U` that the mark transfer of `rt:preprocessing` attaches to a mark `ω` on `E`. -/
def transferMark (L : LandingData) (ω : MarkedInner) : MarkedInner where
  E := L.U
  W := translate L.transferShift ω.W
  v := ω.v
  case := ω.case

theorem transferMark_W (L : LandingData) (ω : MarkedInner) :
    (L.transferMark ω).W = translate L.transferShift ω.W := rfl

theorem transferMark_E (L : LandingData) (ω : MarkedInner) : (L.transferMark ω).E = L.U := rfl

theorem transferMark_case (L : LandingData) (ω : MarkedInner) :
    (L.transferMark ω).case = ω.case := rfl

theorem transferMark_width (L : LandingData) (ω : MarkedInner) :
    (L.transferMark ω).width = ω.width := by
  simp only [MarkedInner.width, transferMark_W, span_translate]

/-- The transfer of `rt:preprocessing` carries a legal mark of width `w` on `E` to a legal mark
on `U`, and conversely. -/
theorem transferMark_isLegal_iff (L : LandingData) {ω : MarkedInner} (hE : ω.E = L.E)
    (hw : ω.width = L.w) : (L.transferMark ω).IsLegal ↔ ω.IsLegal := by
  have hFE : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose L.connV
  have hFU : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose L.connV'
  have hs : cellSchur L.V = cellSchur L.V' := L.schur_eq
  have key := L.legal.legal_transfer_of_cellSchur_eq L.connV L.connV' hs
    (by have := L.span_ge; omega) (u := L.w) L.w_lt
    (translate (-(sw L.E)) ω.W) ω.v ω.case
    (by rw [span_translate]; exact hw)
  have e1 : (ω.translate (-(sw L.E))) =
      ⟨normalize L.E, translate (-(sw L.E)) ω.W, ω.v, ω.case⟩ := by
    rw [← hE]; rfl
  have e2 : (L.transferMark ω).translate (-(sw L.U)) =
      ⟨normalize L.U, translate (-(sw L.E)) ω.W, ω.v, ω.case⟩ := by
    have h1 : SkewGluing.translate (-(sw L.U)) (translate L.transferShift ω.W) =
        translate (-(sw L.E)) ω.W := by
      rw [SkewGluing.translate_translate]
      congr 1
      unfold transferShift
      abel
    change (⟨SkewGluing.translate (-(sw L.U)) L.U,
      SkewGluing.translate (-(sw L.U)) (translate L.transferShift ω.W), ω.v, ω.case⟩ :
        MarkedInner) = _
    rw [h1]
    rfl
  rw [← MarkedInner.isLegal_translate_iff (-(sw L.U)), e2,
    ← MarkedInner.isLegal_translate_iff (-(sw L.E)) (ω := ω), e1]
  exact key.symm

/-- The matched narrow upper comparison, assembled from a legal mark `ω` of width `w` on `E` by
the mark transfer: the partner is `transferMark L ω`.  The whole-parent equality and the
nonempty-upper condition are the clauses that the transfer does not supply. -/
theorem activationHyp_of_transfer (L : LandingData) {ω : MarkedInner} (hl : ω.IsLegal)
    (hE : ω.E = L.E) (hw : ω.width = L.w)
    (hpar : cellSchur (twoCopy ω) = cellSchur (twoCopy (L.transferMark ω)))
    (hne : ¬ (ω.W = ∅ ∧ L.μ.case.IsMixed)) :
    ActivationHyp L ω (L.transferMark ω) :=
  ⟨hl, (L.transferMark_isLegal_iff hE hw).mpr hl, hE, rfl, hw,
    (L.transferMark_width ω).trans hw, hpar, hne⟩

/-- **The shared-overlap form** `ActivationHyp'` under equal southwest corners of `E` and `U`:
then the transfer moves nothing, and `ω.W = ω'.W` literally. -/
theorem activationHyp'_of_transfer (L : LandingData) {ω : MarkedInner} (hl : ω.IsLegal)
    (hE : ω.E = L.E) (hw : ω.width = L.w) (hsw : sw L.E = sw L.U)
    (hpar : cellSchur (twoCopy ω) = cellSchur (twoCopy (L.transferMark ω)))
    (hne : ¬ (ω.W = ∅ ∧ L.μ.case.IsMixed)) :
    ActivationHyp' L ω (L.transferMark ω) := by
  refine ⟨L.activationHyp_of_transfer hl hE hw hpar hne, ?_, rfl⟩
  rw [transferMark_W, transferShift, ← hsw, sub_self, translate_zero]

end LandingData

end Comparison

end SkewRibbonRecognition
