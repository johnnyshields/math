-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBOpposite.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBOpposite.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBOpposite.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBCoarse

/-!
# The opposite coarse pair `(V†, V'†)` and the opposite phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:gradient`.

* `oppPair_*`: the coarse pair `(AT V, AT V')` of the opposite field is connected, of the same span
  and card, coequal (`cellSchur_antitranspose`: `s_{V†} = ι(s_V)`), and not a translate of each other
  when `(V, V')` is not (`antitranspose_translate`).
* `oppPhases_slots`: the closed-word phases of the opposite field.  The opposite finer is `μ.anti`,
  of case `(b)` with the phases `(s, t)` of `μ` (`isPhases_anti`); its slots, read from
  `Xw_antitranspose`, `Yw_antitranspose`, are `Y†(s) = 1`, `X†(t) = 0`, `Y†(r + s) = 0`,
  `X†(r + t) = 1`.  Read in the case-(a) pattern `X(s*) = 0`, `Y(t*) = 1`, `X(r + s*) = 1`,
  `Y(r + t*) = 0` they give `s* = t`, `t* = s` as slot positions, so the keyed currents of the
  opposite field are those of `CaseBWaves` with no further phase: only `s` (the erased column) and `t`
  (the row that is absent) occur, and no independent `t*` is used.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

section Opp

variable {V V' : Diagram}

theorem oppPair_connected (hV : IsConnectedSkew V) : IsConnectedSkew (antitranspose V) :=
  isConnectedSkew_antitranspose hV

theorem oppPair_span (V : Diagram) : span (antitranspose V) = span V := span_antitranspose

theorem oppPair_card (V : Diagram) : (antitranspose V).card = V.card := card_antitranspose V

theorem oppPair_schur (h : cellSchur V = cellSchur V') :
    cellSchur (antitranspose V) = cellSchur (antitranspose V') := by
  rw [cellSchur_antitranspose, cellSchur_antitranspose, h]

theorem oppPair_ne (h : ∀ t : ℤ × ℤ, V' ≠ translate t V) :
    ∀ t : ℤ × ℤ, antitranspose V' ≠ translate t (antitranspose V) := by
  intro t ht
  apply h (atVec t)
  apply antitranspose_injective
  rw [ht, antitranspose_translate, atVec_atVec]

end Opp

/-- **The closed-word phases of the opposite field**: the opposite finer `μ.anti` has the phases
`(s, t)` and the slots `Y†(s) = 1`, `X†(t) = 0`, `Y†(r+s) = 0`, `X†(r+t) = 1`, which are the
case-(a) slots `X(s*) = 0`, `Y(t*) = 1`, `X(r+s*) = 1`, `Y(r+t*) = 0` at `(s*, t*) = (t, s)`
(`Y†(k) = 1 - X(k)`, `X†(k) = 1 - Y(k)`). -/
theorem oppPhases_slots {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ}
    (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) :
    μ.anti.IsPhases s t ∧ μ.anti.case = .b ∧
      Xw μ.E s = 0 ∧ Yw μ.E t = 1 ∧ Xw μ.E (μ.period + s) = 1 ∧ Yw μ.E (μ.period + t) = 0 ∧
      Yw (antitranspose μ.E) s = 1 ∧ Xw (antitranspose μ.E) t = 0 ∧
      Yw (antitranspose μ.E) (μ.period + s) = 0 ∧ Xw (antitranspose μ.E) (μ.period + t) = 1 := by
  have hLN : μ.IsLegalNonempty := ⟨hl, hW⟩
  obtain ⟨h1, h2, h3, h4⟩ := ordinary_slots hl hc hph hW
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hr, hsp⟩ := period_span hl
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  refine ⟨hLN.isPhases_anti hph, ?_, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [MarkedInner.anti_case, hc]; rfl
  · rw [Yw_antitranspose hJ (by omega) (by omega)]; omega
  · rw [Xw_antitranspose hJ (by omega) (by omega)]; omega
  · rw [Yw_antitranspose hJ (by omega) (by omega)]; omega
  · rw [Xw_antitranspose hJ (by omega) (by omega)]; omega

end SkewRibbonRecognition.Comparison
