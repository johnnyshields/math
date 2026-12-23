-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/TerminalSignedExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/TerminalSignedExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/TerminalSignedExit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.TerminalCore
import SkewRibbonRecognition.Completion.OrdinaryActive
import SkewRibbonRecognition.BoundaryApp.EndpointCrossed

/-!
# The signed terminal comparison, as the completion consumes it

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The signed terminal comparison"
(`app:boundary`, `ge:terminal-signed`), in the form `TerminalSigned` of
`SkewRibbonRecognition.Completion.OrdinaryActive`: at an active pair of a positive ordinary
case-(a) finer whose `G`-pair or `P`-pair is terminal, at `δ > 0`, marked reflection or an
improving chart.

* `TerminalEndpoint`: the endpoint `s = v`, `t = 0` of a positive case-(a) finer at `δ > 0`, which
  the paper sends to `ge:endpoint-splice` (ordinary or EMPTY upper) and excludes by
  `ph:mixed-upper-sign` (mixed upper).
* `TerminalPPair`, `terminalPPair_of`: a terminal `P`-pair, transported by the whole antitranspose
  of `ph:transpose` (`terminal_P_any`).
* `MixedUpperEndpoint`, `terminalEndpoint_of`: `TerminalEndpoint` from `ph:endpoint-splice`
  (`EndpointSpliceStatement`) and the endpoint clause of `ph:mixed-upper-sign`.
* `terminalSigned_of`: `TerminalSigned` from `TerminalEndpoint` alone; every terminal `G`-pair, of
  either sign of `ε`, is `terminal_core_any`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`ge:terminal-signed`, the endpoint.**  At a positive case-(a) finer with contacts `s = v`,
`t = 0` and `δ > 0`: marked reflection or an improving chart (`ge:endpoint-splice` at an ordinary
or EMPTY upper; a mixed upper is excluded by `ph:mixed-upper-sign`). -/
def TerminalEndpoint : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → Reflection L ∨ ImprovingChart L

/-- **`ge:terminal-signed`, a terminal `P`-pair** (both `P` inputs at least `r`), which
`ph:transpose` carries to a terminal `G`-pair of the antitransposed comparison. -/
def TerminalPPair : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPair L.μ s t L.δ jk jk' i →
    (L.μ.period ≤ i ∧ L.μ.period ≤ i + ((L.μ.width : ℤ) - s - t)) → 0 < L.δ →
    Reflection L ∨ ImprovingChart L

/-- **`TerminalPPair`** from the endpoint: a terminal `P`-pair is `terminal_P_any`
(`ph:transpose` and `ge:terminal-signed` on the antitransposed comparison). -/
theorem terminalPPair_of (hE : TerminalEndpoint) : TerminalPPair := by
  intro n F H χ ψ L s t jk jk' i hc hW hca hph hpair hPt hδ
  obtain ⟨-, hi0, hine, hiN, hine', hiN', ⟨σ, -, -, hPeq⟩, hiε, -, -⟩ := hpair
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hn : L.μ.E.card < n := by
    have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
    exact this.trans hc.2.2.2.2.2
  rcases terminal_P_any hl hca hph hi0 hine hiN (by omega) hine' hiN' hPeq hPt.1 hPt.2 rfl
    hc.1.joint hn with ⟨w, hw⟩ | hχ | ⟨e1, e2⟩
  · exact Or.inl (rotate_equivTranslate_of_diagram L.legal (Or.inl hca) hw)
  · exact Or.inr hχ
  · have hs0 := hph.1; have ht0 := hph.2.2.1
    have hs : s = (L.μ.width : ℤ) := by omega
    have ht : t = 0 := by omega
    rw [hs, ht] at hph
    exact hE n F H χ ψ L hc hW hca hph hδ

/-- **`TerminalSigned`** from the endpoint: a terminal `G`-pair is `terminal_core_any`, a terminal
`P`-pair `terminalPPair_of`. -/
theorem terminalSigned_of (hE : TerminalEndpoint) : TerminalSigned := by
  intro n F H χ ψ L s t jk jk' i hc hW hca hph hpair hter hδ
  rcases hter with hG | hPt
  swap
  · exact terminalPPair_of hE n F H χ ψ L s t jk jk' i hc hW hca hph hpair hPt hδ
  obtain ⟨hjk', -, -, -, -, -, ⟨σ, -, hGeq, -⟩, -, -, -⟩ := hpair
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hn : L.μ.E.card < n := by
    have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
    exact this.trans hc.2.2.2.2.2
  have hJn : SkewRibbonPeriod.JointBelow n := hc.1.joint
  rcases terminal_core_any hl hca hph jk jk' hGeq hG.1 (by rw [hjk']; exact hG.2) hjk' hJn hn
    with ⟨w, hw⟩ | hχ | ⟨e1, e2⟩
  · exact Or.inl (rotate_equivTranslate_of_diagram L.legal (Or.inl hca) hw)
  · exact Or.inr hχ
  · have hs0 := hph.1; have ht0 := hph.2.2.1
    have hs : s = (L.μ.width : ℤ) := by omega
    have ht : t = 0 := by omega
    rw [hs, ht] at hph
    exact hE n F H χ ψ L hc hW hca hph hδ

/-- **`ph:mixed-upper-sign`, the endpoint clause.**  At a positive case-(a) finer, `s = v`, `t = 0`
is impossible under an actual mixed upper. -/
def MixedUpperEndpoint : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → χ.ω.case.IsMixed → False

/-- **`TerminalEndpoint`** from `ph:endpoint-splice` and the endpoint clause of
`ph:mixed-upper-sign`: an ordinary or EMPTY upper is `ge:endpoint-splice`
(`endpoint_splice_proved`); a mixed upper does not reach the endpoint. -/
theorem terminalEndpoint_of
    (hS : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → EndpointSpliceStatement L n)
    (hM : MixedUpperEndpoint) : TerminalEndpoint := by
  intro n F H χ ψ L hc hW hca hph hδ
  by_cases hmix : χ.ω.case.IsMixed
  · exact absurd (hM n F H χ ψ L hc hW hca hph hδ hmix) id
  obtain ⟨-, ⟨t, hE⟩, -, hw⟩ := hc.2.2.2.2.1
  have hv : 0 < L.μ.width := by
    have := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).width_pos
    have : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    omega
  have hy : EndpointHyp L := ⟨by unfold finerKind; rw [if_neg (by omega), hca], hph,
    ⟨⟨χ.ω.translate t, MarkedInner.isLegal_translate t hc.1.properF.2.2.2,
      by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩,
      by change ¬ (χ.ω.translate t).case.IsMixed; rw [MarkedInner.translate_case]; exact hmix⟩,
    by have : L.δ = (L.μ.width : ℤ) - L.w := rfl; omega⟩
  rcases endpoint_splice_proved L n hy (hS n F H χ ψ L hc) hc.1.joint with h | h
  · exact Or.inl h
  · exact Or.inr h

end SkewRibbonRecognition
