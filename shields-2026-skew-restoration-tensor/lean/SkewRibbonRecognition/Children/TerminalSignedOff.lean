-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/TerminalSignedOff.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/TerminalSignedOff.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/TerminalSignedOff.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.TerminalSignedExit
import SkewRibbonRecognition.Children.EndpointOffScalar

/-!
# The signed terminal comparison off the main fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ge:terminal-signed` and
`ph:endpoint-splice`.  `TerminalEndpoint`, `TerminalPPair` and `TerminalSigned` conclude
`Reflection L ∨ ImprovingChart L` at every branch context, including one whose prescribed fiber
holds, where that conclusion is not asserted.  The copies carry the premise `¬ MainFiber H χ`.

* `TerminalSignedOff`, `terminalSignedOff_of`, `terminalEndpointOff_of`,
  `endpointSpliceStatementOff_of_scalar`, `terminalSignedOff_of_inputs`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial

def TerminalEndpointOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.W.Nonempty → L.μ.case = .a →
    L.μ.IsPhases (L.μ.width : ℤ) 0 → 0 < L.δ → Reflection L ∨ ImprovingChart L

def TerminalPPairOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPair L.μ s t L.δ jk jk' i →
    (L.μ.period ≤ i ∧ L.μ.period ≤ i + ((L.μ.width : ℤ) - s - t)) → 0 < L.δ →
    Reflection L ∨ ImprovingChart L

def TerminalSignedOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPair L.μ s t L.δ jk jk' i → TerminalPair L.μ s t jk i → 0 < L.δ →
    Reflection L ∨ ImprovingChart L

theorem terminalPPairOff_of (hE : TerminalEndpointOff) : TerminalPPairOff := by
  intro n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair hPt hδ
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
    exact hE n F H χ ψ L hc hmf hW hca hph hδ

theorem terminalSignedOff_of (hE : TerminalEndpointOff) : TerminalSignedOff := by
  intro n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair hter hδ
  rcases hter with hG | hPt
  swap
  · exact terminalPPairOff_of hE n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair hPt hδ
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
    exact hE n F H χ ψ L hc hmf hW hca hph hδ

/-- `ph:endpoint-splice` at every branch context off the main fiber, from its scalar identity. -/
theorem endpointSpliceStatementOff_of_scalar (hS : EndpointSpliceScalarOff) :
    ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ¬ MainFiber H χ → EndpointSpliceStatement L n := by
  intro n F H χ ψ L hc hmf hy
  exact Endpoints.endpointSplice_statement L n hc.2.2.2.2.2 (hS n F H χ ψ L hc hmf hy) hy

theorem terminalEndpointOff_of
    (hS : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ¬ MainFiber H χ → EndpointSpliceStatement L n)
    (hM : MixedUpperEndpoint) : TerminalEndpointOff := by
  intro n F H χ ψ L hc hmf hW hca hph hδ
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
  rcases endpoint_splice_proved L n hy (hS n F H χ ψ L hc hmf) hc.1.joint with h | h
  · exact Or.inl h
  · exact Or.inr h


theorem terminalSignedOff_of_inputs (hS : EndpointSpliceScalarOff) (hM : MixedUpperEndpoint) :
    TerminalSignedOff :=
  terminalSignedOff_of (terminalEndpointOff_of (endpointSpliceStatementOff_of_scalar hS) hM)

end SkewRibbonRecognition
