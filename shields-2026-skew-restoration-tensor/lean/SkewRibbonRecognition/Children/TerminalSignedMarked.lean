-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/TerminalSignedMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/TerminalSignedMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/TerminalSignedMarked.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.TerminalSignedOff
import SkewRibbonRecognition.Boundary.TerminalCoreMarked
import SkewRibbonRecognition.Children.OrdinaryFirstResponseMarked

/-!
# The signed terminal comparison with the mark-factor ratio

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ge:terminal-signed`: `TerminalSignedOff`
with `OrdinaryPairMarked` in place of `OrdinaryPair`.  The proof is that of `terminalSignedOff_of`,
with the terminal pair theorems of `Boundary/TerminalCoreMarked` and the mark factors
`A_{s,0}(W)`, `A_{v,t}(W)` from `markCofactor_data`.

* `TerminalSignedOffMarked`, `terminalSignedOffMarked_of`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial

def TerminalPPairOffMarked : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPairMarked L.μ s t L.δ jk jk' i →
    (L.μ.period ≤ i ∧ L.μ.period ≤ i + ((L.μ.width : ℤ) - s - t)) → 0 < L.δ →
    Reflection L ∨ ImprovingChart L

def TerminalSignedOffMarked : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → ¬ MainFiber H χ → L.μ.W.Nonempty → L.μ.case = .a → L.μ.IsPhases s t →
    OrdinaryPairMarked L.μ s t L.δ jk jk' i → TerminalPair L.μ s t jk i → 0 < L.δ →
    Reflection L ∨ ImprovingChart L

theorem terminalPPairOffMarked_of (hE : TerminalEndpointOff) : TerminalPPairOffMarked := by
  intro n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair hPt hδ
  unfold OrdinaryPairMarked OrdinaryPairMarkedQ at hpair
  obtain ⟨-, hi0, hine, hiN, hine', hiN', ⟨σ, -, hPeq⟩, hiε, -, -⟩ := hpair
  obtain ⟨hm1, hm2, hm1v, hm2v⟩ := markCofactor_data L.legal hca hph hW
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hn : L.μ.E.card < n := by
    have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
    exact this.trans hc.2.2.2.2.2
  rcases terminal_P_any_marked hl hca hph hm1 hm2 hm1v hm2v hi0 hine hiN (by omega) hine' hiN' hPeq hPt.1 hPt.2 rfl
    hc.1.joint hn with ⟨w, hw⟩ | hχ | ⟨e1, e2⟩
  · exact Or.inl (rotate_equivTranslate_of_diagram L.legal (Or.inl hca) hw)
  · exact Or.inr hχ
  · have hs0 := hph.1; have ht0 := hph.2.2.1
    have hs : s = (L.μ.width : ℤ) := by omega
    have ht : t = 0 := by omega
    rw [hs, ht] at hph
    exact hE n F H χ ψ L hc hmf hW hca hph hδ

theorem terminalSignedOffMarked_of (hE : TerminalEndpointOff) : TerminalSignedOffMarked := by
  intro n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair hter hδ
  rcases hter with hG | hPt
  swap
  · exact terminalPPairOffMarked_of hE n F H χ ψ L s t jk jk' i hc hmf hW hca hph hpair hPt hδ
  unfold OrdinaryPairMarked OrdinaryPairMarkedQ at hpair
  obtain ⟨hjk', -, -, -, -, -, ⟨σ, hGeq, -⟩, -, -, -⟩ := hpair
  obtain ⟨hm1, hm2, hm1v, hm2v⟩ := markCofactor_data L.legal hca hph hW
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hW⟩
  have hn : L.μ.E.card < n := by
    have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
    exact this.trans hc.2.2.2.2.2
  have hJn : SkewRibbonPeriod.JointBelow n := hc.1.joint
  rcases terminal_core_any_marked hl hca hph jk jk' hm1 hm2 hm1v hm2v hGeq hG.1 (by rw [hjk']; exact hG.2) hjk' hJn hn
    with ⟨w, hw⟩ | hχ | ⟨e1, e2⟩
  · exact Or.inl (rotate_equivTranslate_of_diagram L.legal (Or.inl hca) hw)
  · exact Or.inr hχ
  · have hs0 := hph.1; have ht0 := hph.2.2.1
    have hs : s = (L.μ.width : ℤ) := by omega
    have ht : t = 0 := by omega
    rw [hs, ht] at hph
    exact hE n F H χ ψ L hc hmf hW hca hph hδ

end SkewRibbonRecognition
