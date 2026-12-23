-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplMatchedNormalized.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplMatchedNormalized.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplMatchedNormalized.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LandingSwNormalized
import SkewRibbonRecognition.Completion.LandingNormalizeCurrent
import SkewRibbonRecognition.Completion.LandingMates
import SkewRibbonRecognition.Completion.MatchedUpper
import SkewRibbonRecognition.Children.SplRecognitionMatched

/-!
# The matched upper pair is a statement about a normalized landing

`MatchedUpper L` asks for marks `ω`, `ω'` with `ω.E = L.E`, `ω'.E = L.U` and `ω.W = ω'.W`.  For a
nonempty `W` this forces `sw L.E = sw L.U` (`sw_eq_of_matchedUpper`): both marks contain `sw` of
their inner in `W`, and `W` sits inside both inners.  `sw` is not preserved by translating `V'`,
so `MatchedUpper L` fails at a landing whose outers are placed at different translates
(`not_matchedUpper_of_sw_ne`).  The repair is to ask for it at `L.normalizeV`, where the corners
agree (`LandingData.sw_normalizeV`), and transfer the activation statement back to `L`
(`activationStatement_of_matched_normalized`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem sw_eq_of_matchedUpper {L : LandingData} {ω ω' : MarkedInner} (h : ActivationHyp' L ω ω')
    (hW : ω.W.Nonempty) : sw L.E = sw L.U := by
  obtain ⟨⟨hl, hl', hE, hU, -, -, -, -⟩, hWW, -⟩ := h
  have n1 := hl.isNonemptyMark hW
  have n2 := hl'.isNonemptyMark (hWW ▸ hW)
  obtain ⟨-, -, hWE, -, hsw1, -, -⟩ := n1
  obtain ⟨-, -, hWU, -, hsw2, -, -⟩ := n2
  rw [← hWW] at hWU hsw2
  have cE : IsConnectedSkew L.E := hE ▸ hl.1.1
  have cU : IsConnectedSkew L.U := hU ▸ hl'.1.1
  rw [hE] at hWE hsw1
  rw [hU] at hWU hsw2
  have a1 : sw L.E ∈ L.U := hWU hsw1
  have a2 : sw L.U ∈ L.E := hWE hsw2
  have c1 := content_sw_le a1
  have c2 := content_sw_le a2
  have hc : content (sw L.E) = minContent L.U := by
    rw [← content_sw cU.2.1]; omega
  exact MarkedInner.eq_sw_of_content cU a1 hc

/-- **The obstruction.**  A landing whose sources have different southwest corners carries no
matched upper pair with a nonempty overlap. -/
theorem not_matchedUpper_of_sw_ne {L : LandingData} (hne : sw L.E ≠ sw L.U)
    {ω ω' : MarkedInner} (h : ActivationHyp' L ω ω') : ω.W = ∅ := by
  by_contra hW
  exact hne (sw_eq_of_matchedUpper h (Finset.nonempty_iff_ne_empty.mpr hW))

/-- Every branch landing, normalized, carries the matched upper pair. -/
def MatchedBranchN : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    MatchedUpper L.normalizeV

theorem activationStatement_of_matched_normalized {L : LandingData}
    (h : MatchedUpper L.normalizeV) : ActivationStatement L := by
  have hA := activationStatement_of_matched h
  have hV := L.connV
  have hV' := L.connV'
  have hEc : IsConnectedSkew L.E := L.legal.isConnectedSkew_compose hV
  have hUc : IsConnectedSkew L.U := L.legal.isConnectedSkew_compose hV'
  have e1 : L.normalizeV.E = translate (L.μ.outerShift (-(sw L.V))) L.E :=
    MarkedInner.compose_translate_outer _ hV.2.1 L.μ
  have e2 : L.normalizeV.U = translate (L.μ.outerShift (-(sw L.V'))) L.U :=
    MarkedInner.compose_translate_outer _ hV'.2.1 L.μ
  have hQ : L.normalizeV.Q = L.Q := by
    unfold LandingData.Q LandingData.S
    rw [e1, span_translate]; rfl
  have hNE : IsConnectedSkew L.normalizeV.E := L.legal.isConnectedSkew_compose
    (isConnectedSkew_normalize hV)
  have hNU : IsConnectedSkew L.normalizeV.U := L.legal.isConnectedSkew_compose
    (isConnectedSkew_normalize hV')
  have b1 : L.E = translate (-(L.μ.outerShift (-(sw L.V)))) L.normalizeV.E := by
    rw [e1, translate_translate, neg_add_cancel, translate_zero]
  have b2 : L.U = translate (-(L.μ.outerShift (-(sw L.V')))) L.normalizeV.U := by
    rw [e2, translate_translate, neg_add_cancel, translate_zero]
  refine ⟨(L.currentEq_normalizeV).mp hA.1, ?_, ?_⟩
  · have := mates_translate hNE (-(L.μ.outerShift (-(sw L.V)))) hA.2.1
    rw [← b1] at this
    rw [hQ] at this
    exact this
  · have := mates_translate hNU (-(L.μ.outerShift (-(sw L.V')))) hA.2.2
    rw [← b2] at this
    rw [hQ] at this
    exact this

theorem mixedPrivateChildrenA_of_matchedN (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranchN) :
    MixedPrivateChildrenA :=
  mixedPrivateChildrenA_of_halfTurn_private hHT
    (fun n F H χ ψ L s t j k hb hc hw hact hph hjk hAct hpriv => by
      have hA := activationStatement_of_matched_normalized (hMU n F H χ ψ L hb)
      exact matrixPowers_conclusion L
        (mixedMatrixPowersOutcome_private_of_atlas n F H χ ψ L s t j k hb hA.2.1 hA.1 hc hw hph
          hjk hAct hpriv))

/-- **The headline with the matched pair at the normalized landing.** -/
theorem recognition_combined_curLN (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (R : RecognitionResiduals)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hHT : MixedPrivateChildrenHT) (hMU : MatchedBranchN) :
    Recognition :=
  recognition_combined_curL hΨ hAW hTP hH R hM hPS hMFA (mixedPrivateChildrenA_of_matchedN hHT hMU)

end SkewRibbonRecognition
