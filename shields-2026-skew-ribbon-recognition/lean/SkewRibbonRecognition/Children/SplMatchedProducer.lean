/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.MatchedCurrentBranch
import SkewRibbonRecognition.Completion.MatchedTwoCopyEmpty
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Children.SplMatchedNormalized

/-!
# The matched pair at a normalized branch landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation`: for a branch landing in
which the prescribed fiber fails, the width-`w` legal marks \(\chi.\omega\) and the upper mark
(translated to the normalized landing) are an activation pair `ActivationHyp'`.

* `matchedUpper_of_marks`: legal marks of the original width on the normalized outers with equal
  two-copy Schur functions give `MatchedUpper L.normalizeV`.
* `matchedUpper_normalizeV_of_branch`: the branch-context producer.
* `matchedBranchN_of_not_mainFiber`: `MatchedBranchN` for the branch contexts where the
  prescribed fiber fails.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem matchedUpper_of_marks (L : LandingData) (ω0 : MarkedInner) (hl : ω0.IsLegal)
    (hE0 : ω0.E = SkewGluing.normalize L.E) (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal)
    (hC : cellSchur (twoCopy ω0) =
      cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case)))
    (hD : ¬ (ω0.W = ∅ ∧ L.μ.case.IsMixed)) : MatchedUpper L.normalizeV := by
  obtain ⟨ω, ω', s, s', rfl, rfl, hl1, hl2, hE, hU, hw1, hw2, hW, hc⟩ :=
    matched_marks_normalized L ω0 hl hE0 hw hU0
  refine ⟨_, _, ⟨hl1, hl2, hE, hU, hw1, hw2, ?_, ?_⟩, hW, hc⟩
  · rw [cellSchur_twoCopy_translate, cellSchur_twoCopy_translate]; exact hC
  · simp only [MarkedInner.translate_W]
    intro ⟨h1, h2⟩
    apply hD ⟨?_, h2⟩
    unfold SkewGluing.translate at h1
    exact Finset.image_eq_empty.mp h1

set_option maxHeartbeats 1600000 in
-- the branch context and the readout lemmas elaborate slowly
theorem matchedUpper_normalizeV_of_branch_aux {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (h2 : χ.D.card = 2) : MatchedUpper L.normalizeV := by
  classical
  have hb' := hb
  obtain ⟨hO, hp, ⟨hrib, hwid⟩, -, ⟨b, ⟨t1, hE1⟩, ⟨t2, hU2⟩, hwL⟩, -⟩ := hb'
  have hχ := hO.properF
  have hωl : χ.ω.IsLegal := hχ.2.2.2
  set t : ℤ × ℤ := -t1 with ht
  have hE : χ.ω.E = translate t L.E := by
    rw [hE1, translate_translate, ht, neg_add_cancel, translate_zero]
  set η₂ : MarkedInner := (if b then ψ.rotate else ψ).ω with hη₂
  have hη : η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate := by
    rw [hη₂]; cases b <;> simp [Chart.rotate]
  have hU : η₂.E = translate (-t2) L.U := by
    rw [hU2, translate_translate, neg_add_cancel, translate_zero]
  have hE0 : (χ.ω.translate (-(sw L.E) - t)).E = SkewGluing.normalize L.E := by
    rw [MarkedInner.translate_E, hE, translate_translate]
    unfold SkewGluing.normalize
    congr 1
    abel
  have hl : (χ.ω.translate (-(sw L.E) - t)).IsLegal := MarkedInner.isLegal_translate _ hωl
  have hw : (χ.ω.translate (-(sw L.E) - t)).width = L.w := by
    rw [MarkedInner.width_translate]; exact hwL
  have hwr : ((χ.ω.translate (-(sw L.E) - t)).width : ℤ) < L.μ.period := by
    rw [hw]; exact L.w_lt
  have hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) (χ.ω.translate (-(sw L.E) - t)).W
      (χ.ω.translate (-(sw L.E) - t)).v (χ.ω.translate (-(sw L.E) - t)).case).IsLegal := by
    have key := (L.mark_transfer hwr _ (χ.ω.translate (-(sw L.E) - t)).v
      (χ.ω.translate (-(sw L.E) - t)).case rfl).mp
    apply key
    have e : χ.ω.translate (-(sw L.E) - t) = MarkedInner.mk (SkewGluing.normalize L.E)
        (χ.ω.translate (-(sw L.E) - t)).W (χ.ω.translate (-(sw L.E) - t)).v
        (χ.ω.translate (-(sw L.E) - t)).case := by
      rw [← hE0]
    rw [← e]
    exact hl
  have hD := not_mixed_empty_of_branch hb hmf hw
  rcases Nat.eq_zero_or_pos L.w with hw0 | hwpos
  · exact matchedUpper_of_marks L _ hl hE0 hw hU0
      (twoCopy_eq_of_empty hb h2 hw0 _ hl hE0 hw hU0) hD
  · have hDdom : IsDomino χ.D := ribbon_two_isDomino hO.ribbon h2
    have hC : cellSchur (twoCopy (χ.ω.translate (-(sw L.E) - t))) =
        cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U)
          (χ.ω.translate (-(sw L.E) - t)).W (χ.ω.translate (-(sw L.E) - t)).v
          (χ.ω.translate (-(sw L.E) - t)).case)) := by
      by_cases hm : χ.ω.case.IsMixed
      · exact twoCopy_eq_mixed hO hp hDdom hm hwid.symm hη hU (-(sw L.E) - t)
          (by rw [hwL]; exact hwpos) hU0
      · exact twoCopy_eq_ordinary hO hp hDdom hm hwid.symm hη hU (-(sw L.E) - t)
          (by rw [hwL]; exact hwpos) hU0
    exact matchedUpper_of_marks L _ hl hE0 hw hU0 hC hD

theorem matchedUpper_normalizeV_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) :
    MatchedUpper L.normalizeV := by
  have hO := hb.1
  have hp := hb.2.1
  have h2 : χ.D.card = 2 := by
    by_contra hne
    exact hmf (dominoProbeLarge n F H χ ψ hO hp (by have := hO.properF.2.1; omega))
  exact matchedUpper_normalizeV_of_branch_aux hb hmf h2

/-- `MatchedBranchN` restricted to the branch contexts where the prescribed fiber fails: the only
contexts that reach the activation. -/
def MatchedBranchNFail : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ MainFiber H χ → MatchedUpper L.normalizeV

theorem matchedBranchNFail : MatchedBranchNFail :=
  fun _ _ _ _ _ _ hb hmf => matchedUpper_normalizeV_of_branch hb hmf

end SkewRibbonRecognition
