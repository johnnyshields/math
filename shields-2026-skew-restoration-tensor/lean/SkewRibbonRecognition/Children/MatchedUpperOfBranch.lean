-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MatchedUpperOfBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MatchedUpperOfBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MatchedUpperOfBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Completion.MatchedUpper
import SkewRibbonRecognition.Completion.MatchedMarksNormalized
import SkewRibbonRecognition.Completion.MatchedCurrentBranch

/-!
# The matched upper pair of a branch landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("The mark-locality lemma
transfers the full upper mark"): at a landing of a branch context off the main fiber, the original
upper mark `χ.ω`, translated onto `normalize L.E`, and its transfer to `normalize L.U` form the
matched upper pair `ActivationHyp' L.normalizeV ω ω'`, with the same overlap `W` and attachment
case as `χ.ω`.  The equal two-copy Schur functions are `twoCopy_eq_ordinary`, `twoCopy_eq_mixed`
and `twoCopy_eq_of_empty`, the inputs of `currentEq_of_branch_aux`.

* `matchedActivation_of_branch`, `matchedUpper_of_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

set_option maxHeartbeats 1600000 in
-- the branch context and the readout lemmas elaborate slowly
theorem matchedActivation_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) :
    ∃ ω ω' : MarkedInner, ActivationHyp' L.normalizeV ω ω' ∧ ω.case = χ.ω.case := by
  classical
  have h2 : χ.D.card = 2 := by
    by_contra hne
    exact hmf (dominoProbeLarge n F H χ ψ hb.1 hb.2.1 (by have := hb.1.properF.2.1; omega))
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
  set ω0 := χ.ω.translate (-(sw L.E) - t) with hω0
  have hC : cellSchur (twoCopy ω0) =
      cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case)) := by
    rcases Nat.eq_zero_or_pos L.w with hw0 | hwpos
    · exact twoCopy_eq_of_empty hb h2 hw0 ω0 hl hE0 hw hU0
    · have hDdom : IsDomino χ.D := ribbon_two_isDomino hO.ribbon h2
      by_cases hm : χ.ω.case.IsMixed
      · exact twoCopy_eq_mixed hO hp hDdom hm hwid.symm hη hU (-(sw L.E) - t)
          (by rw [hwL]; exact hwpos) hU0
      · exact twoCopy_eq_ordinary hO hp hDdom hm hwid.symm hη hU (-(sw L.E) - t)
          (by rw [hwL]; exact hwpos) hU0
  have hD := not_mixed_empty_of_branch hb hmf hw
  obtain ⟨ω, ω', s, s', hωe, hω'e, hl1, hl2, hE', hU', hw1, hw2, hW, hc⟩ :=
    matched_marks_normalized L ω0 hl hE0 hw hU0
  refine ⟨ω, ω', ⟨⟨hl1, hl2, hE', hU', hw1, hw2, ?_, ?_⟩, hW, hc⟩, ?_⟩
  · rw [hωe, hω'e]
    exact (cellSchur_twoCopy_translate s ω0).trans
      (hC.trans (cellSchur_twoCopy_translate s' _).symm)
  · rw [hωe]
    simp only [MarkedInner.translate_W]
    intro ⟨h1, h2'⟩
    apply hD ⟨?_, h2'⟩
    unfold SkewGluing.translate at h1
    exact Finset.image_eq_empty.mp h1
  · rw [hωe]; simp [hω0]

/-- **The matched upper pair of a branch landing, at the landing with normalized coarse factors**
(`rt:preprocessing`), off the main fiber. -/
theorem matchedUpper_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) : MatchedUpper L.normalizeV :=
  (matchedActivation_of_branch hb hmf).elim fun ω h => h.elim fun ω' h => ⟨ω, ω', h.1⟩

end SkewRibbonRecognition
