-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/GlobalScalarBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/GlobalScalarBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/GlobalScalarBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Completion.GlobalScalarMatched
import SkewRibbonRecognition.Completion.MatchedTwoCopyEmpty

/-!
# The global scalars of a landing in the failing branch

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation`, `ph:current` for the landing of
a branch context in which the prescribed fiber fails: the matched-branch construction of
`currentEq_of_branch_aux`, ending in the equality of the global scalars `𝒢_Q(E) = 𝒢_Q(U)` instead
of `CurrentEq`.  The original upper is required to be empty or ordinary of positive width
(`hup`); at a mixed upper only `CurrentEq` is proved in the tree.

* `globalScalar_of_branch_aux`, `globalScalar_of_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

set_option maxHeartbeats 1600000 in
-- the branch context and the readout lemmas elaborate slowly
theorem globalScalar_of_branch_aux {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (h2 : χ.D.card = 2)
    (hup : χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed)) :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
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
  have hcase0 : (χ.ω.translate (-(sw L.E) - t)).W = ∅ ∨
      ((χ.ω.translate (-(sw L.E) - t)).W.Nonempty ∧
        ¬ (χ.ω.translate (-(sw L.E) - t)).case.IsMixed) := by
    rcases hup with h | ⟨h1, h3⟩
    · left; simp only [MarkedInner.translate_W, h]; simp [SkewGluing.translate]
    · right
      refine ⟨?_, ?_⟩
      · simp only [MarkedInner.translate_W]; exact h1.image _
      · simpa [MarkedInner.translate] using h3
  rcases Nat.eq_zero_or_pos L.w with hw0 | hwpos
  · exact globalScalar_of_matched_inputs L _ hl hE0 hw hU0
      (twoCopy_eq_of_empty hb h2 hw0 _ hl hE0 hw hU0) (not_mixed_empty_of_branch hb hmf hw) hcase0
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
    exact globalScalar_of_matched_inputs L _ hl hE0 hw hU0 hC (not_mixed_empty_of_branch hb hmf hw)
      hcase0


/-- **`𝒢_Q(E) = 𝒢_Q(U)` at a branch context** in which the prescribed fiber fails, for an empty or
ordinary original upper. -/
theorem globalScalar_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hup : χ.ω.W = ∅ ∨ (χ.ω.W.Nonempty ∧ ¬ χ.ω.case.IsMixed)) :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q := by
  have hO := hb.1
  have hp := hb.2.1
  have h2 : χ.D.card = 2 := by
    by_contra hne
    exact hmf (dominoProbeLarge n F H χ ψ hO hp (by have := hO.properF.2.1; omega))
  exact globalScalar_of_branch_aux hb hmf h2 hup

end SkewRibbonRecognition
