-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBFirstGrade.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBFirstGrade.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBFirstGrade.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBArray
import SkewRibbonRecognition.Completion.LineDeckRotData

/-!
# `ph:all-J` and the first nonzero grade over an explicit pair of profiles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:all-J`, `ph:first-grade`.  Source:
`LineTail.exists_allJ_ne_zero` of `Completion/LineDeckGeneric.lean` and `exists_first_grade` of
`Completion/LineDeckRotData.lean`, with `cellProfile L.V`, `cellProfile L.V'` replaced by an explicit
pair `(P, P')` of the same first coordinate, equal skew Schur functions and no translate relation
(for the opposite field, `(AT V, AT V')`; see `CaseBArray`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

section FirstGradeO

variable (L : LandingData) {n n' : ℕ} (P : Profile n) (P' : Profile n')

theorem genMap_adjDiffZO (s : ℕ) (j k : ℤ) :
    LineTail.genMap L s (adjDiff P P' j k) =
      evalOne (landingEv L s) (absAdj P j k - absAdj P' j k) := by
  unfold adjDiff
  rw [map_sub, map_sub, LineTail.genMap_keyAdj, LineTail.genMap_keyAdj]

variable {P P'}

theorem exists_allJ_ne_zeroO (hM : P.xi 0 = P'.xi 0) (h3 : 3 ≤ P.xi 0) (hs : P.schur = P'.schur)
    (hne : ∀ t : ℤ × ℤ, P'.cells ≠ translate t P.cells) (s : ℕ) :
    ∃ a : ℤ, 2 ≤ a ∧ a < P.xi 0 ∧ LineTail.genMap L s (allJ P P' a) ≠ 0 := by
  obtain ⟨a, ha2, haM, hJ⟩ := Endpoints.allJStatement P P' hM h3 hs hne
  refine ⟨a, ha2, haM, ?_⟩
  intro h0
  apply hJ
  have : allJ P P' a = 0 := (LineTail.genMap_injective L s) (by rw [h0, map_zero])
  rw [this]; exact dvd_zero _

include L in
/-- **The adjugate difference of a profile pair has a first nonzero grade.** -/
theorem exists_first_gradeO (hM : P.xi 0 = P'.xi 0) (h3 : 3 ≤ P.xi 0) (hs : P.schur = P'.schur)
    (hne : ∀ t : ℤ × ℤ, P'.cells ≠ translate t P.cells) :
    ∃ μ : ℕ, (∃ j k, gradeDiff μ P P' j k ≠ 0) ∧ ∀ g < μ, ∀ j k, gradeDiff g P P' j k = 0 := by
  classical
  have hex : ∃ μ : ℕ, ∃ j k, gradeDiff μ P P' j k ≠ 0 := by
    by_contra hall
    push_neg at hall
    obtain ⟨a, -, -, hJ⟩ := exists_allJ_ne_zeroO L hM h3 hs hne 0
    have hall' : ∀ j k : ℤ, adjDiff P P' j k = 0 := by
      intro j k
      apply LineTail.genMap_injective L 0
      rw [genMap_adjDiffZO, map_zero]
      have : absAdj P j k - absAdj P' j k = 0 := by
        refine Polynomial.ext fun μ => ?_
        have := hall μ j k
        simpa [gradeDiff, gradeAdj, Polynomial.coeff_sub] using this
      rw [this, map_zero]
    apply hJ
    unfold allJ
    simp [hall']
  refine ⟨Nat.find hex, Nat.find_spec hex, fun g hg j k => ?_⟩
  by_contra h
  exact Nat.find_min hex hg ⟨j, k, h⟩

end FirstGradeO

end SkewRibbonRecognition.Comparison
