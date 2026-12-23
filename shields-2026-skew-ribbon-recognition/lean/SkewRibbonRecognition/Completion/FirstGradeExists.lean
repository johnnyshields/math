/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.LineDeckHalf

/-!
# The first nonzero grade of the adjugate difference of a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: "let `μ` be the first complete
adjugate grade".  Every landing has a grade `μ` at which the graded difference array
`gradeDiff μ` is nonzero and below which it vanishes entirely, so the hypotheses `hμ`, `hfirst`
of `ordinaryShape_of_dichotomy` are produced.

* a half-turn pair: `landingFirstSplice_of_halfTurn` already gives such a `μ`.
* otherwise some `K_a` is nonzero (`LineTail.not_allKZero_of_nonHalf`), so a windowed sum of the
  evaluated difference array is nonzero, hence an entry of `scaleEps` of the plain difference is
  nonzero and some graded coefficient of it is nonzero.

* `exists_firstGrade`: the statement, unconditional.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison

theorem exists_firstGrade (L : LandingData) :
    ∃ μ : ℕ, (∃ j k : ℤ, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0) ∧
      ∀ g < μ, ∀ j k : ℤ, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0 := by
  classical
  have hex : ∃ g : ℕ, ∃ j k : ℤ, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0 := by
    by_cases hh : HalfTurnPair L
    · obtain ⟨μ, hfirst, hne⟩ := landingFirstSplice_of_halfTurn L hh
      refine ⟨μ, ?_⟩
      by_contra hcon
      push Not at hcon
      apply hne
      unfold gradeSplice gradeWeight
      have : (fun j k : ℕ => gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 (j : ℤ)
          (k : ℤ)) = fun _ _ => 0 := funext fun j => funext fun k => hcon _ _
      rw [this]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [wsum_zero (A := CoordRing), mul_zero]
    · have hK := LineTail.not_allKZero_of_nonHalf 0 hh
      unfold LineTail.LandingAllKZero at hK
      push Not at hK
      obtain ⟨q, -, hq⟩ := hK
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      have hq' : (j : ℤ) - k = q := by
        by_contra h; exact hk (by rw [if_neg h])
      rw [if_pos hq'] at hk
      have hA : landingArray L 0 j k = evalOne (landingEv L 0)
          (scaleEps (plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
            plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))) := by
        unfold landingArray
        rw [absAdj_eq_scaleEps, absAdj_eq_scaleEps, ← map_sub]
      rw [hA] at hk
      by_contra hcon
      push Not at hcon
      apply hk
      have h0 : scaleEps (plainAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
          plainAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ)) = 0 := by
        ext g : 1
        rw [← gradeDiff_eq_coeff L g j k, hcon g j k]
        simp
      rw [h0, map_zero]
  refine ⟨Nat.find hex, Nat.find_spec hex, fun g hg j k => ?_⟩
  have := Nat.find_min hex hg
  push Not at this
  exact this j k
end SkewRibbonRecognition
