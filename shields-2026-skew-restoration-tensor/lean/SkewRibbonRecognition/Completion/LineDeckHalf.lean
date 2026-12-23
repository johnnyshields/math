-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckHalf.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckHalf.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckHalf.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckRange
import SkewRibbonRecognition.Completion.LineDeckNegC
import SkewRibbonRecognition.Comparison.LandingStageC5Half
import SkewRibbonRecognition.Comparison.LandingGradient2Landing

/-!
# The branch where every cutoff `K_a` vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the paragraph beginning
"Suppose now that all `K_a = 0`".  `K_a = -∑_{j-q=1-a} ΔA(j,q)` is the windowed sum of the
difference array over the diagonal `j - k = 1 - a`; all `K_a` vanish exactly when the windowed
diagonal sums vanish at every negative index.

* `LandingAllKZero L s`: the windowed sums of `landingArray` over every diagonal `j - k = q < 0`
  vanish.
* `halfTurnPair_of_allKZero`: then `V'` is a translate of `V` or of its rotation.
* `not_allKZero_of_nonHalf`: a landing that is not a half-turn pair has a nonzero `K_a`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Endpoints Comparison

namespace LineTail

/-- **Every `K_a` vanishes**: the windowed diagonal sums of the difference array vanish at every
negative index. -/
def LandingAllKZero (L : LandingData) (s : ℕ) : Prop :=
  ∀ q : ℤ, q < 0 → ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    (if (j : ℤ) - k = q then landingArray L s j k else 0) = 0

/-- The windowed difference sum is the difference of the evaluated grouped cofactors. -/
theorem window_landingArray (L : LandingData) (s : ℕ) {k : ℕ} {P P' : Profile (k + 1)}
    (hP : cellProfile L.V = ⟨k + 1, P⟩) (hP' : cellProfile L.V' = ⟨k + 1, P'⟩) (q : ℤ) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      (if (j : ℤ) - k = q then landingArray L s j k else 0) =
    evalOne (landingEv L s) (groupC P q) - evalOne (landingEv L s) (groupC P' q) := by
  have h1 := span_eq_xi_zero L.connV
  have h2 := span_eq_xi_zero L.connV'
  rw [hP] at h1; rw [hP'] at h2
  have hM : P.xi 0 = L.M := by
    change (span L.V : ℤ) = P.xi 0 at h1; exact h1.symm
  have hM' : P'.xi 0 = L.M := by
    change (span L.V' : ℤ) = P'.xi 0 at h2
    rw [← h2, ← L.span_eq]; rfl
  rw [← window_sum_eq_groupC P hM q, ← window_sum_eq_groupC P' hM' q, ← map_sub,
    ← Finset.sum_sub_distrib]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold landingArray
  rw [hP, hP']
  split_ifs <;> simp

/-- **When every `K_a` vanishes, `V' = V` or `V' = V*` up to translation.** -/
theorem coarse_of_allKZero {L : LandingData} {s : ℕ} (h : LandingAllKZero L s) :
    (∃ t, L.V' = translate t L.V) ∨ ∃ t, L.V' = translate t (SkewGluing.rotate L.V) := by
  refine coarse_of_negativeDeck L.connV L.connV' (by simpa using congrArg id L.schur_eq)
    fun k P P' hP hP' q hq => ?_
  refine deckC_eq_of_landing_groupC L s q ?_
  have := h q hq
  rw [window_landingArray L s hP hP'] at this
  exact sub_eq_zero.mp this

/-- **A landing that is not a half-turn pair has a nonzero `K_a`.** -/
theorem not_allKZero_of_nonHalf {L : LandingData} (s : ℕ) (hNH : ¬ HalfTurnPair L) :
    ¬ LandingAllKZero L s := by
  intro h
  rcases coarse_of_allKZero h with ⟨t, ht⟩ | hr
  · exact L.ne t ht
  · exact hNH hr

end LineTail

end SkewRibbonRecognition
