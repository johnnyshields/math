-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MatrixPowersChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MatrixPowersChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MatrixPowersChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FlagsDetermine
import SkewRibbonRecognition.Cofaces.MatrixPowersRowLiteral

/-!
# The conclusion of `ph:matrix-powers` from the dichotomy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, end of the proof.  At a
landing the coarse pair `V, V'` is Schur-equal, of equal span, and not a translate pair.  The
cutoff equations give a clock power `p` and the dichotomy `matrixPowers_dichotomy`; its outcomes
are, in terms of the flags of `V'`:

* `MatrixPowersOutcome L`: either the flags of `V'` equal those of `V` (the branch `G = G'`);
  or `p ≥ 1` and no integer in `(0, S)` is a row of `V'` (every positive `P'_n` nonzero); or
  `p ≤ -1` and every integer in `(0, S)` is a column of `V'`; or `p = 0` and the flags of `V'`
  are those of the half-turn of `V`.

The first three outcomes contradict `L.ne`; the fourth is the half-turn pair.  The statement
`matrixPowers_conclusion` is the whole content of `MixedMatrixPowers` after the cutoff equations
and the coefficient lemmas `coeff_ne_zero_of_matrixPowersCover` and
`coeff_ne_zero_of_swapped_cover`, which turn the series statements into the flag statements.

* `MatrixPowersOutcome`, `matrixPowers_conclusion`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The four outcomes of the crossed-assignment dichotomy, as statements about the flags of `V'`. -/
def MatrixPowersOutcome (L : LandingData) : Prop :=
  (betaX L.V' = betaX L.V ∧ betaY L.V' = betaY L.V) ∨
  (∀ m : ℤ, 0 < m → m < (cellProfile L.V').2.xi 0 → ∀ i, (cellProfile L.V').2.xi i ≠ m) ∨
  (∀ m : ℕ, 0 < m → m < span L.V' → (m : ℤ) ∈ betaY L.V') ∨
  (betaX L.V' = (betaY L.V).image (fun y => (span L.V : ℤ) - y) ∧
    betaY L.V' = (betaX L.V).image (fun y => (span L.V : ℤ) - y))

theorem matrixPowers_conclusion (L : LandingData) (h : MatrixPowersOutcome L) :
    ∃ t, L.V' = translate t (SkewGluing.rotate L.V) := by
  rcases h with ⟨hx, hy⟩ | hno | hall | ⟨hx, hy⟩
  · obtain ⟨t, ht⟩ := eq_translate_of_flags L.connV L.connV' hx.symm hy.symm
    exact absurd ht (L.ne t)
  · obtain ⟨t, ht⟩ := eq_translate_of_no_row L.connV' hno L.connV.1 L.schur_eq
    exfalso
    have : L.V' = translate (-t) L.V := by
      rw [ht, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    exact L.ne (-t) this
  · obtain ⟨t, ht⟩ := eq_translate_of_all_columns L.connV' hall L.connV.1 L.schur_eq
    have : L.V' = translate (-t) L.V := by
      rw [ht, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    exact absurd this (L.ne (-t))
  · exact halfTurnPair_of_flags L.connV L.connV' hx hy

end SkewRibbonRecognition
