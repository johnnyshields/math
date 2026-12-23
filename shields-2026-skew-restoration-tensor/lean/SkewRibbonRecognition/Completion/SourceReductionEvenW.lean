-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionEvenW.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionEvenW.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionEvenW.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagDetGen
import SkewRibbonRecognition.Completion.SourceReductionTagProbe

/-!
# Parity of the pivot weight: negation, adjugates and odd bounds

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "No mixed-sector entry can do so."  Every letter has even pivot weight, so a polynomial
of the moments has only monomials of even weight (`EvenW`, with its closure under sums, products
and determinants in `SourceReductionTagProbe`).  This file adds negation, adjugate entries and the
derivation `dh` without the evenness hypothesis, and the parity improvement of a bound
(`ZDeg.of_even_odd`): a polynomial of even weight bounded by an odd integer is bounded by one less.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

section evenw2

variable {r v : ℤ}

theorem EvenW.neg {p : Lambda} (hp : EvenW r v p) : EvenW r v (-p) := by
  intro d hd; rw [MvPolynomial.support_neg] at hd; exact hp d hd

theorem EvenW.adjugate {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Lambda)
    (hM : ∀ a b, EvenW r v (M a b)) (c i : n) : EvenW r v ((Matrix.adjugate M) c i) := by
  classical
  rw [Matrix.adjugate_apply]
  refine EvenW.det _ fun a b => ?_
  by_cases ha : a = i
  · subst ha
    simp only [Matrix.updateRow_self]
    by_cases hb : b = c
    · subst hb; simp only [Pi.single_eq_same]; exact EvenW.one
    · simp only [Pi.single_eq_of_ne hb]; exact EvenW.zero
  · simp only [Matrix.updateRow_ne ha]; exact hM a b

theorem EvenW.dh' (n : ℕ+) {p : Lambda} (hp : EvenW r v p) :
    EvenW r v (SkewRibbonRecognition.Comparison.dh n p) :=
  EvenW.dh n (pivW_even r v n) hp

/-- **An odd bound improves by one on a polynomial of even weight.** -/
theorem ZDeg.of_even_odd {k : ℤ} {p : Lambda} (hp : ZDeg (pivW r v) k p) (he : EvenW r v p)
    (hk : k % 2 = 1) : ZDeg (pivW r v) (k - 1) p := by
  intro d hd
  have h1 := hp d hd
  obtain ⟨j, hj⟩ := he d hd
  omega

end evenw2

end SkewRibbonRecognition
