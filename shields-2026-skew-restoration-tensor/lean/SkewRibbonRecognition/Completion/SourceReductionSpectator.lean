-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSpectator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSpectator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSpectator.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopEntry

/-!
# A weight-zero factor passes through the weighted components

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): a polynomial `g` of weight zero, one whose monomials all have weight zero, is a spectator
of the weighted grading, `Top_k (g f) = g Top_k f` (`ztop_spectator`).  Clearing the denominators of
a weight-zero rational factor therefore commutes with taking the leading form
(`ztop_clear_spectator`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset

section spectator

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}

/-- **A weight-zero polynomial is a spectator of `ztop`.** -/
theorem ztop_spectator (k : ℤ) {g : MvPolynomial σ K} (hg : ZDeg w 0 g) (f : MvPolynomial σ K) :
    ztop w k (g * f) = g * ztop w k f := by
  classical
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hd : (Finsupp.weight w d : ℤ) = k
  · rw [if_pos hd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop]
    by_cases h1 : g.coeff x.1 = 0
    · simp [h1]
    have a1 := hg x.1 (MvPolynomial.mem_support_iff.2 h1)
    have hw : (Finsupp.weight w x.1 : ℤ) = 0 := le_antisymm a1 (by positivity)
    have : (Finsupp.weight w x.2 : ℤ) = k := by
      rw [← hd, ← hx, map_add]; push_cast; omega
    rw [if_pos this]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop]
    by_cases h1 : g.coeff x.1 = 0
    · simp [h1]
    have a1 := hg x.1 (MvPolynomial.mem_support_iff.2 h1)
    have hw : (Finsupp.weight w x.1 : ℤ) = 0 := le_antisymm a1 (by positivity)
    have : ¬ (Finsupp.weight w x.2 : ℤ) = k := by
      intro h; apply hd; rw [← hx, map_add]; push_cast; omega
    rw [if_neg this]; simp

/-- **Clearing a weight-zero denominator commutes with `ztop`.**  If `b e = a f` with `a`, `b` of
weight zero, then `b Top_k e = a Top_k f`. -/
theorem ztop_clear_spectator (k : ℤ) {a b e f : MvPolynomial σ K} (ha : ZDeg w 0 a)
    (hb : ZDeg w 0 b) (h : b * e = a * f) : b * ztop w k e = a * ztop w k f := by
  rw [← ztop_spectator k hb, ← ztop_spectator k ha, h]

end spectator

end SkewRibbonRecognition
