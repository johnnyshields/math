-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskAdj.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskAdj.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskAdj.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightDet

/-!
# Cramer paths: the weight of an adjugate entry

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Finite triangular inverse paths, equivalently complete Cramer allocations, bound a left
path ending at potential `p` by `x - p`, and a right path beginning at `p'` by `p' - y`."  For a
square matrix whose entry `(a, b)` has weight at most `ρ a - γ b`, the adjugate entry `(i, j)` has
weight at most `∑ ρ - ∑ γ - ρ j + γ i` (`ZDeg.adjugate_entry`); when the total potentials balance and
the determinant is a nonzero constant, the inverse entry `(i, j)` has weight at most `γ i - ρ j`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset

section adj

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem ZDeg.adjugate_entry (M : Matrix n n (MvPolynomial σ K)) (ρ γ : n → ℤ)
    (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b)) (i j : n) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b - ρ j + γ i) ((Matrix.adjugate M) i j) := by
  rw [Matrix.adjugate_apply]
  have := ZDeg.det (w := w) (M.updateRow j (Pi.single i 1)) (Function.update ρ j (γ i)) γ
    (fun a b => by
      by_cases ha : a = j
      · subst ha
        simp only [Matrix.updateRow_self, Function.update_self]
        by_cases hb : b = i
        · subst hb
          simp only [Pi.single_eq_same]
          refine ZDeg.mono (by omega) (ZDeg.of_wdeg (k := 0) ?_)
          rw [← map_one (MvPolynomial.C (σ := σ) (R := K))]; exact WDeg.const 1
        · simp only [Pi.single_eq_of_ne hb]
          exact ZDeg.zero _
      · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha]
        exact hM a b)
  have hs : ∑ a, Function.update ρ j (γ i) a = ∑ a, ρ a - ρ j + γ i := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp [Finset.sdiff_singleton_eq_erase]
    ring
  rw [hs] at this
  have e : ∑ a, ρ a - ρ j + γ i - ∑ b, γ b = ∑ a, ρ a - ∑ b, γ b - ρ j + γ i := by ring
  rw [e] at this
  exact this

/-- If the potentials balance and the determinant is a nonzero constant, the inverse entry has
weight at most `γ i - ρ j`. -/
theorem ZDeg.inv_entry (M : Matrix n n (MvPolynomial σ K)) (ρ γ : n → ℤ)
    (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b)) (hbal : ∑ a, ρ a = ∑ b, γ b) (i j : n) :
    ZDeg w (γ i - ρ j) ((Matrix.adjugate M) i j) := by
  have := ZDeg.adjugate_entry (w := w) M ρ γ hM i j
  rw [hbal] at this
  simpa [sub_self, zero_sub, add_comm, sub_eq_add_neg] using this

end adj

end SkewRibbonRecognition
