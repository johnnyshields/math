-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopAdj.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopAdj.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopAdj.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBlockDiag
import SkewRibbonRecognition.Completion.SourceReductionMaskAdj
import SkewRibbonRecognition.Completion.SourceReductionWeightTop

/-!
# The leading form of an adjugate entry

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): the Cramer paths of a restored entry attain their bound only through entries that attain
theirs.  If the entry `(a, b)` of a square matrix `M` over a polynomial ring has weight at most
`ρ a - γ b`, then the part of the adjugate entry `(c, i)` of exact weight
`∑ ρ - ∑ γ - ρ i + γ c` is the adjugate entry of the leading-form matrix
`topMat ρ γ M = (ztop (ρ a - γ b) (M a b))` (`ztop_adjugate_entry`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix

section topadj

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The leading-form matrix of `M` for the row potential `ρ` and column potential `γ`. -/
noncomputable def topMat (w : σ → ℕ) (ρ γ : n → ℤ) (M : Matrix n n (MvPolynomial σ K)) :
    Matrix n n (MvPolynomial σ K) :=
  Matrix.of fun a b => ztop w (ρ a - γ b) (M a b)

/-- **The leading form of an adjugate entry.** -/
theorem ztop_adjugate_entry (M : Matrix n n (MvPolynomial σ K)) (ρ γ : n → ℤ)
    (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b)) (c i : n) :
    ztop w (∑ a, ρ a - ∑ b, γ b - ρ i + γ c) ((Matrix.adjugate M) c i) =
      (Matrix.adjugate (topMat w ρ γ M)) c i := by
  classical
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  have hent : ∀ a b, ZDeg w (Function.update ρ i (γ c) a - γ b)
      ((M.updateRow i (Pi.single c 1)) a b) := by
    intro a b
    by_cases ha : a = i
    · subst ha
      simp only [Matrix.updateRow_self, Function.update_self]
      by_cases hb : b = c
      · subst hb
        simp only [Pi.single_eq_same, sub_self]
        refine ZDeg.of_wdeg (k := 0) ?_
        rw [← map_one (MvPolynomial.C (σ := σ) (R := K))]; exact WDeg.const 1
      · simp only [Pi.single_eq_of_ne hb]; exact ZDeg.zero _
    · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha]
      exact hM a b
  have := ztop_det (w := w) (M.updateRow i (Pi.single c 1)) (Function.update ρ i (γ c)) γ hent
  have hs : ∑ a, Function.update ρ i (γ c) a = ∑ a, ρ a - ρ i + γ c := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [Finset.sdiff_singleton_eq_erase]
    ring
  rw [hs] at this
  have e : ∑ a, ρ a - ρ i + γ c - ∑ b, γ b = ∑ a, ρ a - ∑ b, γ b - ρ i + γ c := by ring
  rw [e] at this
  rw [this]
  congr 1
  refine Matrix.ext fun a b => ?_
  by_cases ha : a = i
  · subst ha
    simp only [Matrix.of_apply, Matrix.updateRow_self, Function.update_self, topMat]
    by_cases hb : b = c
    · subst hb
      simp only [Pi.single_eq_same, sub_self]
      exact (ztop_one (w := w) (K := K) 0).trans (if_pos rfl)
    · simp only [Pi.single_eq_of_ne hb]
      exact ztop_zero _
  · simp [topMat, Matrix.updateRow_ne ha, Function.update_of_ne ha]

end topadj

end SkewRibbonRecognition
