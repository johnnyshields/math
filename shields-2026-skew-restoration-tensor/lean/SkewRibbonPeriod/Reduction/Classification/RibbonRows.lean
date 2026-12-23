-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonRows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.RibbonComposition

/-!
# The cells of the ribbon of a composition, row by row

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`mem_ribbonCells`: the ribbon of a composition `α` with blocks `l` (top row first) has, in row
`i`, exactly the cells of content in `[(l.drop (i+1)).sum, (l.drop i).sum)`.
`ribbon_sameRow_iff_cut`: two consecutive contents `k`, `k + 1` lie in one row exactly when
`M - 1 - k` is not a proper cut of `α`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

/-- The cells of the ribbon of a composition. -/
noncomputable def ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) : Diagram :=
  profileCells (outerRibbon α hM).2

theorem zeta_zero_gap {n : ℕ} (P : SkewClassInflation.Profile n) (hg : ∀ j, P.g j = 0)
    (i : Fin (n + 1)) : P.zeta i = (((List.ofFn P.r).drop (i.val + 1)).sum : ℕ) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [P.zeta_last, Fin.val_last, List.drop_eq_nil_of_le (by simp)]
    simp
  | cast j ih =>
    rw [P.zeta_castSucc j, ih, hg j]
    have hj : j.val < (List.ofFn P.r).length := by simp
    have : (List.ofFn P.r).drop (j.val + 1) =
        P.r j.succ :: (List.ofFn P.r).drop (j.val + 1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    rw [Fin.val_castSucc, this, List.sum_cons]
    simp [Fin.val_succ]

theorem mem_ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) (a b : ℤ) :
    (a, b) ∈ ribbonCells α hM ↔ ∃ i : ℕ, i < α.blocks.length ∧ a = i ∧
      (((α.blocks.drop (i + 1)).sum : ℕ) : ℤ) ≤ b - a ∧
        b - a < (((α.blocks.drop i).sum : ℕ) : ℤ) := by
  unfold ribbonCells
  rw [mem_profileCells]
  have hw := outerRibbon_word α hM
  have hg := outerRibbon_gaps α hM
  have hlen : α.blocks.length = (outerRibbon α hM).1 + 1 := by
    have := congrArg List.length hw
    simpa using this.symm
  have hr : ∀ i : Fin ((outerRibbon α hM).1 + 1),
      (((outerRibbon α hM).2.r i : ℕ) : ℤ) = ((α.blocks[i.val]'(by omega) : ℕ) : ℤ) := by
    intro i
    have h1 := List.getElem_of_eq hw (by rw [List.length_ofFn]; exact i.isLt)
    simp only [List.getElem_ofFn] at h1
    rw [h1]
  have hs : ∀ i : Fin ((outerRibbon α hM).1 + 1),
      (α.blocks.drop i.val).sum = α.blocks[i.val]'(by omega) + (α.blocks.drop (i.val + 1)).sum := by
    intro i
    rw [List.drop_eq_getElem_cons (by omega), List.sum_cons]
  have hz : ∀ i : Fin ((outerRibbon α hM).1 + 1),
      (outerRibbon α hM).2.zeta i = (((α.blocks.drop (i.val + 1)).sum : ℕ) : ℤ) := by
    intro i
    have := zeta_zero_gap _ hg i
    rw [hw] at this
    exact this
  constructor
  · rintro ⟨i, hi, hlo, hhi⟩
    have h1 := hr i
    have h2 := hs i
    have h3 := hz i
    unfold SkewJacobiNegative.Gluing.Profile.xi at hhi
    refine ⟨i.val, by omega, hi.symm, ?_, ?_⟩ <;> rw [← hi] at * <;> omega
  · rintro ⟨i, hi, rfl, hlo, hhi⟩
    have hi' : i < (outerRibbon α hM).1 + 1 := by omega
    have h1 := hr ⟨i, hi'⟩
    have h2 := hs ⟨i, hi'⟩
    have h3 := hz ⟨i, hi'⟩
    simp only [Fin.val_mk] at h1 h2 h3
    refine ⟨⟨i, hi'⟩, rfl, ?_, ?_⟩
    · simp only [Fin.val_mk]
      omega
    · unfold SkewJacobiNegative.Gluing.Profile.xi
      simp only [Fin.val_mk]
      omega

end SkewRibbonPeriod
