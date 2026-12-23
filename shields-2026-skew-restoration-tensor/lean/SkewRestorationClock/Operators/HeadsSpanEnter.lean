/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSpanEnter.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsSpanIncl

/-!
# `lem:enter` at a spanning head: the deviation vanishes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:enter`): at a spanning head the full deviation vanishes.

`enter_zero_of_plus`: at a window `s` of the mate with the hypotheses of `lem_enter_mate`, if the
plus reading satisfies both source-style inclusions (`Incl`: the rows of the initial window among
the
rows of the window, the columns of the window among those of the initial window with `0`), then the
deviation `Y` of `lem_enter_mate` is zero, so each principal projection block of the mate differs
from the initial one by the first row only: `B^± - A^± = e ⊗ (first row of B^±)`.  `proj_blk_row_eq`
gives `Y = 0` from the plus inclusions; the opposition of the nonfirst differences is part of
`lem_enter_mate`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

theorem enter_zero_of_plus {m w s : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))} {eH : CH ≃ IH}
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IH) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IH)
    (hC : (Finset.univ.filter fun j => winEmb s w hws j ∈ CH) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CH)) :
    blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp m LH jtSeries) s s (w + 1) 0) ∧
      blk (projOp m (antiT LH) jtSeries) s s (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0) := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  obtain ⟨Y, hY0, hp, hm, -, -⟩ := lem_enter_mate hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0 cG1
    cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have hrow := proj_blk_row_eq hH hH' h0H h0H' hws cH1 cH2 cH0 hI hC
  have hYz : Y = 0 := by
    ext i j
    by_cases hi : i = 0
    · subst hi; exact hY0 j
    · have h1 := congrFun (congrFun hp i) j
      rw [Matrix.sub_apply, hrow i hi j, sub_self] at h1
      rw [coeffVec_one_eq_single] at h1
      simp [Matrix.vecMulVec, hi] at h1
      simpa using h1.symm
  subst hYz
  refine ⟨by rw [hp]; simp, by rw [hm]; simp⟩

end SkewRestorationClock.Operators
