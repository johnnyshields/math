/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SplitIncl.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2UnitEnd

/-!
# Both inclusions at a window from the lower triangularity of the rows of the block difference

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`, last step: "every `X_i` is strictly lower triangular", hence the
inclusions by `lem:include`).

`incl_both_of_lower_rows`: at a window `s` with the cuts and the source inclusions of `lem:enter`,
if the difference of the principal projection blocks of the mate at the windows `s` and `0` has no
entry on or above the diagonal in the rows `x ≠ 0`, then both inclusions hold, in the plain and the
turned reading.  The first row is free: it is the creation row of `lem:enter`.  The deviation `Y` of
`lem:enter` agrees with the difference in the rows `x ≠ 0` and vanishes in the first row, so it is
strictly lower; `incl_of_lower` gives the plain inclusion and, since the minus deviation is `-Y`, the
turned one.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog PowerSeries Matrix

/-- **Both inclusions at a window from the lower triangularity of the rows `x ≠ 0` of the block
difference.** -/
theorem incl_both_of_lower_rows {m w s : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut L s) (cH2 : IsCut L (s + (w + 1))) (cH0 : IsCut L (w + 1))
    (cK1 : IsCut (antiT L) s) (cK2 : IsCut (antiT L) (s + (w + 1)))
    (cK0 : IsCut (antiT L) (w + 1))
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
    (hlow : ∀ x y : Fin (w + 1), x ≠ 0 → x ≤ y →
      (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0) :
    Incl w s (by omega) hws C I ∧
      Incl w s (by omega) hws (I.map Fin.revPerm.toEmbedding) (C.map Fin.revPerm.toEmbedding) := by
  classical
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have he' := turnPair_mono e he
  have hw' := turnPair_weak e hweak
  have hwm : 0 + (w + 1) ≤ m + 1 := by omega
  have c0 : IsCut L 0 := isCut_zero L
  have cH0z : IsCut L (0 + (w + 1)) := by simpa using cH0
  have c0' : IsCut (antiT L) 0 := isCut_zero _
  have cK0z : IsCut (antiT L) (0 + (w + 1)) := by simpa using cK0
  obtain ⟨Y, hY0, hp, hm, -, -⟩ := lem_enter_mate hF hL h0F h0 hlastF hlast hχ hws cF1 cF2
    cF0 cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 hvar
  have hY : ∀ x y : Fin (w + 1), x ≠ 0 →
      Y x y = (blk (projOp m L jtSeries) s s (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1)) x y := by
    intro x y hx
    have := congrFun (congrFun hp x) y
    rw [Matrix.add_apply, Matrix.smul_apply, one_smul] at this
    have hv : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) s s (w + 1) 0)) x y = 0 := by
      simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single, hx]
    rw [hv, zero_add] at this
    exact this.symm
  have hlowY : ∀ x y : Fin (w + 1), x ≤ y → Y x y = 0 := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx; exact hY0 y
    · rw [hY x y hx]; exact hlow x y hx hxy
  refine ⟨incl_of_lower he hweak hL h0 hwm hws c0 cH0z cH1 cH2 Y hp hlowY, ?_⟩
  exact incl_of_lower he' hw' hL' h0' hwm hws c0' cK0z cK1 cK2 (-Y)
    (by rw [hm]; simp) (fun x y h => by simp [hlowY x y h])

end SkewRestorationClock.Operators
