/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndFinal.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndPoly

/-!
# The `d`-diagonal of every row-deleted `X` is zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "If a largest signature occurs just once in the pair, the
`d`-diagonal of every row-deleted `X` is zero."

`unique_end_diag_zero`: let `X` be the change of a gauged head `M_u L_H M_v` from the gauged initial
head `M_u L_{H0} M_v` with the first row deleted, with no entry above displacement `d > 0`, satisfying
the top square `∑ X_{l,l+d}² = c ∑ X_{l,l+d}` (`top_square`).  If the `d`-diagonal of `X` is regular at
every pole of `c`, it is zero.  At the poles of `c` that are not poles of the entries the square
`regular_of_sum_sq` applies; the poles of the entries are the block determinants (`poly_of_regular`),
and the weight argument finishes (`diag_entry_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem SimplePole.regular_of_zero {f : LaurentSeries KK} (h : SimplePole f 0) : Regular f := by
  obtain ⟨g, hg, rfl⟩ := h
  simpa using hg

/-- **Equal start indicators at the pole of a color make the `d`-diagonal of the change regular
there.**  For `E` with the span of the color equal to `d`, if the heads `H`, `H0` have the same
start indicators of the color of `E.s`, the `d`-diagonal of `L_H - L_{H0}` is regular at the pole. -/
theorem regular_dDiag_of_starts {w : ℕ} (H H0 : HeadBoard w) (E : PoleExp) (d : ℕ)
    (hb : (E.b : ℕ) = d) (hst : ∀ l, H.start E.s l = H0.start E.s l) (l : ℕ) :
    Regular (E.ι (dDiag (H.L - H0.L) d l)) := by
  subst hb
  rw [dDiag_sub, map_sub]
  have := (simplePole_dDiag H E.hs E.hirr E.ι E.hι l).sub
    (simplePole_dDiag H0 E.hs E.hirr E.ι E.hι l)
  rw [hst l, sub_self] at this
  exact this.regular_of_zero

theorem unique_end_diag_zero {w : ℕ} (H H0 : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (d : ℕ) (hd : 0 < d)
    (hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w u * (H.L - H0.L) * mulMat w v) a c = 0)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hXa : ∀ a c : Fin (w + 1), a ≠ 0 → X a c = (mulMat w u * (H.L - H0.L) * mulMat w v) a c)
    (hX0 : ∀ c : Fin (w + 1), X 0 c = 0) (c : LambdaField)
    (hid : ∑ x ∈ range (w + 1), dDiag X d x ^ 2 = c * ∑ x ∈ range (w + 1), dDiag X d x)
    (hsing : ∀ E : PoleExp, ¬ Regular (E.ι c) → ∀ l ∈ range (w + 1), Regular (E.ι (dDiag X d l))) :
    ∀ l, dDiag X d l = 0 := by
  have pP := gauge_peel u v hu hv d (H.L - H0.L) _ rfl hvan
  have hD : ∀ x, x ≠ 0 → dDiag X d x = dDiag (H.L - H0.L) d x := by
    intro x hx
    rw [pP.2 x]
    unfold dDiag
    split_ifs with h
    · exact hXa _ _ (fun h0 => hx (by simpa using congrArg Fin.val h0))
    · rfl
  have hD0 : dDiag X d 0 = 0 := by
    unfold dDiag
    split_ifs with h
    · exact hX0 _
    · rfl
  have hreg := diag_regular_of_top_square (range (w + 1)) (fun l => dDiag X d l) c hid hsing
  intro l
  by_cases hl : l = 0
  · rw [hl, hD0]
  · rw [hD l hl]
    unfold dDiag
    split_ifs with h
    · simp only [Matrix.sub_apply]
      refine sub_eq_zero.mpr (diag_entry_eq H H0 ⟨l, by omega⟩ ⟨l + d, h⟩ d hd rfl ?_)
      intro E
      have := hreg E l (Finset.mem_range.mpr (by omega))
      simp only [hD l hl] at this
      unfold dDiag at this
      rw [dif_pos h] at this
      simpa [Matrix.sub_apply] using this
    · rfl

end SkewRestorationClock.Operators
