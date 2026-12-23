/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MinorBoardPolyCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceDiff
import SkewRestorationBash.Exit.LiveMinorCorner

/-!
# The `(x, y)`-minor of a live board against the live band

A live board `(r, c, V)` whose pushed-forward column at the row slot `t` is a multiple of the
creation vector at a pivot column slot `bot₀` of position zero.  For any other column slot `bot`
with `V bot t ≠ 0`, the minor deleting row `t` and column `bot` differs from the live band by a
rank-one matrix with first factor `e₀`, the scalar being the ratio of the two pivot entries.  The
polynomiality hypothesis at the pole reduces to a ratio condition on the rows at the last position.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

section Rescale

variable {s : Type} [Fintype s] [DecidableEq s] {w : ℕ}

/-- Changing the pivot of a pushed-forward column rescales it by the ratio of the pivot entries. -/
theorem pushed_column_rescale (c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (t bot₀ bot : s) (h₀ : V bot₀ t ≠ 0) (h : V bot t ≠ 0) (a : ℕ → CohField)
    (hcre : (fun b => ∑ j, if c j = b then V j t / V bot₀ t else 0) =
      fun x : Fin (w + 1) => a x.val) :
    (fun b => ∑ j, if c j = b then V j t / V bot t else 0) =
      fun x : Fin (w + 1) => (V bot₀ t / V bot t) * a x.val := by
  funext b
  have h1 : (∑ j, if c j = b then V j t / V bot₀ t else 0) = a b.val := congrFun hcre b
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · field_simp
  · simp

/-- **The `(x, y)`-minor minus the live band is `e₀` times a row.**  The row is the pushed-forward
row `bot` of the live inverse times the Toeplitz gauge, and the scalar is `V bot₀ t / V bot t`. -/
theorem xy_minor_minus_live_e0 (a : ℕ → CohField) (h₀ : a 0 = 1)
    (rows cols : s ↪ Fin (w + 1)) (V : Matrix s s CohField) (t bot₀ bot : s)
    (hp : V bot₀ t ≠ 0) (hne : V bot t ≠ 0)
    (hcre : (fun b => ∑ j, if cols j = b then V j t / V bot₀ t else 0) =
      fun x : Fin (w + 1) => a x.val) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) h₀)
        (embeddedNegativeInverse (rowsWithout rows t) (colsWithout cols bot)
          (minorInverse V t bot)) -
      normalizedInverse (toeplitzGaugeUnit (w + 1) h₀) (embeddedNegativeInverse rows cols V) =
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
      ((V bot₀ t / V bot t) • Matrix.vecMul (fun b => ∑ i, if rows i = b then V bot i else 0)
        (Shields.toeplitzLower a (w + 1))) :=
  zero_minus_live_e0 a h₀ rows cols V bot t hne _
    (pushed_column_rescale cols V t bot₀ bot hp hne a hcre)

/-- The corner hypothesis of `minor_normalized_poly_corner` for the minor deleting row `t` and
column `bot`, with the column of position zero retained at `bot₀`, from a ratio condition on the
rows of the live inverse at the last position. -/
theorem minor_corner_zero_of_ratio (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField)
    (t bot₀ bot : s) (hb0 : (c bot₀).val = 0) (hne : V bot t ≠ 0)
    (hratio : ∀ top : s, top ≠ t → r top = Fin.last w →
      V bot₀ top * V bot t = V bot₀ t * V bot top) :
    ∀ (top : {i // i ≠ t}) (bt : {k // k ≠ bot}),
      (rowsWithout r t) top = Fin.last w → (colsWithout c bot) bt = 0 →
        minorInverse V t bot bt top = 0 := by
  intro top bt htop hbt
  have hbt' : bt.1 = bot₀ := by
    apply c.injective
    apply Fin.ext
    have : c bt.1 = 0 := hbt
    rw [this, hb0]
    rfl
  have h := hratio top.1 top.2 htop
  have e : minorInverse V t bot bt top = V bt.1 top.1 - (V bot t)⁻¹ * (V bt.1 t * V bot top.1) :=
    rfl
  rw [e, hbt']
  field_simp
  linear_combination h

end Rescale

end SkewRestorationBash
