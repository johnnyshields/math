/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsHoppSrc.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TwoStartsSrcRows
import SkewRestorationClock.Cell.TwoStartsHopp

/-!
# `hopp` of `lem:two-starts` from the positive rows of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`): "In the source the positive rows at start and end are initial [...] In the mate
the paired sum [...]".

`hopp_of_source_rows`: the opposite nonfirst differences of the two mate reads at the last head of
the cell follow from (a) the common sum of the two projections of mate and source
(`common_P_sum`, no cut) at the windows `0` and `a`, and (b) the positive rows of the source heads at
`a` being those at `0` in both reads.  No cut of the source at `a`, `a + w + 1` is used, so the
statement applies to a source with no cut at the intermediate window; (b) is
`Strip.source_rows_initial`, `Strip.source_rows_initial_turn` for a composite source with
`a = j p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon Matrix PowerSeries Finset

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g₁ y₁ y₂ : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧}

/-- **`hopp` from the positive rows of the source.** -/
theorem hopp_of_source_rows (R₁ : CellRead (jtSeries : LambdaField⟦X⟧) L C I g₁ y₁ p w W)
    (E : EndHeads LambdaField w W) {a : ℕ}
    (hs2 : (g₁ : ℕ) + p + w < m + 1) (hs2' : (y₂.rev : ℕ) + p + w < m + 1)
    (ha : (g₁ : ℕ) + p = a) (ha' : (y₂.rev : ℕ) + p = a)
    (hA0 : E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1))
    (hA0' : E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) LF CF IF)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hrows : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m LF jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) i j)
    (hrows' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (blk (bigP jtSeries L) (g₁ + p) hs2 - E.A 1) i j +
        (blk (bigP jtSeries (antiT L)) (y₂.rev + p) hs2' - E.A (-1)) i j = 0 := by
  have hH : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I := by
    have := R₁.inv; rwa [toep_eq_mulMat_gen] at this
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hsum := common_P_sum hF hH h0F R₁.zero_not_col hlastF
    (by simpa using R₁.last_not_row) hH0 hχ (exists_letter_derivation m) (exists_variation m)
  have hblk : ∀ c : ℕ, Operators.blk (projOp m L jtSeries) c c (w + 1) +
      Operators.blk (projOp m (antiT L) jtSeries) c c (w + 1) =
      Operators.blk (projOp m LF jtSeries) c c (w + 1) +
        Operators.blk (projOp m (antiT LF) jtSeries) c c (w + 1) := fun c => by
    rw [← blk_add, ← blk_add, hsum]
  intro i hi j
  have ha1 := congrFun (congrFun (hblk a) i) j
  have h01 := congrFun (congrFun (hblk 0) i) j
  simp only [Matrix.add_apply] at ha1 h01
  rw [hrows i hi j, hrows' i hi j] at ha1
  simp only [cellBlk_eq_blk_gen, bigP_eq_projOp, ha, ha', Matrix.sub_apply, hA0, hA0']
  linear_combination ha1 - h01

end SkewRestorationClock.Cell
