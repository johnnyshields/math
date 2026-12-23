/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.UniqueEndSpanBoard
import SkewRestorationClock.Operators.UniqueEndEnter
import SkewRestorationClock.Operators.StarDuality

/-!
# The first row of the signed difference has its last entry at `d`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:lower-entry`): "`r` has last nonzero entry at `d > 0`, `D e_w` has order
`c = w - d`", and `lem:unique-end`: "For distinct top signatures `D e_w` indeed starts at `c` by the
reflected first signatures at the opposite index."

`diff_first_row_top`: for the signed difference `D = B^+ - B^-` of the principal blocks of the two
readings of the mate at a cut window, the first row vanishes above `d` (the bare first rows do) and
the entry at `d` is nonzero: it has a simple pole at the color of span `d` with residue the
difference of the two start indicators at the local position `0`, which is `±1` when the pair has one
start there.  `diff_lastCol_top`: with the star duality `D_{a'} = -D_a^*` (`diff_dual`), the last column
of the difference at `a` vanishes above row `w - d` and not at row `w - d`, when the first row of
the difference at the reflected window `a'` has its last entry at `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix Finset

theorem headBoard_start_01 {w : ℕ} (h : HeadBoard w) (s : Lambda) :
    h.start s 0 = 0 ∨ h.start s 0 = 1 := by
  classical
  unfold HeadBoard.start
  split_ifs <;> simp

/-- **The first row of `D = B^+ - B^-` at a window.** -/
theorem diff_first_row_top {m w a d : ℕ} {C I C' I' : Finset (Fin (m + 1))}
    {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {e' : C' ≃ I'}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') (h0' : (0 : Fin (m + 1)) ∉ C')
    (hws : a + (w + 1) ≤ m + 1) (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (c1' : IsCut L' a) (c2' : IsCut L' (a + (w + 1)))
    (hdw : d ≤ w) (ι : LambdaField →+* LaurentSeries KK) {bb : ℕ+} (hbb : (bb : ℕ) = d)
    {s a₀ R₀ : Lambda} (hs : LinForm bb s a₀ R₀) (hirr : Irreducible s)
    (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom bb (expPoint a₀ R₀) q)
    (hr : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws c1 c2).L 0 y = 0)
    (hr' : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he' hweak' hL' hws c1' c2').L 0 y = 0)
    (hsum : (HeadBoard.ofWindow he hweak hL hws c1 c2).start s 0 +
      (HeadBoard.ofWindow he' hweak' hL' hws c1' c2').start s 0 = 1) :
    (∀ y : Fin (w + 1), d < (y : ℕ) →
      (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L' jtSeries) a a (w + 1)) 0 y = 0) ∧
    (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L' jtSeries) a a (w + 1)) 0
      ⟨d, by omega⟩ ≠ 0 := by
  classical
  subst hbb
  have p1 := projOp_head he hweak hL h0 hws c1 c2
  have p2 := projOp_head he' hweak' hL' h0' hws c1' c2'
  constructor
  · intro y hy
    rw [Matrix.sub_apply, p1, p2, gauged_row0_zero _ _ _ _ hr y hy, gauged_row0_zero _ _ _ _ hr' y hy,
      sub_zero]
  · intro hne
    obtain ⟨-, sp1⟩ := simplePole_blk_first he hweak hL h0 hws c1 c2 ι hs hirr hι hr
    obtain ⟨-, sp2⟩ := simplePole_blk_first he' hweak' hL' h0' hws c1' c2' ι hs hirr hι hr'
    have hent : ∀ P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
        dDiag (blk P a a (w + 1)) (bb : ℕ) 0 = blk P a a (w + 1) 0 ⟨bb, by omega⟩ := by
      intro P
      unfold dDiag
      rw [dif_pos (by omega)]
      simp [Fin.ext_iff]
    rw [Matrix.sub_apply, sub_eq_zero] at hne
    have heq : dDiag (blk (projOp m L jtSeries) a a (w + 1)) (bb : ℕ) 0 =
        dDiag (blk (projOp m L' jtSeries) a a (w + 1)) (bb : ℕ) 0 := by
      rw [hent, hent]; exact hne
    have q1 := sp1.coeff_neg_one
    have q2 := sp2.coeff_neg_one
    rw [heq] at q1
    have hk := q1.symm.trans q2
    have h3 : (HeadBoard.ofWindow he hweak hL hws c1 c2).start s 0 =
        (HeadBoard.ofWindow he' hweak' hL' hws c1' c2').start s 0 := by exact_mod_cast hk
    have a1 := headBoard_start_01 (HeadBoard.ofWindow he hweak hL hws c1 c2) s
    have a2 := headBoard_start_01 (HeadBoard.ofWindow he' hweak' hL' hws c1' c2') s
    omega


/-- **The last column of `D` at a window from the first row of `D` at the reflected window.** -/
theorem diff_lastCol_top {m w a a' d : ℕ} (hmwa : a + (w + 1) + a' = m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    (k1 : IsCut (antiT L) a') (k2 : IsCut (antiT L) (a' + (w + 1)))
    (c1' : IsCut L a') (c2' : IsCut L (a' + (w + 1)))
    (k1' : IsCut (antiT L) a) (k2' : IsCut (antiT L) (a + (w + 1)))
    (hU : constantCoeff (unitU m L jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0) (hdw : d ≤ w)
    (hz : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (blk (projOp m L jtSeries) a' a' (w + 1) - blk (projOp m (antiT L) jtSeries) a' a' (w + 1))
        0 y = 0)
    (hd : (blk (projOp m L jtSeries) a' a' (w + 1) -
      blk (projOp m (antiT L) jtSeries) a' a' (w + 1)) 0 ⟨d, by omega⟩ ≠ 0) :
    (∀ i : Fin (w + 1), (i : ℕ) < w - d →
      (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1))
        i (Fin.last w) = 0) ∧
    (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m (antiT L) jtSeries) a a (w + 1))
      ⟨w - d, by omega⟩ (Fin.last w) ≠ 0 := by
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hW : constantCoeff (jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH hU) hU'
  have hdual := diff_dual (w := w) (a := a') (a' := a) (by omega) c1' c2' k1' k2' c1 c2 k1 k2 hU hU'
  exact lastCol_of_dual hW _ _ hdual hdw hz hd

end SkewRestorationClock.Operators
