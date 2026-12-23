/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroPencil
import SkewRestorationBash.Exit.RibbonOrdinaryAsymMinorReflect

/-!
# The flags of the zero window from the two gaps of the minor

The normalized inverse of the actual zero window differs from that of the live window by an `e₀`
line with row proportional to the reversed product series.  The same holds for the minor of the
live board and, by reflection, for the turned minor.  The three boards are then collinear, and the
pencil returns the flags of the minor.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section ZeroBoard

variable {w : ℕ} {s sD : Type*} [Fintype s] [DecidableEq s] [Fintype sD] [DecidableEq sD]

/-- **The flags of the zero window.** -/
theorem zero_window_flags (H : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) {a a' : ℕ → CohField}
    (ha : a 0 = 1) (ha' : a' 0 = 1)
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s CohField) (h1 : H.submatrix r c * V = 1)
    (h2 : V * H.submatrix r c = 1) (t bot : s) (hne : V bot t ≠ 0)
    (hz1 : H.submatrix (rowsWithout r t) (colsWithout c bot) * minorInverse V t bot = 1)
    (hz2 : minorInverse V t bot * H.submatrix (rowsWithout r t) (colsWithout c bot) = 1)
    (rD cD : sD ↪ Fin (w + 1)) (VD : Matrix sD sD CohField) (hD1 : H.submatrix rD cD * VD = 1)
    (hD2 : VD * H.submatrix rD cD = 1)
    (z z' : Fin (w + 1) → CohField)
    (hf : normalizedInverse (toeplitzGaugeUnit (w + 1) ha)
          (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) z)
    (ht : normalizedInverse (toeplitzGaugeUnit (w + 1) ha')
          (xyMinor (wturn (embeddedNegativeInverse r c V)) (r t).rev (c bot).rev) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) ha') (wturn (embeddedNegativeInverse r c V)) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) z')
    (c0 : CohField) (hc0 : c0 ≠ 0)
    (hD : normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (embeddedNegativeInverse rD cD VD) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (embeddedNegativeInverse r c V) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
        (fun k => c0 * Shields.convCoeff a a' (w - k.val))) :
    Set.range rD = Set.range (rowsWithout r t) ∧ Set.range cD = Set.range (colsWithout c bot) := by
  set P := embeddedNegativeInverse r c V with hPdef
  set G := toeplitzGaugeUnit (w + 1) ha with hG
  have hPe : P (c bot) (r t) = -V bot t := embed_apply_flags r c V bot t
  have hPne : P (c bot) (r t) ≠ 0 := by rw [hPe]; exact neg_ne_zero.mpr hne
  have hM := embedded_minor_eq_xyMinor r c V t bot hne
  rw [hM] at hf
  have hz := minor_gap_rev_b ha ha' P (c bot) (r t) z z' hf ht
  have hb0 : Shields.convCoeff a a' 0 = 1 := by simp [Shields.convCoeff, ha, ha']
  -- the minor differs from the live board
  have hZne : xyMinor P (c bot) (r t) (c bot) (r t) = 0 := by
    simp only [xyMinor, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hPne, sub_self]
  have hz'ne : z' (Fin.last w) ≠ 0 := by
    intro h0
    have hzero : ∀ k, z k = 0 := fun k => by rw [hz k, h0, zero_mul]
    have : normalizedInverse G (xyMinor P (c bot) (r t)) = normalizedInverse G P := by
      have : z = 0 := funext hzero
      rw [this] at hf
      simpa [sub_eq_zero] using hf
    have hinj : xyMinor P (c bot) (r t) = P := by
      have e := (normalizedInverse_lin G (xyMinor P (c bot) (r t)) P P 0).mp (by
        rw [zero_smul, add_zero]; exact this)
      simpa using e
    have := congrFun (congrFun hinj (c bot)) (r t)
    rw [hZne] at this
    exact hPne this.symm
  -- the line
  refine zero_flags_of_pencil2 H G r c V h1 h2 (rowsWithout r t) (colsWithout c bot)
    (minorInverse V t bot) hz1 hz2 rD cD VD hD1 hD2 (1 - c0 / z' (Fin.last w)) ?_ ?_
  · have e1 : normalizedInverse G (embeddedNegativeInverse rD cD VD) =
        normalizedInverse G P + Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
          (fun k => c0 * Shields.convCoeff a a' (w - k.val)) := by
      rw [← hD]; abel
    have e2 : normalizedInverse G (embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot)
        (minorInverse V t bot)) = normalizedInverse G P +
        Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) z := by
      rw [hM, ← hf]; abel
    rw [e1, e2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hz j]
    field_simp
    ring
  · intro heq
    have := congrFun (congrFun hD 0) (Fin.last w)
    rw [heq, sub_self] at this
    simp only [Matrix.zero_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul,
      Fin.val_last, Nat.sub_self, hb0, mul_one] at this
    exact hc0 this.symm

end ZeroBoard

end SkewRestorationBash
