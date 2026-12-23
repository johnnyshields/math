/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/InitialTripleSum.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.EdgeRowsBoards
import SkewRestorationClock.Cell.FreeEdgeRef
import SkewRestorationClock.Strip.WordsWindows

/-!
# The derivative of the initial square: the initial-triple sum is common to source and mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`sec:cell`,
`lem:free-stop`: "Subtract the derivative of the initial square with low input `u`") with `lem:paired`.

`initial_triple_sum_mono`: for the proper boards of a source and a mate with the same terminal value, the
cuts at `w + 1` of the four boards and the variation `z^k`, `1 ≤ k ≤ w`, the sum over the two reads of the
edge expressions `edV B B B (z^k) x` of the principal blocks `B` at the window `0` is the same for the source
and for the mate, modulo `𝕂 e`.  It is `edge_sum_common_row` at the window `0` with no shift (`s = a = 0`).
No identification of the blocks of the source with those of the mate is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

private theorem ofVec_mono_eq {w k : ℕ} (hk : k ≤ w) :
    ofVec w (mono w k : Fin (w + 1) → LambdaField) = (X : LambdaField⟦X⟧) ^ k := by
  ext n
  rw [coeff_X_pow]
  unfold ofVec
  rw [coeff_mk]
  by_cases hn : n < w + 1
  · rw [dif_pos hn]; unfold mono
    by_cases h : n = k <;> simp [h]
  · rw [dif_neg hn]
    have : n ≠ k := by omega
    simp [this]

private theorem rows_of_cut {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hc : IsCut L (w + 1)) :
    ∀ i k, 0 + 0 + 1 ≤ i → i < 0 + 0 + (w + 1) → 0 + 0 + (w + 1) ≤ k →
      ext (projOp m L jtSeries) i k = 0 := by
  intro i k _ h2 h3
  have ha := cutAt_projOp_of_isCut L jtSeries hc
  unfold Operators.ext
  split_ifs with hh
  · exact ha ⟨i, hh.1⟩ ⟨k, hh.2⟩ (by simpa using h2) (by simpa using h3)
  · rfl

theorem edgeCutSet3W_zero {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hc : IsCut L (w + 1)) : EdgeCutSet3W L w 0 0 :=
  ⟨Strip.isCut_zero' L, Strip.isCut_zero' L, rows_of_cut hc⟩

/-- **The initial-triple sum of the two reads is common to source and mate**, for the input `z^k`. -/
theorem initial_triple_sum_mono {m w k : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hw : w + 1 ≤ m + 1) (cF : IsCut LF (w + 1)) (cG : IsCut (antiT LF) (w + 1))
    (cH : IsCut LH (w + 1)) (cK : IsCut (antiT LH) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (hk1 : 1 ≤ k) (hkw : k ≤ w) (x : Fin (w + 1) → LambdaField) :
    InKe w
      ((edV (blk (projOp m LH jtSeries) 0 0 (w + 1)) (blk (projOp m LH jtSeries) 0 0 (w + 1))
          (blk (projOp m LH jtSeries) 0 0 (w + 1)) (mono w k) x +
        edV (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) (mono w k) x) -
        (edV (blk (projOp m LF jtSeries) 0 0 (w + 1)) (blk (projOp m LF jtSeries) 0 0 (w + 1))
          (blk (projOp m LF jtSeries) 0 0 (w + 1)) (mono w k) x +
        edV (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
          (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1)) (mono w k) x)) := by
  obtain ⟨D1, hD1⟩ := hvar k hk1 (by omega)
  have hmono : ∀ n, w < n → coeff n ((X : LambdaField⟦X⟧) ^ k) = 0 := fun n hn => by
    rw [coeff_X_pow]; simp only [ite_eq_right_iff]; intro h; omega
  have hsum := edge_sum_common_row (s := 0) (a := 0) hF hH h0F h0H hlastF hlastH hχ (by omega)
    (by omega) (edgeCutSet3W_zero cF) (edgeCutSet3W_zero cG) (edgeCutSet3W_zero cH)
    (edgeCutSet3W_zero cK) (u := (X : LambdaField⟦X⟧) ^ k) (D1 := D1) hmono
    (by rw [pow_zero, one_mul]; exact hD1)
  have h := inKe_mulVec_of_rowEq hsum x
  rw [← ofVec_mono_eq hkw] at h
  simp only [Nat.add_zero, Matrix.sub_mulVec, Matrix.add_mulVec, edgeGen_mulVec] at h ⊢
  exact h

end SkewRestorationClock.Cell
