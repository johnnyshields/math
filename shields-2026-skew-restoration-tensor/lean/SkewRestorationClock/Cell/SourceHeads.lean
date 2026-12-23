/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeads.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.BorderSource
import SkewRestorationClock.Cell.CopyNeutralCap
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Cell.CopyGram

/-!
# The head sum of the source border

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

For a source border `B₁` (`source_border_cases`) the head sum `B₁.headSum p w` is the sum of the
head blocks at `p` of the projections of its two end boards (`headSum_eq`).  A child end
`Y = antiT LY`
has the head at `p` equal to the adjoint of the initial head of the child board
(`child_turn_head`, star duality with the cuts of the cell).  Hence on `R_0` the head sum is a
neutral pair `N + N^*` as soon as the initial head of the child agrees with the neutral head `N` off
the first row (`end_pair_action`, `InitialCap`), and then equals the terminal sum of the mate by
`hneut_of_cap_pair`.  `hsrc_first` and `hsrc_interior` carry out this reduction for the first
border and for an interior border with equal child boards; the inputs left as hypotheses are the
caps (`InitialCap`) of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid Matrix PowerSeries

/-- The principal block of `Cell.blk` is the block of `Operators.blk`. -/
theorem cblk_eq_blk {K : Type*} [Field K] {n w : ℕ} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    {s : ℕ} (hs : s + w < n + 1) : Cell.blk (w := w) P s hs = Operators.blk P s s (w + 1) := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [Cell.blk, Matrix.of_apply, Operators.blk, Operators.ext]
  rw [dif_pos ⟨by omega, by omega⟩]

/-- **The head sum of a border is the sum of the head blocks of the projections of its ends.** -/
theorem headSum_eq {m m' t s' p w : ℕ} (B : BorderHeads jtSeries m (m' + 1) t s')
    (hpt : p + w ≤ t) (hps : p + w ≤ s') :
    B.headSum p w hpt hps = Operators.blk (projOp m' B.L jtSeries) p p (w + 1) +
      Operators.blk (projOp s' B.Y jtSeries) p p (w + 1) := by
  unfold BorderHeads.headSum
  simp only [cblk_eq_blk, bigP_eq_projOp]

/-- **The turned head of a cell board is the adjoint of its initial head.**  For a board `LY` of
span `p + w` with the cuts of the cell at `w + 1` and `p`: the head block at `p` of the turned
projection is `adj (gram w W) (blk (projOp LY) 0)`. -/
theorem child_turn_head {p w s : ℕ} (hs : p + w = s)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hl : Fin.last s ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p) :
    Operators.blk (projOp s (antiT LY) jtSeries) p p (w + 1) =
      adj (gram w (boardW s LY jtSeries)) (Operators.blk (projOp s LY jtSeries) 0 0 (w + 1)) := by
  obtain ⟨-, -, -, k1⟩ := endCuts_of_two_cuts hs LY c1 c2
  have hU : constantCoeff (unitU s LY jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hY h0]; exact one_ne_zero
  have hY' := isPaddedInverse_antiT hY
  have hU' : constantCoeff (unitU s (antiT LY) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hY' (by
      intro h
      rw [mem_map_rev, Fin.rev_zero] at h
      exact hl h)]
    exact one_ne_zero
  have key := blk_projOp_antiT_adj (w := w) (m := s) (a := 0) (a' := p) (by omega)
    (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using c1) k1
    (by rw [show p + (w + 1) = s + 1 by omega]; exact Cell.isCut_top _) hU hU'
  unfold boardW wOf
  rw [← mul_assoc]
  exact key

/-- **A head agreeing with `N` off the first row has the same adjoint action on `R_0`.** -/
theorem end_pair_action {w : ℕ} {W : LambdaField⟦X⟧}
    (A N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hAN : InitialCap A N) (x : Fin (w + 1) → LambdaField) (hx : rhoRow w W ⬝ᵥ x = 0) :
    adj (gram w W) A *ᵥ x = adj (gram w W) N *ᵥ x := by
  have h := adj_first_row_kills W (A - N) (fun i j hi => by
    simp only [Matrix.sub_apply, hAN i j hi, sub_self]) x hx
  rw [adj_sub, Matrix.sub_mulVec, sub_eq_zero] at h
  exact h

/-- **`hsrc` from a source border whose head sum is a neutral pair on `R_0`.**  The head sum acts on
`R_0` as `N + adj N`; the caps of the source (`InitialCap I N`, `InitialCap J (adj N)`) and the
common initial sum give the terminal sum of the mate (`hneut_of_cap_pair`). -/
theorem hsrc_of_pair {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (N I J X : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (cA : InitialCap I N) (cB : InitialCap J (adj (gram w W) N))
    (hsum : E.A 1 + E.A (-1) = I + J)
    (hX : ∀ x, rhoRow w W ⬝ᵥ x = 0 → X *ᵥ x = (N + adj (gram w W) N) *ᵥ x) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → X *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := fun x hx => by
  rw [hX x hx]
  exact hneut_of_cap_pair hW E N (adj (gram w W) N) I J rfl cA cB hsum x hx

/-- **`hsrc` for the first border of the source** (parent head on the left, child on the right).
`N` is the neutral head of the parent at `p`; the initial head of the child agrees with it off the
first row (`hcapI`); the source caps `cA`, `cB` and the common initial sum `hsum` are as in
`hsrc_of_pair`; `hgram` is the agreement of `W` with the series of the child board through degree
`w` (`UAgreeBelow`). -/
theorem hsrc_first {w m m' s p t₁ : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B : BorderHeads jtSeries m (m' + 1) t₁ s)
    (hpt : p + w ≤ t₁) (hps : p + w ≤ s) (hs : p + w = s)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hl : Fin.last s ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p) (hBY : B.Y = antiT LY)
    (hgram : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (I J : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hcapI : InitialCap (Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m' B.L jtSeries) p p (w + 1)))
    (cA : InitialCap I (Operators.blk (projOp m' B.L jtSeries) p p (w + 1)))
    (cB : InitialCap J (adj (gram w W) (Operators.blk (projOp m' B.L jtSeries) p p (w + 1))))
    (hsum : E.A 1 + E.A (-1) = I + J) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  refine hsrc_of_pair hW E _ I J _ cA cB hsum fun x hx => ?_
  rw [headSum_eq, hBY, child_turn_head hs hY h0 hl c1 c2, gram_congr hgram, Matrix.add_mulVec,
    end_pair_action _ _ hcapI x hx, Matrix.add_mulVec]

/-- **`hsrc` for an interior border of the source with equal child boards** (`B.Y = antiT B.L`: the
two source cells are translates).  `N` is the terminal head of the child at `p`; the initial head
of the child agrees with it off the first row (`hcapI`: the source cell is neutral). -/
theorem hsrc_interior {w m s p t₁ : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B : BorderHeads jtSeries m (s + 1) t₁ s)
    (hpt : p + w ≤ t₁) (hps : p + w ≤ s) (hs : p + w = s)
    {CY IY : Finset (Fin (s + 1))} (hY : IsPaddedInverse (mulMat s jtSeries) B.L CY IY)
    (h0 : (0 : Fin (s + 1)) ∉ CY) (hl : Fin.last s ∉ IY) (c1 : IsCut B.L (w + 1))
    (c2 : IsCut B.L p) (hBY : B.Y = antiT B.L)
    (hgram : ∀ i, i ≤ w → coeff i (boardW s B.L jtSeries) = coeff i W)
    (I J : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hcapI : InitialCap (Operators.blk (projOp s B.L jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp s B.L jtSeries) p p (w + 1)))
    (cA : InitialCap I (Operators.blk (projOp s B.L jtSeries) p p (w + 1)))
    (cB : InitialCap J (adj (gram w W) (Operators.blk (projOp s B.L jtSeries) p p (w + 1))))
    (hsum : E.A 1 + E.A (-1) = I + J) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  refine hsrc_of_pair hW E _ I J _ cA cB hsum fun x hx => ?_
  rw [headSum_eq, hBY, child_turn_head hs hY h0 hl c1 c2, gram_congr hgram, Matrix.add_mulVec,
    end_pair_action _ _ hcapI x hx, Matrix.add_mulVec]

/-- **`hsrc` for the last border of the source** (turned read: the turned parent on the left, the
last child on the right).  `N` is the terminal head of the child at `p`; the head of the parent
board at the reflected window `a` agrees with it off the first row (`hcapP`); the head at `p` of
the turned parent is the adjoint of the head at `a` (star duality, cuts `k1 k2 c1 c2` of the
parent). -/
theorem hsrc_last {w m m' s p a t₁ : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) {Lp : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField}
    (B : BorderHeads jtSeries m (m' + 1) t₁ s) (hpt : p + w ≤ t₁) (hps : p + w ≤ s)
    (hBL : B.L = antiT Lp) (hmwa : a + (w + 1) + p = m' + 1)
    (c1 : IsCut Lp a) (c2 : IsCut Lp (a + (w + 1))) (k1 : IsCut (antiT Lp) p)
    (k2 : IsCut (antiT Lp) (p + (w + 1)))
    (hU : constantCoeff (unitU m' Lp jtSeries) ≠ 0)
    (hU' : constantCoeff (unitU m' (antiT Lp) jtSeries) ≠ 0)
    (hgram : ∀ i, i ≤ w → coeff i (boardW m' Lp jtSeries) = coeff i W)
    (I J : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hcapP : InitialCap (Operators.blk (projOp m' Lp jtSeries) a a (w + 1))
      (Operators.blk (projOp s B.Y jtSeries) p p (w + 1)))
    (cA : InitialCap I (Operators.blk (projOp s B.Y jtSeries) p p (w + 1)))
    (cB : InitialCap J (adj (gram w W) (Operators.blk (projOp s B.Y jtSeries) p p (w + 1))))
    (hsum : E.A 1 + E.A (-1) = I + J) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  refine hsrc_of_pair hW E _ I J _ cA cB hsum fun x hx => ?_
  have key := blk_projOp_antiT_adj (w := w) (m := m') (a := a) (a' := p) hmwa c1 c2 k1 k2 hU hU'
  have key' : Operators.blk (projOp m' (antiT Lp) jtSeries) p p (w + 1) =
      adj (gram w (boardW m' Lp jtSeries)) (Operators.blk (projOp m' Lp jtSeries) a a (w + 1)) := by
    unfold boardW wOf
    rw [← mul_assoc]
    exact key
  rw [headSum_eq, hBL, key', gram_congr hgram, Matrix.add_mulVec,
    end_pair_action _ _ hcapP x hx, Matrix.add_mulVec]
  exact add_comm _ _

end SkewRestorationClock.Cell
