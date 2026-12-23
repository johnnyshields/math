/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/ChildStrip.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceStrip

/-!
# The head blocks of a child board are the head blocks of the strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`."

`child_head_eq_window`: if a board `L` has the cuts at the ends of a window of length `w + 1` and
the child board `LY` is the restriction of `L` to the cell `[g, g + s]`, then the head block of
`projOp L` at `g + a` is the head block of `projOp LY` at `a`, when the multipliers `U` of the two
boards agree through degree `w` (`blk_projOpOf_local`).  `child_heads_strip`: for a strip source the
cuts at the cell windows `ac p` and `(ac + 1) p` are those of `strip_cuts`, so the initial head of
the child is `neutralHead ω R p ac` and the terminal head is `neutralHead ω R p (ac + 1)`, which
is `neutralHead ω R p ac` (`neutralHead_translate`).  These are the hypotheses `hchild` and `hterm`
of `hsrc_first_strip`, `hsrc_last_strip`, `hsrc_interior_strip`, as equalities of matrices, but only
for `LY` the restriction of the strip board to the cell window (the full cell board, whose selection
keeps the opening column and the closing row).  The proper child board `IsChildBoard` of a
`ProfileOcc` differs from it by the first-row and last-column corrections of `eq:cell-blocks`; for
it use `child_heads_strip_of_cellRead` (`Cell/SourceCell`).

Scope.  These theorems concern a source border (a `BorderHeads` built from occurrences of the
prime in the source) of a strip `ω.compose R`.  For a row outer `R` the source has no occurrence of
a prime of span `≥ p` (`Strip.no_occurrence_row_strip`), so they are not instantiable for a row
source; they are algebraic reductions meant for composites `ω.compose A` whose cells are
components.  They are not results about the tied strip with a row source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Strip Matrix PowerSeries

/-- **A head block of the restriction of a board is the head block of the board** when the board has
the cuts at the ends of the window. -/
theorem child_head_eq_window {m s g a w : ℕ} {H : LambdaField⟦X⟧}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (hgs : g + s ≤ m)
    (hLY : ∀ x z : Fin (s + 1), LY x z = L ⟨g + x, by have := x.2; omega⟩ ⟨g + z, by
      have := z.2; omega⟩)
    (hw : a + (w + 1) ≤ s + 1)
    (hc1 : IsCut L (g + a)) (hc2 : IsCut L (g + a + (w + 1)))
    (hd1 : IsCut LY a) (hd2 : IsCut LY (a + (w + 1)))
    (hU : ∀ n, n ≤ w → coeff n (unitU m L H) = coeff n (unitU s LY H))
    (hU0 : constantCoeff (unitU m L H) ≠ 0) (hV0 : constantCoeff (unitU s LY H) ≠ 0) :
    Operators.blk (projOp m L H) (g + a) (g + a) (w + 1) =
      Operators.blk (projOp s LY H) a a (w + 1) := by
  have e1 := blk_projOpOf_local L H (unitU m L H) (a := g + a) (w := w) (by omega) hc1 hc2
    (unitU s LY H) hU hU0
  have e2 := blk_projOpOf_local LY H (unitU s LY H) (a := a) (w := w) hw hd1 hd2
    (unitU s LY H) (fun _ _ => rfl) hV0
  have hb : Operators.blk L (g + a) (g + a) (w + 1) = Operators.blk LY a a (w + 1) := by
    ext i j
    simp only [Operators.blk, Matrix.of_apply, Operators.ext]
    have hi := i.2
    have hj := j.2
    rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩, hLY]
    congr 1 <;> exact Fin.ext (by simp only; omega)
  unfold projOp
  rw [e1, e2, hb]

/-- The cuts of the strip board at an internal window, for the board of the profile `PF`. -/
theorem strip_cuts_PF {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {p M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram} (hR : IsConnectedSkew R)
    (hspR : span R = M) (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0)
    (hPF : PF.cells = ω.compose R) {a : ℕ} (ha1 : 1 ≤ a) (haM : a < M) :
    IsCut (Prof.properPaddedInverse PF) (a * p) ∧
      IsCut (Prof.properPaddedInverse PF) (a * p + (ω.width + 1)) := by
  have h := strip_cuts hω hp hf hR hspR hRrow ha1 haM
  unfold bdL at h
  rw [cellProfile_of_cells PF hPF] at h
  exact h

/-- **The head blocks of a child board of a strip source are the neutral head of the strip.**  For
the cell `[ac p, ac p + p + w]` (`1 ≤ ac`, `ac + 1 < M`) with child board `LY` the restriction of
the strip board and the cell cuts `IsCut LY (w + 1)`, `IsCut LY p`: the initial head of the child is
`neutralHead ω R p ac` and its terminal head is the same matrix. -/
theorem child_heads_strip {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner} {s t p M : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram}
    (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    (hspan : Prof.span PF = M * p + ω.width) {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 < M)
    {LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + ω.width + 1), LY x z = Prof.properPaddedInverse PF
      ⟨ac * p + x, by have := x.2; have : (ac + 1) * p ≤ M * p := Nat.mul_le_mul_right p hacM.le
                      rw [Nat.succ_mul] at this; omega⟩
      ⟨ac * p + z, by have := z.2; have : (ac + 1) * p ≤ M * p := Nat.mul_le_mul_right p hacM.le
                      rw [Nat.succ_mul] at this; omega⟩)
    (hd1 : IsCut LY (ω.width + 1)) (hd2 : IsCut LY p)
    (hU : ∀ n, n ≤ ω.width → coeff n (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff n (unitU (p + ω.width) LY jtSeries))
    (hU0 : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ≠ 0)
    (hV0 : constantCoeff (unitU (p + ω.width) LY jtSeries) ≠ 0) :
    Operators.blk (projOp (p + ω.width) LY jtSeries) 0 0 (ω.width + 1) = neutralHead ω R p ac ∧
      Operators.blk (projOp (p + ω.width) LY jtSeries) p p (ω.width + 1) =
        neutralHead ω R p ac := by
  have hmp : (ac + 1) * p ≤ M * p := Nat.mul_le_mul_right p hacM.le
  have hsucc : (ac + 1) * p = ac * p + p := Nat.succ_mul ac p
  have hgs : ac * p + (p + ω.width) ≤ Prof.span PF := by rw [hspan]; omega
  obtain ⟨c1, c2⟩ := strip_cuts_PF hω hp hf hR hspR hRrow hPF hac1 (by omega : ac < M)
  obtain ⟨c3, c4⟩ := strip_cuts_PF hω hp hf hR hspR hRrow hPF (a := ac + 1) (by omega) hacM
  rw [hsucc] at c3 c4
  have hX := child_head_eq_window (a := 0) (w := ω.width) (g := ac * p)
    (Prof.properPaddedInverse PF) LY hgs hLY (by omega) (by simpa using c1) (by simpa using c2)
    (Cell.isCut_zero LY) (by simpa using hd1) hU hU0 hV0
  have hY := child_head_eq_window (a := p) (w := ω.width) (g := ac * p) (H := jtSeries)
    (Prof.properPaddedInverse PF) LY hgs hLY (by omega) c3 c4 hd2
    (by rw [show p + (ω.width + 1) = p + ω.width + 1 by omega]; exact Cell.isCut_top LY) hU hU0 hV0
  have hN : ∀ a, neutralHead ω R p a = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (a * p) (a * p)
      (ω.width + 1) := fun a => neutralHead_eq_blk PF hPF p a
  refine ⟨?_, ?_⟩
  · rw [← hX, hN ac]
    simp
  · rw [← hY, ← hsucc, ← hN (ac + 1)]
    exact neutralHead_translate hω hp hf hph hR hspR hRrow (a := ac + 1) (a' := ac) (by omega)
      hacM hac1 (by omega)

end SkewRestorationClock.Cell
