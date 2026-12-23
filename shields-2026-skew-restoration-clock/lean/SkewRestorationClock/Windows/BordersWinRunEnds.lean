/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.MateEndBlocks
import SkewRestorationClock.Domino.Block0
import SkewRestorationClock.Windows.BordersWinBeta

/-!
# The end blocks of a run of free windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`,
proof, l. 777-790): "The outside cuts localize both triangular multiplications" and "The two end
private blocks on the mate agree separately in each read: they are the same private word of `K`
with the same gauges".

`MateRunEndBlocks L p w i j`: the traces of the greatest-displacement shifts of the principal
blocks of the projection at the private windows `i` and `j` agree.  At `i = 0`, `j = Mw - 1` this
is `MateEndBlocksFromPairedSum` (`mateEndBlocks_iff_run`).

`mateRunEndBlocks_of_windows`: the template `Probes.mateEndBlocks_of_windows` with the windows `0`
and `Mw - 1` replaced by any two windows `i`, `j`: the four cuts of the proper padded inverse at
the two ends of each window and one diagram `K` whose private word both windows carry give the
equal blocks.

`isCut_before_comp`, `isCut_after_comp`: a positive component `[A, B]` of a profile is bounded by
the cuts `A` and `B + 1` of its proper padded inverse.  A maximal run of free windows between two
large components thus has the cut at its start (`B + 1`, `B = i p + w`) and at its end
(`A' = (j + 1) p`); the cuts at the interior heads of the run are the free-head cuts.  The words
of the run's end windows are not those of a large component: the first and last `p`-diagonal
windows of `lem:windows` lie inside the component, so `PrivateWindowWords` at a run's end is an
input here.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Probes PowerSeries

/-- **The equal traces of the greatest-displacement blocks at two private windows.** -/
def MateRunEndBlocks {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p w i j : ℕ) : Prop :=
  ∀ v, v < p - w - 2 + 1 →
    Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOp m L jtSeries) ((w + 1) + j * p) ((w + 1) + j * p) (p - w - 2 + 1)) =
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOp m L jtSeries) ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1))

/-- The equal end blocks of the whole board are the case of the first and the last window. -/
theorem mateEndBlocks_iff_run {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p w Mw : ℕ) : MateEndBlocksFromPairedSum L p w Mw ↔ MateRunEndBlocks L p w 0 (Mw - 1) :=
  Iff.rfl

/-- **Equal words on two private windows, and the four cuts, give equal blocks.** -/
theorem mateRunEndBlocks_of_words {n : ℕ} (PH : Profile n) {p w i j : ℕ}
    (hw : w + 2 ≤ p) (hi : (i + 1) * p ≤ Prof.span PH) (hj : (j + 1) * p ≤ Prof.span PH)
    (c1 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + i * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) ((i + 1) * p))
    (c3 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + j * p))
    (c4 : IsCut (Prof.properPaddedInverse PH) ((j + 1) * p))
    (hword : ∀ r, w < r → r < p →
      wordX PH.cells (j * p + r) = wordX PH.cells (i * p + r) ∧
        wordY PH.cells (j * p + r) = wordY PH.cells (i * p + r)) :
    MateRunEndBlocks (Prof.properPaddedInverse PH) p w i j := by
  intro v hv
  have hip : (i + 1) * p = i * p + p := by ring
  have hjp : (j + 1) * p = j * p + p := by ring
  have hwi : (w + 1) + i * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
  have hwj : (w + 1) + j * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
  have key : blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        ((w + 1) + j * p) ((w + 1) + j * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) := by
    unfold projOp
    refine blk_projOpOf_congr_flags (Prof.isPaddedInverse_properPaddedInverse PH) hwj hwi
      c3 ?_ c1 ?_ ?_ ?_ _
    · rw [show (w + 1) + j * p + (p - w - 2 + 1) = (j + 1) * p by
        have : (j + 1) * p = j * p + p := by ring
        omega]
      exact c4
    · rw [show (w + 1) + i * p + (p - w - 2 + 1) = (i + 1) * p by
        have : (i + 1) * p = i * p + p := by ring
        omega]
      exact c2
    · ext x
      rw [mem_winSel_cols, mem_winSel_cols]
      have hx := x.2
      have e1 := hword (w + 1 + x) (by omega) (by omega)
      rw [show (w + 1) + j * p + (x : ℕ) = j * p + (w + 1 + x) by ring] at *
      rw [show (w + 1) + i * p + (x : ℕ) = i * p + (w + 1 + x) by ring] at *
      rw [e1.2]
      constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, Nat.pos_iff_ne_zero.mp
        (Nat.lt_of_lt_of_le (by omega : 0 < w + 1 + (x : ℕ)) (Nat.le_add_left _ _))⟩
    · ext x
      rw [mem_winSel_rows, mem_winSel_rows]
      have hx := x.2
      have e1 := hword (w + 1 + x) (by omega) (by omega)
      rw [show (w + 1) + j * p + (x : ℕ) = j * p + (w + 1 + x) by ring] at *
      rw [show (w + 1) + i * p + (x : ℕ) = i * p + (w + 1 + x) by ring] at *
      rw [e1.1]
      constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩
  rw [key]

/-- **Two private windows carrying the words of one diagram `K`** have equal blocks. -/
theorem mateRunEndBlocks_of_windows {n : ℕ} (PH : Profile n) (K : Diagram) {p w i j : ℕ}
    (hw : w + 2 ≤ p) (hi : (i + 1) * p ≤ Prof.span PH) (hj : (j + 1) * p ≤ Prof.span PH)
    (c1 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + i * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) ((i + 1) * p))
    (c3 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + j * p))
    (c4 : IsCut (Prof.properPaddedInverse PH) ((j + 1) * p))
    (hKi : PrivateWindowWords PH.cells K p w i) (hKj : PrivateWindowWords PH.cells K p w j) :
    MateRunEndBlocks (Prof.properPaddedInverse PH) p w i j :=
  mateRunEndBlocks_of_words PH hw hi hj c1 c2 c3 c4 fun r h1 h2 =>
    ⟨(hKj r h1 h2).1.trans (hKi r h1 h2).1.symm, (hKj r h1 h2).2.trans (hKi r h1 h2).2.symm⟩

/-- **The cut before a positive component**: `A` is a cut of the proper padded inverse. -/
theorem isCut_before_comp {n : ℕ} (P : Profile n) {A B : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) :
    IsCut (Prof.properPaddedInverse P) A := by
  have hA : 1 ≤ A := cols_pos P (posComp_a h).1
  have hb : B < Prof.span P := rows_lt_span P (posComp_b h).1
  have hAB := h.1
  obtain ⟨h1, -, -⟩ := Strip.heights_of_isPosComp P (B := P.cells)
    ⟨0, (SkewGluing.translate_zero).symm⟩ hA hb h
  have := Domino.isCut_properPaddedInverse P (w := A - 1) (by omega) h1
  rwa [show A - 1 + 1 = A by omega] at this

/-- **The cut after a positive component**: `B + 1` is a cut of the proper padded inverse. -/
theorem isCut_after_comp {n : ℕ} (P : Profile n) {A B : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) :
    IsCut (Prof.properPaddedInverse P) (B + 1) := by
  have hA : 1 ≤ A := cols_pos P (posComp_a h).1
  have hb : B < Prof.span P := rows_lt_span P (posComp_b h).1
  obtain ⟨-, -, h3⟩ := Strip.heights_of_isPosComp P (B := P.cells)
    ⟨0, (SkewGluing.translate_zero).symm⟩ hA hb h
  exact Domino.isCut_properPaddedInverse P hb h3

/-- **`hΔ` of a run of free windows bordered by two large components**: the run starts after the
large component `[A, i p + w]` and ends before `[(j + 1) p, B']`.  The cuts at the interior heads
`(i + 1) p` and `j p + w + 1` (free heads of the run, or the component ends when `i = j`) and the
equal private words of the two end windows are the inputs; the cuts at the run's ends are those of
the components. -/
theorem mateRunEndBlocks_of_comps {n : ℕ} (PH : Profile n) {p w i j A B A' B' : ℕ}
    (hw : w + 2 ≤ p) (hij : i ≤ j) (h : IsPosComp (profRows PH, profCols PH) A B)
    (hB : B = i * p + w)
    (h' : IsPosComp (profRows PH, profCols PH) A' B') (hA' : A' = (j + 1) * p)
    (c2 : IsCut (Prof.properPaddedInverse PH) ((i + 1) * p))
    (c3 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + j * p))
    (hword : ∀ r, w < r → r < p →
      wordX PH.cells (j * p + r) = wordX PH.cells (i * p + r) ∧
        wordY PH.cells (j * p + r) = wordY PH.cells (i * p + r)) :
    MateRunEndBlocks (Prof.properPaddedInverse PH) p w i j := by
  have hb' : B' < Prof.span PH := rows_lt_span PH (posComp_b h').1
  have hA'b : A' < B' := h'.1
  have hmono : (i + 1) * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
  have c1 : IsCut (Prof.properPaddedInverse PH) ((w + 1) + i * p) := by
    have := isCut_after_comp PH h
    rwa [show B + 1 = (w + 1) + i * p by omega] at this
  have c4 : IsCut (Prof.properPaddedInverse PH) ((j + 1) * p) := by
    have := isCut_before_comp PH h'
    rwa [hA'] at this
  exact mateRunEndBlocks_of_words PH hw (by omega) (by omega) c1 c2 c3 c4 hword

end SkewRestorationClock.Windows
