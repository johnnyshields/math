/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PrivateGlue.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.WindowWords
import SkewRestorationClock.Probes.NonribbonRuns

/-!
# Gluing the private-window statements for a layout

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) for a layout of large intervals on the pitch grid.

* `privateRunWords_diagram`: `Grid.privateRunWords` for a diagram `H` that is a translate of the
  cell diagram of the mate profile (the words are translation invariant).
* `privateRunWindows`: the same, with the windows indexed by the private windows `I_j`:
  consecutive private windows of a run have equal words.
* `covered_of_layout`: with `free i` the statement that no large interval `[a, a + l)` contains
  the window `i`, the covered windows carry the words of `K` as soon as every large interval does.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries

/-- **`Grid.privateRunWords` for a translate of the mate profile.** -/
theorem privateRunWords_diagram {n : ℕ} (PH : Profile n) {H : Diagram} {v : ℤ × ℤ}
    (hH : H = translate v PH.cells)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {s w' a M : ℕ} (hs : 1 ≤ s) (hsℓ : s + (w' + 1) ≤ Prof.span PH + 1)
    (hw : a + M * s + (w' + 1) ≤ Prof.span PH + 1) (ha : 0 < a)
    (hsp : a + M * s + w' < Prof.span PH)
    (cFp : ChainCuts (projOp (Prof.span PH) LF jtSeries) s (w' + 1) a M)
    (cFm : ChainCuts (projOp (Prof.span PH) (antiT LF) jtSeries) s (w' + 1) a M)
    (stp : ∀ i ≤ M, blk (projOp (Prof.span PH) LF jtSeries) (a + i * s) (a + i * s) (w' + 1) =
      blk (projOp (Prof.span PH) LF jtSeries) a a (w' + 1))
    (stm : ∀ i ≤ M, blk (projOp (Prof.span PH) (antiT LF) jtSeries) (a + i * s) (a + i * s)
        (w' + 1) = blk (projOp (Prof.span PH) (antiT LF) jtSeries) a a (w' + 1))
    (hΔ : ∀ v, v < w' + 1 →
      Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (a + M * s)
            (a + M * s) (w' + 1)) =
        Matrix.trace (shiftMat (w' + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (a + 0 * s)
            (a + 0 * s) (w' + 1))) :
    ∀ i < M, ∀ y ≤ w',
      wordY H (a + (i + 1) * s + y) = wordY H (a + i * s + y) ∧
        wordX H (a + (i + 1) * s + y) = wordX H (a + i * s + y) := by
  intro i hi y hy
  have hc := PH.isConnectedSkew_cells
  rw [hH, Operators.wordY_translate v hc, Operators.wordX_translate v hc,
    Operators.wordY_translate v hc, Operators.wordX_translate v hc]
  exact privateRunWords PH hF h0F hlastF hχ hs hsℓ hw ha hsp cFp cFm stp stm hΔ i hi y hy

/-- **Consecutive private windows of a run have equal words**, the windows `I_j` of the pitch grid:
`privateRunWords_diagram` at the start `a = (w + 1) + j₀ p`, spacing `p` and length `p - w - 1`. -/
theorem privateRunWindows {n : ℕ} (PH : Profile n) {H : Diagram} {v : ℤ × ℤ}
    (hH : H = translate v PH.cells)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w j₀ M : ℕ} (hw2 : w + 2 ≤ p)
    (hsℓ : p + (p - w - 2 + 1) ≤ Prof.span PH + 1)
    (hw : (w + 1) + j₀ * p + M * p + (p - w - 2 + 1) ≤ Prof.span PH + 1)
    (hsp : (w + 1) + j₀ * p + M * p + (p - w - 2) < Prof.span PH)
    (cFp : ChainCuts (projOp (Prof.span PH) LF jtSeries) p (p - w - 2 + 1) ((w + 1) + j₀ * p) M)
    (cFm : ChainCuts (projOp (Prof.span PH) (antiT LF) jtSeries) p (p - w - 2 + 1)
      ((w + 1) + j₀ * p) M)
    (stp : ∀ i ≤ M, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + j₀ * p + i * p)
        ((w + 1) + j₀ * p + i * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + j₀ * p) ((w + 1) + j₀ * p)
        (p - w - 2 + 1))
    (stm : ∀ i ≤ M, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + j₀ * p + i * p)
        ((w + 1) + j₀ * p + i * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + j₀ * p) ((w + 1) + j₀ * p)
        (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + j₀ * p + M * p) ((w + 1) + j₀ * p + M * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + j₀ * p + 0 * p) ((w + 1) + j₀ * p + 0 * p) (p - w - 2 + 1))) :
    ∀ i < M, ∀ r, w < r → r < p →
      wordX H ((j₀ + i + 1) * p + r) = wordX H ((j₀ + i) * p + r) ∧
        wordY H ((j₀ + i + 1) * p + r) = wordY H ((j₀ + i) * p + r) := by
  intro i hi r hr1 hr2
  have := privateRunWords_diagram PH hH hF h0F hlastF hχ (s := p) (w' := p - w - 2)
    (a := (w + 1) + j₀ * p) (M := M) (by omega) hsℓ hw (by omega) hsp cFp cFm stp stm hΔ i hi
    (r - (w + 1)) (by omega)
  have e1 : (w + 1) + j₀ * p + (i + 1) * p + (r - (w + 1)) = (j₀ + i + 1) * p + r := by
    have : (j₀ + i + 1) * p = j₀ * p + (i + 1) * p := by ring
    omega
  have e2 : (w + 1) + j₀ * p + i * p + (r - (w + 1)) = (j₀ + i) * p + r := by
    have : (j₀ + i) * p = j₀ * p + i * p := by ring
    omega
  rw [e1, e2] at this
  exact ⟨this.2, this.1⟩

/-- **The covered windows of a layout.**  If every whole large interval `[a, a + l)` of windows has
the words of `K` on its private windows, so does every window that is not free. -/
theorem covered_of_layout {B K : Diagram} {p w : ℕ} (large : ℕ → ℕ → Prop)
    (hlarge : ∀ a l, large a l → ∀ i, a ≤ i → i < a + l → PrivateWindowWords B K p w i) :
    ∀ i, ¬ (¬ ∃ a l, large a l ∧ a ≤ i ∧ i < a + l) → PrivateWindowWords B K p w i := by
  intro i hi
  push Not at hi
  obtain ⟨a, l, hl, h1, h2⟩ := hi
  exact hlarge a l hl i h1 h2

end SkewRestorationClock.Grid
