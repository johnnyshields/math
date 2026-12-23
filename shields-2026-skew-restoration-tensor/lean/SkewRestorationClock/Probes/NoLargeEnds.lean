/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/NoLargeEnds.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.NoLargeReturn

/-!
# The two end inputs of `privateReturnFinal_nolarge`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

* `MateWindow0Words`: some diagram `K` carries the private words of window `0` of the mate.  It is trivially true
  (`mateWindow0Words_self`, `K` = the mate): `NonribbonPrivate` asks only `∃ K`, so the window-`0` input of the
  no-large theorem is free (`privateReturnFinal_nolarge_self`).  The content is then the periodicity of the private
  words, which the theorem proves from `hΔ` and the source.
* `MateEndBlocksFromPairedSum`: the equality `hΔ` of the traces of the end blocks of the mate's projection.  It is the
  statement the paper takes from `lem:windows` ("the two end private blocks on the mate agree separately in each read",
  tex l. 788-789); it is not a consequence of the paired sum: the paired sum with the source stationarity gives only
  that the difference of the end blocks is invariant under the reflection exchanging the two reads.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- Some diagram carries the private words of window `0` of `B`. -/
def MateWindow0Words (B : Diagram) (p w : ℕ) : Prop := ∃ K : Diagram, PrivateWindowWords B K p w 0

theorem mateWindow0Words_self (B : Diagram) (p w : ℕ) : MateWindow0Words B p w :=
  ⟨B, fun r _ _ => by simp⟩

/-- **The equal end blocks `hΔ` of the mate's projection** (the premise `hΔ` of `privateReturnFinal_nolarge`). -/
def MateEndBlocksFromPairedSum {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p w Mw : ℕ) : Prop :=
  ∀ v, v < p - w - 2 + 1 →
    Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOp m L jtSeries) ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p) (p - w - 2 + 1)) =
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
        blk (projOp m L jtSeries) ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1))

section Main

variable {n : ℕ}

/-- **`lem:private-return` for a mate with no large component, with `K` the mate itself**: the window-`0` input is
absent.  The remaining inputs on the mate's side are `MateEndBlocksFromPairedSum` and the absence of large components. -/
theorem privateReturnFinal_nolarge_self (PH : Profile n)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    {nFp nFm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span PH) LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp (Prof.span PH) (antiT LF) jtSeries) nFm p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : MateEndBlocksFromPairedSum (Prof.properPaddedInverse PH) p w Mw)
    (hsrcS : ∀ i ≤ Mw, SourceCrossZero (projOp (Prof.span PH) LF jtSeries)
      (projOp (Prof.span PH) (antiT LF) jtSeries) (i * p) p)
    (hsrcE : ∀ i ≤ Mw, SourceCrossZero (projOp (Prof.span PH) LF jtSeries)
      (projOp (Prof.span PH) (antiT LF) jtSeries) (i * p + (w + 1)) p)
    (hno : ∀ A B, IsPosComp (profRows PH, profCols PH) A B → B - A < p) :
    PrivateReturnFinal PH PH.cells (Prof.properPaddedInverse PH) 1 1 p w Mw (fun _ _ => False) :=
  privateReturnFinal_nolarge PH PH.cells hF h0F hlastF hχ hw hMw hm SFp SFm stp stm hΔ hsrcS hsrcE
    (fun r _ _ => by simp) hno

end Main

end SkewRestorationClock.Probes
