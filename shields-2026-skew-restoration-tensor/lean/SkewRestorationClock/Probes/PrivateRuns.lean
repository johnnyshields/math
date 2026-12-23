/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PrivateRuns.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Grid.PrivateBitsChain
import SkewRestorationClock.Ribbon.PrivateStationary

/-!
# The private words of the mate along runs of free private windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The two end private blocks on the mate agree separately in each
read by `lem:windows` ... Thus the greatest-displacement trace in `lem:stationary` telescopes
again ... On free private squares undo the common gauges and read both flags.  The covered words
were already known."

The private window `I_i` of the mate carries the words of `K` (`PrivateWindowWords`).  The
proof has three kinds of window:

* a window covered by a large interval: its words are those of `K` (`hcov`, the covered words);
* the first window of a run of free windows, a window at the start or next to a covered one: its
  words are those of `K` (`hstart`, `lem:windows`);
* a free window next to a free window: the two have equal words (`hstat`, stationarity).

`privateBits_of_runs` assembles `Grid.PrivateBitsFromK` from these.  `privateRunWords` derives the
stationarity of the words along a run of free windows from `Ribbon.mate_flags_stationary` applied
to the proper padded inverse of the mate profile, with the chain data of the source as the named
hypotheses of that theorem.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries

/-- The private window `I_i` of `B` carries the words of `K`. -/
def PrivateWindowWords (B K : Diagram) (p w i : ℕ) : Prop :=
  ∀ r, w < r → r < p → wordX B (i * p + r) = wordX K r ∧ wordY B (i * p + r) = wordY K r

/-- **`PrivateBitsFromK` from covered windows, run starts and stationarity.** -/
theorem privateBits_of_runs {B K : Diagram} {p w M : ℕ} (free : ℕ → Prop)
    (hcov : ∀ i < M, ¬ free i → PrivateWindowWords B K p w i)
    (hstart : ∀ i < M, free i → (i = 0 ∨ ¬ free (i - 1)) → PrivateWindowWords B K p w i)
    (hstat : ∀ i, i + 1 < M → free i → free (i + 1) → ∀ r, w < r → r < p →
      wordX B ((i + 1) * p + r) = wordX B (i * p + r) ∧
        wordY B ((i + 1) * p + r) = wordY B (i * p + r)) :
    PrivateBitsFromK p w M B K := by
  intro i hi r hr1 hr2
  have key : ∀ j, j < M → PrivateWindowWords B K p w j := by
    intro j
    induction j with
    | zero =>
      intro hj
      by_cases hf : free 0
      · exact hstart 0 hj hf (Or.inl rfl)
      · exact hcov 0 hj hf
    | succ j ih =>
      intro hj
      by_cases hf : free (j + 1)
      · by_cases hf' : free j
        · intro r hr1 hr2
          have h1 := hstat j hj hf' hf r hr1 hr2
          have h2 := ih (by omega) r hr1 hr2
          rw [h1.1, h1.2]; exact h2
        · exact hstart (j + 1) hj hf (Or.inr (by simpa using hf'))
      · exact hcov (j + 1) hj hf
  exact key i hi r hr1 hr2

/-- **The words of the mate are stationary along a run of free private windows.**  For the proper
padded inverse of the mate profile `PH`, a padded inverse `LF` of the source with the same value of
`χ`, the chain data of the source (cuts of both readings at the run of windows
`[a + i s, a + i s + w']`, stationary source blocks) and equal end traces of the mate, the words of
`PH` on consecutive windows of the run agree. -/
theorem privateRunWords {n : ℕ} (PH : Profile n)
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
      wordY PH.cells (a + (i + 1) * s + y) = wordY PH.cells (a + i * s + y) ∧
        wordX PH.cells (a + (i + 1) * s + y) = wordX PH.cells (a + i * s + y) := by
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have key := mate_flags_stationary hF hH h0F (Prof.properPadded_zero_notMem (P := PH)) hlastF
    (Prof.properPadded_last_notMem (P := PH)) hχ hs hsℓ hw cFp cFm stp stm hΔ
  intro i hi y hy
  have hmi : i * s ≤ M * s := Nat.mul_le_mul_right s hi.le
  have hmi1 : (i + 1) * s ≤ M * s := Nat.mul_le_mul_right s hi
  obtain ⟨hC, hI⟩ := (key i hi (by omega) (by omega)).1
  exact words_eq_of_winSel PH (a := a + (i + 1) * s) (a' := a + i * s) (w := w') (by omega)
    (by omega) hC hI (by omega) (by omega) (by omega) (by omega) y hy

end SkewRestorationClock.Grid
