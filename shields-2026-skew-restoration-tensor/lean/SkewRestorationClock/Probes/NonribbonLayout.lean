/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/NonribbonLayout.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.PrivateGlue
import SkewRestorationClock.Probes.NonribbonHeads

/-!
# `NonribbonRuns` from the per-layout inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) for a layout of large intervals.

For the mate profile `PH` of `H`, a layout is an inner `K` and a predicate `large a l` on the whole
large intervals `[a p, a p + l p + w]`; a window is free when no large interval covers it.  The
inputs, each exactly the hypothesis of a proved lemma of `Probes/WindowWords` and
`Probes/PrivateGlue`:

* `CoveredInterval`: a trial board `T` whose window selection on the interval equals the mate's
  (`hsel` of `Grid.lem_private_return`) and whose private windows carry the words of `K`
  (`Grid.coveredWindowWords`);
* run starts carry the words of `K` (`lem:windows`);
* `RunChain`: the chain data of the source along a run (`Grid.privateRunWindows`).

`nonribbonRuns_of_layout` derives `NonribbonRuns` from these.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries SkewRestorationClock

/-- The whole large interval `[a p, a p + l p + w]` is covered by a trial board `T` with the same
window selections as the mate, whose private windows carry the words of `K`. -/
def CoveredInterval {n : ℕ} (PH : Profile n) (K : Diagram) (p w a l : ℕ) : Prop :=
  ∃ (T : Diagram) (CT IT : Finset (Fin (Prof.span PH + 1)))
    (hw : a * p + (l * p + w + 1) ≤ Prof.span PH + 1),
    (∀ k, (wordX T k = 0 ∨ wordX T k = 1) ∧ (wordY T k = 0 ∨ wordY T k = 1)) ∧
    BoardWords T CT IT ∧ w < p ∧ a * p + (l * p + w) < Prof.span PH ∧
    winSel (a * p) (l * p + w) hw (Finset.univ.image (Prof.properCol PH)) =
      winSel (a * p) (l * p + w) hw CT ∧
    winSel (a * p) (l * p + w) hw (Finset.univ.image (Prof.properRow PH)) =
      winSel (a * p) (l * p + w) hw IT ∧
    ∀ i, a ≤ i → i < a + l → PrivateWindowWords T K p w i

/-- The chain data along a run of free private windows containing the windows `i` and `i + 1`
(the hypotheses of `Grid.privateRunWindows`). -/
def RunChain {n : ℕ} (PH : Profile n) (H : Diagram) (v : ℤ × ℤ) (p w i : ℕ) : Prop :=
  H = translate v PH.cells ∧ w + 2 ≤ p ∧
  ∃ (j₀ M : ℕ), j₀ ≤ i ∧ i < j₀ + M ∧
  ∃ (LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
    (CF IF : Finset (Fin (Prof.span PH + 1))),
    IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF ∧ 0 ∉ CF ∧
    Fin.last (Prof.span PH) ∉ IF ∧
    coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ∧
    p + (p - w - 2 + 1) ≤ Prof.span PH + 1 ∧
    (w + 1) + j₀ * p + M * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 ∧
    (w + 1) + j₀ * p + M * p + (p - w - 2) < Prof.span PH ∧
    ChainCuts (projOp (Prof.span PH) LF jtSeries) p (p - w - 2 + 1) ((w + 1) + j₀ * p) M ∧
    ChainCuts (projOp (Prof.span PH) (antiT LF) jtSeries) p (p - w - 2 + 1)
      ((w + 1) + j₀ * p) M ∧
    (∀ i ≤ M, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + j₀ * p + i * p)
        ((w + 1) + j₀ * p + i * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + j₀ * p) ((w + 1) + j₀ * p)
        (p - w - 2 + 1)) ∧
    (∀ i ≤ M, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + j₀ * p + i * p)
        ((w + 1) + j₀ * p + i * p) (p - w - 2 + 1) =
      blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + j₀ * p) ((w + 1) + j₀ * p)
        (p - w - 2 + 1)) ∧
    ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + j₀ * p + M * p) ((w + 1) + j₀ * p + M * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + j₀ * p + 0 * p) ((w + 1) + j₀ * p + 0 * p) (p - w - 2 + 1))

/-- A run chain gives the equality of the words of the windows `i` and `i + 1`. -/
theorem words_of_runChain {n : ℕ} {PH : Profile n} {H : Diagram} {v : ℤ × ℤ} {p w i : ℕ}
    (h : RunChain PH H v p w i) (r : ℕ) (hr1 : w < r) (hr2 : r < p) :
    wordX H ((i + 1) * p + r) = wordX H (i * p + r) ∧
      wordY H ((i + 1) * p + r) = wordY H (i * p + r) := by
  obtain ⟨hH, hw2, j₀, M, hj1, hj2, LF, CF, IF, hF, h0F, hlast, hχ, hsℓ, hw, hsp, cFp, cFm, stp,
    stm, hΔ⟩ := h
  obtain ⟨i', rfl⟩ : ∃ i', i = j₀ + i' := ⟨i - j₀, by omega⟩
  exact privateRunWindows PH hH hF h0F hlast hχ hw2 hsℓ hw hsp cFp cFm stp stm hΔ i'
    (by omega) r hr1 hr2

end SkewRestorationClock.Grid

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

/-- **The layout inputs for a nonribbon outer.** -/
def NonribbonLayout : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ (K : Diagram) (large : ℕ → ℕ → Prop),
          ∀ {m : ℕ} (PH : Profile m) (v : ℤ × ℤ), H = translate v PH.cells →
            (∀ a l, large a l → Grid.CoveredInterval PH K p χ.ω.width a l) ∧
            (∀ i < span χ.D, (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
              (i = 0 ∨ ¬ ∀ a l, large a l → ¬ (a ≤ i - 1 ∧ i - 1 < a + l)) →
              Grid.PrivateWindowWords H K p χ.ω.width i) ∧
            (∀ i, i + 1 < span χ.D → (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
              (∀ a l, large a l → ¬ (a ≤ i + 1 ∧ i + 1 < a + l)) →
              Grid.RunChain PH H v p χ.ω.width i)

/-- **`NonribbonRuns` from the layout inputs.** -/
theorem nonribbonRuns_of_layout (h : NonribbonLayout) : NonribbonRuns := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, large, hL⟩ := h n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨m, PH, v, hHeq⟩ := hH.exists_profile
  obtain ⟨hcov, hstart, hrun⟩ := hL PH v hHeq
  have hwX : ∀ k, wordX H k = wordX PH.cells k := fun k => by
    rw [hHeq]; exact Operators.wordX_translate v PH.isConnectedSkew_cells k
  have hwY : ∀ k, wordY H k = wordY PH.cells k := fun k => by
    rw [hHeq]; exact Operators.wordY_translate v PH.isConnectedSkew_cells k
  have hbin : ∀ k, (wordX PH.cells k = 0 ∨ wordX PH.cells k = 1) ∧
      (wordY PH.cells k = 0 ∨ wordY PH.cells k = 1) := fun k => word_binary PH.isConnectedSkew_cells k
  refine ⟨K, fun i => ∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l), ?_, hstart, ?_⟩
  · intro i hi hnf r hr1 hr2
    push Not at hnf
    obtain ⟨a, l, hl, h1, h2⟩ := hnf
    obtain ⟨T, CT, IT, hw, hbT, hTb, hwp, hs, hC, hI, hK⟩ := hcov a l hl
    have := Grid.coveredWindowWords (A := PH.cells) (T := T) (K := K)
      (Grid.boardWords_proper PH) hTb hbin hbT hw hC hI hwp hs hK i h1 h2
    obtain ⟨hx, hy⟩ := this r hr1 hr2
    rw [hwX, hwY]
    exact ⟨hx, hy⟩
  · intro i hi hf1 hf2 r hr1 hr2
    exact Grid.words_of_runChain (hrun i hi hf1 hf2) r hr1 hr2

/-- **`thm:pitch` from the head inclusions of the ribbon case, the layout inputs and the head
sandwich and populations of the nonribbon case.** -/
theorem thmPitch_of_layout (hsel : RibbonSelIncl) (hL : NonribbonLayout) (hS : NonribbonSandwich)
    (hP : NonribbonPopulations) : ThmPitch :=
  thmPitch_of_heads hsel (nonribbonPrivate_of_runs (nonribbonRuns_of_layout hL))
    (nonribbonHeads_of hS hP)

end SkewRestorationClock.Ribbon
