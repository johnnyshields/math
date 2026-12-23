/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PrivateReturnFinal.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.StripSelf2
import SkewRestorationClock.Probes.FlagsFromChain
import SkewRestorationClock.Probes.PrivateRuns

/-!
# The private return of the mate: the compensated chain from the strip restrictions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "For each private interval `I_i`, test the differentiated projection
... Canceling `C` now gives `eq:edge`. ... The paired principal sums agree and are stationary by the
source strip. ... Thus the greatest-displacement trace in `lem:stationary` telescopes again, with zero
source value, giving all upper entries.  On free private squares undo the common gauges and read both
flags.  The covered words were already known."

* `StripHyp`: the restrictions of `lem:strip` on a reading `P` with its compensation `N = M_n`:
  the row bound (`StripRows`), the band periodicity for the columns `y ≥ p` (`StripPeriodicFrom`), the vanishing first row, the
  private-column bound (`StripColsPriv`), a unit `n`, and `P P = P`.
* `blockChange_of_strip`: with `StripHyp` for the four readings (source and mate, both turns), the
  stationary source blocks and the equal end traces, the upper triangles of the changes of the
  principal blocks of the mate between consecutive private windows vanish (`eq:edge` on every private
  window, in or out of large intervals, then `Ribbon.mate_blocks_upper_stationary_C`).
* `privateBits_of_strip`: `Grid.PrivateBitsFromK` for the mate: covered windows and run starts carry
  the words of `K` (`hcov`, `hstart`: "the covered words were already known", `lem:windows`), and two
  consecutive free windows have equal flags (`flags_of_free_chain`) hence equal words.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries
  Matrix

/-- **The restrictions of `lem:strip` on a reading `P` with its compensation `M_n`.** -/
structure StripHyp {K : Type*} [Field K] {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (n : K⟦X⟧) (p w M : ℕ) : Prop where
  rows : StripRows P p M
  per : StripPeriodicFrom P p M p
  row0 : ∀ l, ext P 0 l = 0
  colsPriv : StripColsPriv (P * mulMat m n) p w M
  unit : constantCoeff n ≠ 0
  idem : P * P = P

/-- The hypotheses are consistent: the zero matrix satisfies `StripHyp`. -/
theorem stripHyp_zero {K : Type*} [Field K] {m : ℕ} (p w M : ℕ) :
    StripHyp (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (1 : K⟦X⟧) p w M := by
  have h0 : ∀ i j : ℕ, Operators.ext (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j = 0 := by
    intro i j; unfold Operators.ext; split_ifs <;> simp
  refine ⟨fun k l _ _ _ => h0 k l, fun x y _ _ _ => by rw [h0, h0], fun l => h0 0 l,
    fun k l _ _ _ => ?_, by simp, Matrix.mul_zero _⟩
  rw [Matrix.zero_mul]; exact h0 k l

section Chain

variable {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

/-- **The upper triangles of the changes of the mate's principal blocks vanish**, from the strip
restrictions of the four readings. -/
theorem blockChange_of_strip
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : m = Mw * p + w)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp m LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp m (antiT LF) jtSeries) nFm p w Mw)
    (SHp : StripHyp (projOp m LH jtSeries) nHp p w Mw)
    (SHm : StripHyp (projOp m (antiT LH) jtSeries) nHm p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp m LF jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
      (p - w - 2 + 1) = blk (projOp m LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp m (antiT LF) jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
      (p - w - 2 + 1) = blk (projOp m (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp m LH jtSeries) ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p)
            (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp m LH jtSeries) ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1))) :
    (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp m LH jtSeries) ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p)
          (p - w - 2 + 1) -
        blk (projOp m LH jtSeries) ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y
        = 0) ∧
    (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp m (antiT LH) jtSeries) ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p)
          (p - w - 2 + 1) -
        blk (projOp m (antiT LH) jtSeries) ((w + 1) + i * p) ((w + 1) + i * p)
          (p - w - 2 + 1)) x y = 0) := by
  have hp : 0 < p := by omega
  have hw1 : w + 1 ≤ p := by omega
  have e1 : p - (w + 1) = p - w - 2 + 1 := by omega
  have hMp : 2 * p ≤ Mw * p := Nat.mul_le_mul_right p hMw
  have rb : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
      {n : LambdaField⟦X⟧}, IsPaddedInverse (mulMat m jtSeries) L C I → 0 ∉ C →
      Fin.last m ∉ I → StripHyp (projOp m L jtSeries) n p w Mw → ∀ v, 1 ≤ v → v < p - w - 2 + 1 →
        ∀ i < Mw - 1,
          ReadingBlocks (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) p (p - w - 2 + 1)
            ((w + 1) + i * p) := by
    intro L C I n hL h0 hl S v hv hvl i hi
    have := readingBlocks_of_board hL h0 hl n (v := v) (M := Mw) (i := i) hp hw1 hm (by omega)
      S.rows S.per S.colsPriv S.row0 S.unit hv (by omega)
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  have rb0 : ∀ {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {n : LambdaField⟦X⟧},
      StripHyp P n p w Mw → ∀ i < Mw - 1,
        ReadingBlocks0 P p (p - w - 2 + 1) ((w + 1) + i * p) := by
    intro P n S i hi
    have := readingBlocks0_of_strip P n (M := Mw) (i := i) hp hw1 hm (by omega) S.idem
      S.rows S.per S.colsPriv S.row0 S.unit
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  exact mate_blocks_upper_stationary_C hF hH h0F h0H hlastF hlastH hχ (s := p)
    (ℓ := p - w - 2 + 1) (a := w + 1) (M := Mw - 1) hp (by omega)
    (fun v hv hvl i hi => rb hF h0F hlastF SFp v hv hvl i hi)
    (fun v hv hvl i hi => rb hF' h0F' hlF' SFm v hv hvl i hi)
    (fun v hv hvl i hi => rb hH h0H hlastH SHp v hv hvl i hi)
    (fun v hv hvl i hi => rb hH' h0H' hlH' SHm v hv hvl i hi)
    (fun i hi => rb0 SFp i hi) (fun i hi => rb0 SFm i hi)
    (fun i hi => rb0 SHp i hi) (fun i hi => rb0 SHm i hi) stp stm hΔ

end Chain

section Bits

variable {n : ℕ}

/-- **`PrivateBitsFromK` for the mate from the strip restrictions** (`lem:private-return`: "every
private interval has its prescribed bits from `K`").  The covered windows and the run starts carry the
words of `K` (`hcov`, `hstart`); two consecutive free windows have equal flags by the vanishing of
the upper triangle of the change of the principal blocks (`blockChange_of_strip`) and the cuts of
the free windows (`flags_of_free_chain`), hence equal words. -/
theorem privateBits_of_strip (PH : Profile n) (K : Diagram)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span PH) LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp (Prof.span PH) (antiT LF) jtSeries) nFm p w Mw)
    (SHp : StripHyp (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) nHp p w Mw)
    (SHm : StripHyp (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) nHm
      p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1)))
    (large : ℕ → ℕ → Prop)
    (hfree : ∀ j ≤ Mw, (¬ ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l) →
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (hint : ∀ a l, large a l → IsCut (Prof.properPaddedInverse PH) (a * p) ∧
      IsCut (Prof.properPaddedInverse PH) (a * p + (l * p + w + 1)))
    (hcov : ∀ i < Mw, (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) → PrivateWindowWords PH.cells K p w i)
    (hstart : ∀ i < Mw, ¬ (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) →
      (i = 0 ∨ ¬ ¬ (∃ a l, large a l ∧ a ≤ i - 1 ∧ i - 1 < a + l)) →
        PrivateWindowWords PH.cells K p w i) :
    PrivateBitsFromK p w Mw PH.cells K := by
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0H := Prof.properPadded_zero_notMem (P := PH)
  have hlastH := Prof.properPadded_last_notMem (P := PH)
  obtain ⟨hup, -⟩ := blockChange_of_strip hF hH h0F h0H hlastF hlastH hχ hw hMw hm SFp SFm SHp SHm
    stp stm hΔ
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hU : constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  refine privateBits_of_runs (fun i => ¬ ∃ a l, large a l ∧ a ≤ i ∧ i < a + l) ?_ ?_ ?_
  · intro i hi hnf
    exact hcov i hi (by simpa using hnf)
  · intro i hi hf hs
    exact hstart i hi hf (by simpa using hs)
  · intro i hi hfi hfi1 r hr1 hr2
    have hMp : (i + 2) * p ≤ Mw * p := Nat.mul_le_mul_right p (by omega)
    have e2 : (i + 2) * p = i * p + p + p := by ring
    have e3 : (i + 1) * p = i * p + p := by ring
    have hws : (w + 1) + (i + 1) * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
    have hws' : (w + 1) + i * p + (p - w - 2 + 1) ≤ Prof.span PH + 1 := by omega
    have hupi : ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) x y =
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1) x y := by
      intro x y hxy
      have := hup i (by omega) x y hxy
      rw [Matrix.sub_apply] at this
      exact sub_eq_zero.1 this
    obtain ⟨hC, hI⟩ := flags_of_free_chain (L := Prof.properPaddedInverse PH) (H := jtSeries)
      hH hH0 hU large hw hfree hint (i := i) (by omega) hfi hfi1 hws hupi
    have key := words_eq_of_winSel PH (a := (w + 1) + (i + 1) * p) (a' := (w + 1) + i * p)
      (w := p - w - 2) hws hws' hC hI (by omega) (by omega) (by omega) (by omega) (r - (w + 1))
      (by omega)
    rw [show (w + 1) + (i + 1) * p + (r - (w + 1)) = (i + 1) * p + r by omega,
      show (w + 1) + i * p + (r - (w + 1)) = i * p + r by omega] at key
    exact ⟨key.2, key.1⟩

end Bits

section Final

variable {n : ℕ}

/-- **The conclusions of `lem:private-return`** for the mate of profile `PH`, with `LH` its proper
padded inverse, against the trial `LT`, on the whole large intervals `large a l`:
free heads have both cuts, the private intervals carry the bits of `K`, the formulas of the principal
blocks hold, every private interval has its `P`-rows zero on later bands and its `𝒦`-columns zero on
earlier bands, and the upper triangles of the changes of the principal blocks between consecutive
private windows vanish. -/
structure PrivateReturnFinal (PH : Profile n) (K : Diagram)
    (LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
    (R R' : LambdaField⟦X⟧) (p w Mw : ℕ) (large : ℕ → ℕ → Prop) : Prop where
  freeCuts : FreeHeadCuts (Prof.properPaddedInverse PH) p w Mw
    (fun i => ∃ a l, large a l ∧ a ≤ i ∧ i ≤ a + l)
  bits : PrivateBitsFromK p w Mw PH.cells K
  formulas : PrivateReturn jtSeries (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
    (unitU (Prof.span PH) LT jtSeries)
    (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
    (unitU (Prof.span PH) (antiT LT) jtSeries) R R' (Prof.properPaddedInverse PH) LT p w large
  rowsCols : PrivateRowsColumnsZero
    (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
    (kOp (Prof.properPaddedInverse PH)
      (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)) p w Mw
  upper : (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) ∧
    (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0)

/-- **`lem:private-return`, assembled.**  The named inputs are the hypotheses: the strip restrictions of
the four readings (`StripHyp`: `lem:strip` on the source, and on the mate through the trial), the
stationary source blocks and equal end traces (`stp`, `stm`, `hΔ`), the cuts of the free heads and of
the ends of the large intervals (`hfree`, `hint`), the words of the covered windows and run starts
(`hcov`, `hstart`), the cuts and selections of the trial (`hcutT`, `hsel`), the ratios (`hR`, `hR'`,
gridded inverses `hgR`, `hgR'`), the first head rows (`hrows`), and the strip bounds of the trial
(`hS`). -/
theorem lemPrivateReturn_final (PH : Profile n) (K : Diagram)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w Mw t : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span PH) LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp (Prof.span PH) (antiT LF) jtSeries) nFm p w Mw)
    (SHp : StripHyp (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) nHp p w Mw)
    (SHm : StripHyp (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) nHm
      p w Mw)
    (stp : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) LF jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) LF jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (stm : ∀ i ≤ Mw - 1, blk (projOp (Prof.span PH) (antiT LF) jtSeries) ((w + 1) + i * p)
      ((w + 1) + i * p) (p - w - 2 + 1) =
        blk (projOp (Prof.span PH) (antiT LF) jtSeries) (w + 1) (w + 1) (p - w - 2 + 1))
    (hΔ : ∀ v, v < p - w - 2 + 1 →
      Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + (Mw - 1) * p) ((w + 1) + (Mw - 1) * p) (p - w - 2 + 1)) =
        Matrix.trace (shiftMat (p - w - 2 + 1) v *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((w + 1) + 0 * p) ((w + 1) + 0 * p) (p - w - 2 + 1)))
    (large : ℕ → ℕ → Prop)
    (hfree : ∀ j ≤ Mw, (¬ ∃ a l, large a l ∧ a ≤ j ∧ j ≤ a + l) →
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (hint : ∀ a l, large a l → IsCut (Prof.properPaddedInverse PH) (a * p) ∧
      IsCut (Prof.properPaddedInverse PH) (a * p + (l * p + w + 1)))
    (hcov : ∀ i < Mw, (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) → PrivateWindowWords PH.cells K p w i)
    (hstart : ∀ i < Mw, ¬ (∃ a l, large a l ∧ a ≤ i ∧ i < a + l) →
      (i = 0 ∨ ¬ ¬ (∃ a l, large a l ∧ a ≤ i - 1 ∧ i - 1 < a + l)) →
        PrivateWindowWords PH.cells K p w i)
    {LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CT IT : Finset (Fin (Prof.span PH + 1))}
    (hT : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LT CT IT)
    (hcutT : ∀ a l, large a l → IsCut LT (a * p) ∧ IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ a l, large a l → ∀ hw : a * p + (l * p + w + 1) ≤ Prof.span PH + 1,
      winSel (a * p) (l * p + w) hw (Finset.univ.image (Prof.properCol PH)) =
          winSel (a * p) (l * p + w) hw CT ∧
        winSel (a * p) (l * p + w) hw (Finset.univ.image (Prof.properRow PH)) =
          winSel (a * p) (l * p + w) hw IT)
    {R R' : LambdaField⟦X⟧}
    (hUT : constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0)
    (hR : unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries =
      R * unitU (Prof.span PH) LT jtSeries)
    (hR' : unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries =
      R' * unitU (Prof.span PH) (antiT LT) jtSeries)
    (hrows : ∀ a l, large a l →
      LocalRowsAgree (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (projOp (Prof.span PH) LT jtSeries)
        (kOp (Prof.properPaddedInverse PH)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries))
        (kOp LT (unitU (Prof.span PH) LT jtSeries) (unitU (Prof.span PH) (antiT LT) jtSeries))
        (a * p) w)
    (hS : StripBounds (projOp (Prof.span PH) LT jtSeries)
      (kOp LT (unitU (Prof.span PH) LT jtSeries) (unitU (Prof.span PH) (antiT LT) jtSeries))
      p w Mw)
    (hlarge : ∀ a l, large a l → a + l ≤ Mw ∧ l ≤ t)
    (hgR : GriddedBelow p (t * p) R⁻¹) (hgR' : GriddedBelow p (t * p) R'⁻¹) :
    PrivateReturnFinal PH K LT R R' p w Mw large := by
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0H := Prof.properPadded_zero_notMem (P := PH)
  have hUH : constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hform : PrivateReturn jtSeries
      (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (unitU (Prof.span PH) LT jtSeries)
      (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      (unitU (Prof.span PH) (antiT LT) jtSeries) R R' (Prof.properPaddedInverse PH) LT p w large :=
    lem_private_return hH hT hint hcutT hsel hUH hUT hR hR' hrows
  have hp0 : p ≠ 0 := by omega
  exact ⟨fun i hi hnc => hfree i hi hnc,
    privateBits_of_strip PH K hF h0F hlastF hχ hw hMw hm SFp SFm SHp SHm stp stm hΔ large hfree
      hint hcov hstart,
    hform,
    privateRowsColumnsZero_of_strip hm hp0 hform hS hint hfree hlarge hgR hgR',
    blockChange_of_strip hF hH h0F h0H hlastF (Prof.properPadded_last_notMem (P := PH)) hχ hw hMw
      hm SFp SFm SHp SHm stp stm hΔ⟩

end Final

end SkewRestorationClock.Probes
