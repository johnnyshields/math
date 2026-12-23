/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/PrivateReturnFinal4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.PrivateReturnFinal
import SkewRestorationClock.Probes.LayoutReading

/-!
# `lem:private-return` from the layout of each reading (no `MateStrip`)

`ReadingLayout` collects, for one reading of the mate, the data from which `Operators.readingBlocks_of_layout`
builds the reading blocks window by window: the rows of the private windows, the rows above `p`, the cuts at
the starts of the windows not inside a large interval, the whole large intervals with their trial data
(`CoveredPack`), and the edge identity at the pairs whose second window is the window after a large interval
(`hbdry`, a named input).  `blockChange_of_layout` and `lemPrivateReturn_final_layoutdata` are
`blockChange_of_strip` and `lemPrivateReturn_final` with the strip restrictions of the mate replaced by the
layouts of its two readings.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries
  Matrix

/-- **The layout data of one reading of the mate.** -/
structure ReadingLayout {K : Type*} [Field K] {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (n : K⟦X⟧) (p w Mw : ℕ) (large : ℕ → ℕ → Prop) : Prop where
  hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j
  hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0
  hn : constantCoeff n ≠ 0
  hcut : ∀ j, j + 1 ≤ Mw → (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j
  hpack : ∀ a l, large a l → CoveredPack P n p a l w
  hbdry : ∀ v, v < p - (w + 1) → ∀ a l, large a l → ∀ i0, a ≤ i0 → i0 + 1 = a + l → i0 + 2 ≤ Mw →
    EdgeBlockEq P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1))
  hPP : P * P = P

section Bits

variable {n : ℕ}

/-- **`PrivateBitsFromK` for the mate from the vanishing upper triangle** of the change of its principal
blocks. -/
theorem privateBits_of_upper (PH : Profile n) (K : Diagram)
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    (hup : ∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0)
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

section Chain

variable {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {CF IF CH IH : Finset (Fin (m + 1))}

theorem blockChange_of_layout
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {p w Mw : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : m = Mw * p + w)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp m LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp m (antiT LF) jtSeries) nFm p w Mw)
    (large large' : ℕ → ℕ → Prop)
    (Lp : ReadingLayout (projOp m LH jtSeries) nHp p w Mw large)
    (Lm : ReadingLayout (projOp m (antiT LH) jtSeries) nHm p w Mw large')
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
  have hpm : p ≤ m := by
    have : 2 * p ≤ Mw * p := Nat.mul_le_mul_right p hMw
    omega
  have rbL : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
      {n : LambdaField⟦X⟧} {lg : ℕ → ℕ → Prop},
      IsPaddedInverse (mulMat m jtSeries) L C I → 0 ∉ C → Fin.last m ∉ I →
      ReadingLayout (projOp m L jtSeries) n p w Mw lg → ∀ v, 1 ≤ v → v < p - w - 2 + 1 →
        ∀ i < Mw - 1,
          ReadingBlocks (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) p (p - w - 2 + 1)
            ((w + 1) + i * p) := by
    intro L C I n lg hL h0 hl Lr v hv1 hvl i hi
    obtain ⟨D, hD⟩ := exists_variation m v hv1 (by omega)
    have hD' : IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ 0 * (X : LambdaField⟦X⟧) ^ v) := by
      simpa using hD
    have hmot : matD D (projOp m L jtSeries) =
        motionExpr (projOp m L jtSeries) ((X : LambdaField⟦X⟧) ^ v) 0 :=
      motion_of_board hL h0 hl hD'
    have := readingBlocks_of_layout (projOp m L jtSeries) n (v := v) (i0 := i) lg hp hw1 (by omega)
      (by have : Mw * p ≤ m := by omega
          exact this) Lr.hrows Lr.hrowsp Lr.hn Lr.hcut Lr.hpack
      (fun a l hl' h1 h2 => Lr.hbdry v (by omega) a l hl' i h1 h2 (by omega)) ⟨D, hmot⟩ hv1
      (by omega)
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  have rb0L : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {n : LambdaField⟦X⟧}
      {lg : ℕ → ℕ → Prop},
      ReadingLayout (projOp m L jtSeries) n p w Mw lg → ∀ i < Mw - 1,
        ReadingBlocks0 (projOp m L jtSeries) p (p - w - 2 + 1) ((w + 1) + i * p) := by
    intro L n lg Lr i hi
    have := readingBlocks0_of_layout (projOp m L jtSeries) n (i0 := i) lg hp hw1 (by omega) (by omega)
      (by have : Mw * p ≤ m := by omega
          exact this) Lr.hPP Lr.hrows Lr.hrowsp Lr.hn Lr.hcut Lr.hpack
      (fun a l hl' h1 h2 => by
        have := Lr.hbdry 0 (by omega) a l hl' i h1 h2 (by omega)
        exact this)
    rwa [e1, show i * p + (w + 1) = (w + 1) + i * p by ring] at this
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  exact mate_blocks_upper_stationary_C hF hH h0F h0H hlastF hlastH hχ (s := p)
    (ℓ := p - w - 2 + 1) (a := w + 1) (M := Mw - 1) hp (by omega)
    (fun v hv hvl i hi => rb hF h0F hlastF SFp v hv hvl i hi)
    (fun v hv hvl i hi => rb hF' h0F' hlF' SFm v hv hvl i hi)
    (fun v hv hvl i hi => rbL hH h0H hlastH Lp v hv hvl i hi)
    (fun v hv hvl i hi => rbL hH' h0H' hlH' Lm v hv hvl i hi)
    (fun i hi => rb0 SFp i hi) (fun i hi => rb0 SFm i hi)
    (fun i hi => rb0L Lp i hi) (fun i hi => rb0L Lm i hi) stp stm hΔ


end Chain

section Final

variable {n : ℕ}

/-- **`lem:private-return` with the upper triangles as the input** (the conclusion of the chain). -/
theorem lemPrivateReturn_final_of_upper (PH : Profile n) (K : Diagram)
    {p w Mw t : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    (hup : (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0) ∧
    (∀ i < Mw - 1, ∀ x y : Fin (p - w - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((w + 1) + (i + 1) * p) ((w + 1) + (i + 1) * p) (p - w - 2 + 1) -
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((w + 1) + i * p) ((w + 1) + i * p) (p - w - 2 + 1)) x y = 0))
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
    privateBits_of_upper PH K hw hMw hm hup.1 large hfree hint hcov hstart,
    hform,
    privateRowsColumnsZero_of_strip hm hp0 hform hS hint hfree hlarge hgR hgR',
    hup⟩


/-- **`lem:private-return` from the layouts of the two readings of the mate** (no `MateStrip`). -/
theorem lemPrivateReturn_final_layoutdata (PH : Profile n) (K : Diagram)
    {LF : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {CF IF : Finset (Fin (Prof.span PH + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LF CF IF)
    (h0F : 0 ∉ CF) (hlastF : Fin.last (Prof.span PH) ∉ IF)
    (hχ : coeff (Prof.span PH) (valueV (Prof.span PH) LF jtSeries) =
      coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries))
    {p w Mw t : ℕ} (hw : w + 2 ≤ p) (hMw : 2 ≤ Mw) (hm : Prof.span PH = Mw * p + w)
    (large : ℕ → ℕ → Prop)
    {nFp nFm nHp nHm : LambdaField⟦X⟧}
    (SFp : StripHyp (projOp (Prof.span PH) LF jtSeries) nFp p w Mw)
    (SFm : StripHyp (projOp (Prof.span PH) (antiT LF) jtSeries) nFm p w Mw)
    (large' : ℕ → ℕ → Prop)
    (Lp : ReadingLayout (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) nHp p w Mw
      large)
    (Lm : ReadingLayout (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) nHm
      p w Mw large')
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
  have hlastH := Prof.properPadded_last_notMem (P := PH)
  exact lemPrivateReturn_final_of_upper PH K hw hMw hm
    (blockChange_of_layout hF hH h0F h0H hlastF hlastH hχ hw hMw hm SFp SFm large large' Lp Lm
      stp stm hΔ)
    large hfree hint hcov hstart hT hcutT hsel hUT hR hR' hrows hS hlarge hgR hgR'

end Final

end SkewRestorationClock.Probes
