/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateReturnChartSource.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Grid.UpperChartSource
import SkewRestorationClock.Grid.PrivateWindowsEnds
import SkewRestorationClock.Probes.WindowEndWords
import SkewRestorationClock.Grid.PrivateBandsFormulas
import SkewRestorationClock.Probes.PrivateReturnFinalBridge

/-!
# `lem:private-return` for a chart source with a nonribbon outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) for the mate of a chart source with a nonribbon outer and `w + 2 ≤ p`.

`chartSource_private_data`: the trial board, the gauge ratios and the data of the large intervals that the
conclusions of `lem:private-return` read, from the calibration inputs.

`privateReturnFinal_chart_source`: under the calibration inputs (`hIH`, a large component, the legal
mark `ωK` whose windows agree with the mate) there are a trial board `LT` and gauge ratios `R, R'`,
gridded through `t p`, with every conclusion of the lemma (`PrivateReturnFinal` over the large
components of the mate): the cuts of the free heads, the private bits of `K = ωK.E`, the formulas of the
principal blocks, the zero rows and columns of the private intervals, and the upper triangles of the
changes of the principal blocks between consecutive private windows.

The words of the private windows come from the covered intervals (the children of the calibration) and
from the first window (`WindowsAgree p ωK.E`): a free window is compared with window `0`
(`privateWindows_of_upper`).  No other input on the windows is used.

`privateReturnFinalW_chart_source_wp1`: at `w + 1 = p` (private interval empty) the cuts of the free heads and the
formulas of the principal blocks, from the same data and with no hypothesis on the outer.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries

/-- **The data of the large intervals of the mate of a chart source**: a trial board `LT` and gauge ratios
`R, R'` gridded through `t p`, with the cuts and window selections of the large components, the words of the
covered windows, the formulas of the principal blocks (`R` and `R'` relate the units of the mate to those of
`LT`), the local rows of the first head, and the strip bounds of the trial. -/
theorem chartSource_private_data {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hw1 : w + 1 ≤ p) :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (CT IT : Finset (Fin (Prof.span P₂ + 1))) (R R' : LambdaField⟦X⟧),
      1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      IsPaddedInverse (mulMat (Prof.span P₂) jtSeries) LT CT IT ∧
      (∀ j ≤ M, (¬ ∃ a' l, LargeComp P₂ p w a' l ∧ a' ≤ j ∧ j ≤ a' + l) →
        IsCut (Prof.properPaddedInverse P₂) (j * p) ∧
          IsCut (Prof.properPaddedInverse P₂) (j * p + (w + 1))) ∧
      (∀ a' l, LargeComp P₂ p w a' l → IsCut (Prof.properPaddedInverse P₂) (a' * p) ∧
        IsCut (Prof.properPaddedInverse P₂) (a' * p + (l * p + w + 1))) ∧
      (∀ i' < M, (∃ a' l', LargeComp P₂ p w a' l' ∧ a' ≤ i' ∧ i' < a' + l') →
        PrivateWindowWords P₂.cells ωK.E p w i') ∧
      (∀ a' l, LargeComp P₂ p w a' l → IsCut LT (a' * p) ∧ IsCut LT (a' * p + (l * p + w + 1))) ∧
      (∀ a' l, LargeComp P₂ p w a' l →
        ∀ hw : a' * p + (l * p + w + 1) ≤ Prof.span P₂ + 1,
        winSel (a' * p) (l * p + w) hw (Finset.univ.image (Prof.properCol P₂)) =
            winSel (a' * p) (l * p + w) hw CT ∧
          winSel (a' * p) (l * p + w) hw (Finset.univ.image (Prof.properRow P₂)) =
            winSel (a' * p) (l * p + w) hw IT) ∧
      constantCoeff (unitU (Prof.span P₂) LT jtSeries) ≠ 0 ∧
      unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries =
        R * unitU (Prof.span P₂) LT jtSeries ∧
      unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries =
        R' * unitU (Prof.span P₂) (antiT LT) jtSeries ∧
      (∀ a' l, LargeComp P₂ p w a' l →
        LocalRowsAgree (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (projOp (Prof.span P₂) LT jtSeries)
          (kOp (Prof.properPaddedInverse P₂)
            (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries))
          (kOp LT (unitU (Prof.span P₂) LT jtSeries) (unitU (Prof.span P₂) (antiT LT) jtSeries))
          (a' * p) w) ∧
      StripBounds (projOp (Prof.span P₂) LT jtSeries)
        (kOp LT (unitU (Prof.span P₂) LT jtSeries) (unitU (Prof.span P₂) (antiT LT) jtSeries))
        p w M ∧
      (∀ a' l, LargeComp P₂ p w a' l → a' + l ≤ M ∧ l ≤ t) ∧
      GriddedBelow p (t * p) R⁻¹ ∧ GriddedBelow p (t * p) R'⁻¹ := by
  classical
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w := (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  obtain ⟨hgrid, -⟩ := chart_source_children hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  obtain ⟨t, ht1, hmaxA, hmaxl, r', a, Dk, hlay, hchd, hchildren, hgP, hgM, -, -⟩ :=
    calibration_layout_nofree hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
  have hFC := freeHeadCuts_of_calibration hS hχ hch hper hwid hspD hgrid hωK hperK hwK hlay hchd
    hchildren hmaxl hgP hgM
  subst hwK
  have hωKp : ωK.period = (p : ℤ) := hperK
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := P₂)
  have h0H := Prof.properPadded_zero_notMem P₂
  have hlastH := Prof.properPadded_last_notMem P₂
  -- the trial board
  have hA := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  obtain ⟨lT, lT', -, hlT, hlT', sT, sT', -⟩ := lem_strip hωK hωKp hp2 hA hR hTs hspR
    (by omega) hRrow
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hωK
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hωK hph
  lift s0 to ℕ using hs0
  lift t0 to ℕ using ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases (MarkedInner.isLegal_rotate hωK)
  obtain ⟨⟨hs1, -, ht1', -⟩, -⟩ := MarkedInner.HasPhases.facts (MarkedInner.isLegal_rotate hωK) hph'
  lift s1 to ℕ using hs1
  lift t1 to ℕ using ht1'
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hUT, hUT', hUe, hUe', hcutT, hselT, hSB, -, -, -, -, -⟩ :=
    trialBoardTurned_of_mate P₂ hωK hperK hp2 hph hph' hlay hspP₂
      (fun i hi => (hchd i hi).1) hR hspR (by omega) hRrow hlT hlT' sT sT'
  have hBT0 : constantCoeff (diagU (ωK.compose (trialOuter r' M a Dk))) = 1 := constantCoeff_diagU _
  have hRrel : unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries =
      ratioP P₂ (ωK.compose (trialOuter r' M a Dk)) * unitU (Prof.span P₂) LT jtSeries := by
    unfold ratioP
    rw [hUe, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hBT0]; exact one_ne_zero), mul_one]
  have hRrel' : unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries =
      ratioM P₂ (ωK.compose (trialOuter r' M a Dk)) * unitU (Prof.span P₂) (antiT LT) jtSeries := by
    unfold ratioM
    rw [hUe', mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← hUe']; exact hUT'), mul_one]
  have hP0 := ratio_p_const P₂ (BT := ωK.compose (trialOuter r' M a Dk))
  have hM0 := ratio_m_const P₂ (ωK.compose (trialOuter r' M a Dk))
  have hc0 : constantCoeff (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ≠ 0 := by
    unfold ratioP; rw [hP0]; exact one_ne_zero
  have hc0' : constantCoeff (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) ≠ 0 := by
    unfold ratioM; rw [hM0]; exact one_ne_zero
  have hR1 : AgreeBelow p (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one]
      unfold ratioP; exact hP0
    · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
      rw [hgP k (by nlinarith [Nat.mul_le_mul_right p ht1]) hnd, coeff_one, if_neg (by omega)]
  have hR1' : AgreeBelow p (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one]
      unfold ratioM; exact hM0
    · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
      rw [hgM k (by nlinarith [Nat.mul_le_mul_right p ht1]) hnd, coeff_one, if_neg (by omega)]
  -- the large components against the children
  have hint : ∀ a' l, LargeComp P₂ p ωK.width a' l →
      IsCut (Prof.properPaddedInverse P₂) (a' * p) ∧
        IsCut (Prof.properPaddedInverse P₂) (a' * p + (l * p + ωK.width + 1)) :=
    hcutH_of_largeComp P₂ p ωK.width
  have hcutL : ∀ a' l, LargeComp P₂ p ωK.width a' l →
      IsCut LT (a' * p) ∧ IsCut LT (a' * p + (l * p + ωK.width + 1)) := by
    intro a' l hl
    obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a' l hl
    rw [← hai, ← hsp]
    exact hcutT i0 hi0
  have hselL : ∀ a' l, LargeComp P₂ p ωK.width a' l →
      ∀ hw : a' * p + (l * p + ωK.width + 1) ≤ Prof.span P₂ + 1,
      winSel (a' * p) (l * p + ωK.width) hw (Finset.univ.image (Prof.properCol P₂)) =
          winSel (a' * p) (l * p + ωK.width) hw CT ∧
        winSel (a' * p) (l * p + ωK.width) hw (Finset.univ.image (Prof.properRow P₂)) =
          winSel (a' * p) (l * p + ωK.width) hw IT := by
    intro a' l hl hw
    obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a' l hl
    subst hai; subst hsp
    exact hselT i0 hi0 hw
  have hfree : ∀ j ≤ M, (¬ ∃ a' l, LargeComp P₂ p ωK.width a' l ∧ a' ≤ j ∧ j ≤ a' + l) →
      IsCut (Prof.properPaddedInverse P₂) (j * p) ∧
        IsCut (Prof.properPaddedInverse P₂) (j * p + (ωK.width + 1)) :=
    fun j hj hn => hFC j hj hn
  -- the words of the windows
  have hmate : ∀ i, i < r' → ∀ j, j ≤ span (Dk i) * p + ωK.width →
      wordX P₂.cells (a i * p + j) = wordX (ωK.compose (Dk i)) j ∧
        wordY P₂.cells (a i * p + j) = wordY (ωK.compose (Dk i)) j :=
    fun i hi j hj => (hchd i hi).1 j hj
  have hcov : ∀ i' < M, (∃ a' l', LargeComp P₂ p ωK.width a' l' ∧ a' ≤ i' ∧ i' < a' + l') →
      PrivateWindowWords P₂.cells ωK.E p ωK.width i' := by
    rintro i' hi' ⟨a', l', hl', h1, h2⟩ r'' hr1 hr2
    obtain ⟨i, hi, hai, hsp⟩ := hchildren a' l' hl'
    subst hai; subst hsp
    have hq : i' - a i < span (Dk i) := by omega
    have hjle : (i' - a i) * p + r'' ≤ span (Dk i) * p + ωK.width := by
      have h3 : (i' - a i + 1) * p ≤ span (Dk i) * p := Nat.mul_le_mul_right p (by omega)
      have e : (i' - a i + 1) * p = (i' - a i) * p + p := by ring
      omega
    obtain ⟨m1, m2⟩ := hmate i hi _ hjle
    obtain ⟨c1, c2⟩ := privateWindowWords_compose hωK hperK hp2 hph (hlay.conn i hi) hq r'' hr1 hr2
    have e : i' * p + r'' = a i * p + ((i' - a i) * p + r'') := by
      have h4 : i' = a i + (i' - a i) := by omega
      conv_lhs => rw [h4]
      ring
    rw [e]
    exact ⟨m1.trans c1, m2.trans c2⟩
  -- rows of the first head
  have hUH : constantCoeff (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hrows : ∀ a' l, LargeComp P₂ p ωK.width a' l →
      LocalRowsAgree (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (projOp (Prof.span P₂) LT jtSeries)
        (kOp (Prof.properPaddedInverse P₂)
          (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (unitU (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries))
        (kOp LT (unitU (Prof.span P₂) LT jtSeries) (unitU (Prof.span P₂) (antiT LT) jtSeries))
        (a' * p) ωK.width := by
    intro a' l hl
    have hlt := hl.lt_M hp0 hspP₂
    have hpos := hl.pos
    exact localRowsAgree_of_formulas (m := Prof.span P₂) (M := M) hspP₂ hp0.ne'
      (width_lt_of_legal hωK hperK)
      (fun a'' l'' hl'' hw'' => private_return_projection hH hT hw'' (hint a'' l'' hl'').1
        (hint a'' l'' hl'').2 (hcutL a'' l'' hl'').1 (hcutL a'' l'' hl'').2
        (hselL a'' l'' hl'' hw'').1 (hselL a'' l'' hl'' hw'').2 hRrel)
      (fun a'' l'' hl'' hw'' => private_return_kernel hH hT hw'' (hint a'' l'' hl'').1
        (hint a'' l'' hl'').2 (hcutL a'' l'' hl'').1 (hcutL a'' l'' hl'').2
        (hselL a'' l'' hl'' hw'').1 (hselL a'' l'' hl'' hw'').2 hUH hUT hRrel hRrel')
      hSB hl (by omega)
      (by have : (a' + l + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
          have e : (a' + l + 1) * p = a' * p + l * p + p := by ring
          omega)
      hR1 hR1'
  have hlarge' : ∀ a' l, LargeComp P₂ p ωK.width a' l → a' + l ≤ M ∧ l ≤ t := by
    intro a' l hl
    exact ⟨by have := hl.lt_M hp0 hspP₂; omega, hmaxl a' l hl⟩
  exact ⟨t, LT, CT, IT, ratioP P₂ (ωK.compose (trialOuter r' M a Dk)),
    ratioM P₂ (ωK.compose (trialOuter r' M a Dk)), ht1, hmaxl, hgP, hgM, hT, hfree, hint, hcov, hcutL,
    hselL, hUT, hRrel, hRrel', hrows, hSB, hlarge',
    (hgP.inv hp0.ne' hc0).mono (by omega), (hgM.inv hp0.ne' hc0').mono (by omega)⟩

theorem privateReturnFinal_chart_source {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hw2 : w + 2 ≤ p)
    (hD : ¬ IsRibbon χ.D) :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinal P₂ ωK.E LT R R' p w M (LargeComp P₂ p w) := by
  classical
  have hup := upper_chart_source hS hχ hch hper hwid hspD hw2 hD hlarge hIH hωK hperK hKspan hKwin
  obtain ⟨t, LT, CT, IT, R, R', ht1, hmaxl, hgP, hgM, hT, hfree, hint, hcov, hcutL, hselL, hUT,
    hRrel, hRrel', hrows, hSB, hlarge', hgR, hgR'⟩ :=
    chartSource_private_data hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin (by omega)
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w := (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hwK : ωK.width = w := by
    have hspE : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hKspan, hperK] at hspE
    exact_mod_cast (by omega : (ωK.width : ℤ) = w)
  have hspHc : span P₂.cells = M * p + w := by rw [Prof.span_cells]; exact hspP₂
  have hMp1 : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have hKp : p ≤ span ωK.E := by rw [hKspan]; omega
  have hHp : p ≤ span P₂.cells := by rw [hspHc]; omega
  obtain ⟨wf, wl⟩ := endWords_of_windowsAgree hωK.1.1 P₂.isConnectedSkew_cells hp0 hKp hHp hKwin
  have h0 : PrivateWindowWords P₂.cells ωK.E p w 0 := by
    intro r'' hr1 hr2
    have := wf r'' (by omega) hr2
    rw [zero_mul, zero_add]
    exact ⟨this.1.symm, this.2.symm⟩
  have hkey := privateWindows_of_upper P₂ ωK.E hw2 (by omega) hspP₂ hup.1 (LargeComp P₂ p w)
    hfree hint hcov (fun ⟨a, l, hl, h1, _⟩ => by have := hl.pos; omega) h0
  exact ⟨t, LT, R, R', ht1, hmaxl, hgP, hgM,
    lemPrivateReturn_final_of_upper P₂ ωK.E hw2 (by omega) hspP₂ hup (LargeComp P₂ p w)
      hfree hint hcov (fun i hi _ _ => hkey i hi) hT hcutL hselL hUT hRrel hRrel' hrows hSB hlarge'
      hgR hgR'⟩

/-- **`lem:private-return` at `w + 1 = p`** (the private interval is empty): the cuts of the free heads and the
formulas of the principal blocks, for the mate of any chart source, from the calibration inputs. -/
theorem privateReturnFinalW_chart_source_wp1 {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hw1 : w + 1 = p) :
    ∃ (t : ℕ) (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinalW P₂ ωK.E LT R R' p w M (LargeComp P₂ p w) := by
  obtain ⟨t, LT, CT, IT, R, R', ht1, hmaxl, hgP, hgM, hT, hfree, hint, hcov, hcutL, hselL, hUT,
    hRrel, hRrel', hrows, hSB, hlarge', hgR, hgR'⟩ :=
    chartSource_private_data hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin (by omega)
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := P₂)
  have h0H := Prof.properPadded_zero_notMem P₂
  have hUH : constantCoeff (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  exact ⟨t, LT, R, R', ht1, hmaxl, hgP, hgM,
    privateReturnFinalW_of_wp1 hw1 (fun i hi hn => hfree i hi hn)
      (lem_private_return hH hT hint hcutL hselL hUH hUT hRrel hRrel' hrows)⟩

end SkewRestorationClock.Grid
