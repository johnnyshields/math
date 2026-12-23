/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateReturnPaired.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.WinCutsCalibrated
import SkewRestorationClock.Grid.CoveredColsLow
import SkewRestorationClock.Probes.PairedLayout
import SkewRestorationClock.Probes.CompositeData
import SkewRestorationClock.Probes.MateEndBlocksNonribbon
import SkewRestorationClock.Grid.CoframeFinal

/-!
# The layouts of the two readings of the mate, and the upper triangles, from the calibration

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof).

Given the trial layout and the calibration of `calibration_layout_nofree`, `readingLayoutsP_of_calibration`
produces the `ReadingLayoutP` of the plain and of the turned reading of the proper board of a Schur mate
of a chart source: the rows of every private window vanish past their band (inside a large interval from
`CoveredBlock.rows` of the interval, outside from the cuts of the free heads), the rows above `p`, the unit
`N = M_{1/W}`, the compensated columns of every window before its start (inside an interval from the
block formula of `𝒦` with the gauge gridded below the length of the interval, outside from the cuts), and
idempotence.  No identity at the boundary between a large interval and the next window is needed
(`ReadingLayout.hbdry`), and the intervals need only be gridded through their own length.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries MvPolynomial

/-- The reflection of a large component of a profile of span `M p + w`. -/
theorem largeComp_rotate' {n p w M a l : ℕ} {P : Profile n} (hsp : Prof.span P = M * p + w)
    (h : LargeComp P p w a l) : a + l ≤ M ∧ LargeComp P.rotate p w (M - a - l) l := by
  have hr : LargeComp P.rotate.rotate p w a l := by rw [Profile.rotate_rotate]; exact h
  exact largeComp_rotate (P₂ := P.rotate) (M := M) (by rw [Domino.span_rotate_eq]; exact hsp) hr

theorem readingLayoutsP_of_calibration {r p w M t r' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hgrid : LargeOnGrid P₂ p w) {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hwK : ωK.width = w) {a : ℕ → ℕ} {Dk : ℕ → Diagram} (hlay : TrialLayout r' M a Dk)
    (hchd : ∀ i, i < r' → ChildData P₂ ωK p (Dk i) (a i))
    (hchildren : ∀ a' l, LargeComp P₂ p w a' l → ∃ i, i < r' ∧ a i = a' ∧ span (Dk i) = l)
    (hmaxl : ∀ a' l, LargeComp P₂ p w a' l → l ≤ t)
    (hgP : GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))))
    (hgM : GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))) :
    ReadingLayoutP (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (compN (Prof.properPaddedInverse P₂)) p w M ∧
      ReadingLayoutP (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
        (compN (Prof.properPaddedInverse P₂)) p w M := by
  classical
  subst hwK
  have hω : χ.ω.IsLegal := hχ.2.2.2
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + ωK.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + ωK.width :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hm0 : 0 < Prof.span P₂ := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hωKp : ωK.period = (p : ℤ) := hperK
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ', hsrc⟩ :=
    source_start_facts hS hχ hch hper hwid hspD (Prof.span P₂) (hspP₁.trans hspP₂.symm) rfl hm0
  obtain ⟨⟨eH, heH⟩, ⟨eH', heH'⟩⟩ := exists_sorted_pairings P₂
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := P₂)
  have h0H := Prof.properPadded_zero_notMem P₂
  have hlastH := Prof.properPadded_last_notMem P₂
  have hlayP : LargeExtremes (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (LargeComp P₂ p ωK.width) p ωK.width := by
    intro a₀ b₀ hne hreach
    have hab : (a₀ : ℕ) < b₀ := by omega
    obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_ne_zero P₂ a₀ b₀ hab hne
    obtain ⟨a1, l1, rfl, rfl⟩ := hgrid A B hAB (by omega)
    exact ⟨a1, l1, ⟨a1 * p, (a1 + l1) * p + ωK.width, hAB, by omega, rfl, rfl⟩, h1, h2⟩
  have hlayM : LargeExtremes
      (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (compLarge P₂.rotate p ωK.width) p ωK.width :=
    largeExtremes_projOp_antiT_of_onGrid P₂ hp0 hspP₂ hgrid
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
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts (MarkedInner.isLegal_rotate hωK) hph'
  lift s1 to ℕ using hs1
  lift t1 to ℕ using ht1
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hUT, hUT', hUe, hUe', hcutT, hselT, -, hRw, hPer, hKc, hRwT,
    hPerT⟩ := trialBoardTurned_of_mate P₂ hωK hperK hp2 hph hph' hlay hspP₂
      (fun i hi => (hchd i hi).1) hR hspR (by omega) hRrow hlT hlT' sT sT'
  -- the gauge ratios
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
  have hgPl : ∀ l, l ≤ t → GriddedBelow p (l * p) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) :=
    fun l hl => hgP.mono (by nlinarith [Nat.mul_le_mul_right p hl])
  have hgPi : ∀ l, l ≤ t → GriddedBelow p (l * p)
      (ratioP P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹ := fun l hl =>
    ((hgP.inv hp0.ne' (by unfold ratioP; rw [hP0]; exact one_ne_zero))).mono (by nlinarith [Nat.mul_le_mul_right p hl])
  have hgMl : ∀ l, l ≤ t → GriddedBelow p (l * p) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) :=
    fun l hl => hgM.mono (by nlinarith [Nat.mul_le_mul_right p hl])
  have hgMi : ∀ l, l ≤ t → GriddedBelow p (l * p)
      (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹ := fun l hl =>
    ((hgM.inv hp0.ne' (by unfold ratioM; rw [hM0]; exact one_ne_zero))).mono (by nlinarith [Nat.mul_le_mul_right p hl])
  -- the forward block of an interval, and the turned one
  have fwdBlock : ∀ a0 l, LargeComp P₂ p ωK.width a0 l →
      CoveredBlock (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (projOp (Prof.span P₂) LT jtSeries)
        (ratioP P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹
        (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) p a0 l ωK.width M := by
    intro a0 l hl
    obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a0 l hl
    have hl' : LargeComp P₂ p ωK.width (a i0) (span (Dk i0)) := by rw [hai, hsp]; exact hl
    have hc := hcutT i0 hi0
    have hlt := hl.lt_M hp0 hspP₂
    have hcb := coveredBlock_of_trial hH hT h0H h0T hlastH hlastT hp0 (by omega) hspP₂
      (by rw [hai, hsp]; omega)
      (hcutH_of_largeComp P₂ p ωK.width _ _ hl').1 (hcutH_of_largeComp P₂ p ωK.width _ _ hl').2
      hc.1 hc.2 (fun hw => hselT i0 hi0 hw) hRrel hP0 (hgPl _ (hmaxl _ _ hl'))
      (hgPi _ (hmaxl _ _ hl')) hRw hPer
    rw [hai, hsp] at hcb
    exact hcb
  have turnBlock : ∀ a' l, LargeComp P₂.rotate p ωK.width a' l →
      ∃ a0, LargeComp P₂ p ωK.width a0 l ∧ a0 + l + a' = M ∧
      CoveredBlock (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
        (projOp (Prof.span P₂) (antiT LT) jtSeries)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk)))⁻¹
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) p a' l ωK.width M := by
    intro a' l hl
    obtain ⟨hle, hlf⟩ := largeComp_rotate hspP₂ hl
    obtain ⟨i0, hi0, hai, hsp⟩ := hchildren _ _ hlf
    have hpos := hlf.pos
    have hltM := hlf.lt_M hp0 hspP₂
    have hl' : LargeComp P₂ p ωK.width (a i0) (span (Dk i0)) := by rw [hai, hsp]; exact hlf
    have hc := hcutT i0 hi0
    have hrefl : a i0 + span (Dk i0) + a' = M := by rw [hai, hsp]; omega
    refine ⟨M - a' - l, hlf, by omega, ?_⟩
    have hcb := coveredBlock_turned_of_trial hH hT h0H h0T hlastH hlastT hp0 (by omega) hspP₂ hrefl
      (by rw [hsp]; omega)
      (hcutH_of_largeComp P₂ p ωK.width _ _ hl').1 (hcutH_of_largeComp P₂ p ωK.width _ _ hl').2
      hc.1 hc.2 (fun hw => hselT i0 hi0 hw) hRrel' hM0 (hgMl _ (hmaxl _ _ hl'))
      (hgMi _ (hmaxl _ _ hl')) hRwT hPerT
    rw [hsp] at hcb
    exact hcb

  have hFC := freeHeadCuts_of_calibration hS hχ hch hper hwid hspD hgrid hωK hperK rfl hlay hchd
    hchildren hmaxl hgP hgM
  have hWF := fun j hj hn => winCut_forward_of_cuts hFC (j := j) hj hn
  have hWT := fun j hj hn => winCut_turned_of_cuts hp0 hwp hspP₂ hFC (j := j) hj hn
  -- the cuts at the starts and at the ends of the heads
  have startCut : ∀ i, i ≤ M → (∀ a1 l1, LargeComp P₂ p ωK.width a1 l1 → ¬ (a1 < i ∧ i ≤ a1 + l1)) →
      IsCut (Prof.properPaddedInverse P₂) (i * p) := by
    intro i hi hn
    by_cases hc : ∃ a1 l1, LargeComp P₂ p ωK.width a1 l1 ∧ a1 ≤ i ∧ i ≤ a1 + l1
    · obtain ⟨a1, l1, hl1, h1, h2⟩ := hc
      have : a1 = i := by
        by_contra hne
        exact hn a1 l1 hl1 ⟨by omega, h2⟩
      rw [← this]
      exact (hcutH_of_largeComp P₂ p ωK.width a1 l1 hl1).1
    · exact (hFC i hi hc).1
  have endCut : ∀ i, i ≤ M → (∀ a1 l1, LargeComp P₂ p ωK.width a1 l1 → ¬ (a1 ≤ i ∧ i < a1 + l1)) →
      IsCut (Prof.properPaddedInverse P₂) (i * p + (ωK.width + 1)) := by
    intro i hi hn
    by_cases hc : ∃ a1 l1, LargeComp P₂ p ωK.width a1 l1 ∧ a1 ≤ i ∧ i ≤ a1 + l1
    · obtain ⟨a1, l1, hl1, h1, h2⟩ := hc
      have hie : i = a1 + l1 := by
        by_contra hne
        exact hn a1 l1 hl1 ⟨h1, by omega⟩
      have hcut := (hcutH_of_largeComp P₂ p ωK.width a1 l1 hl1).2
      have e : a1 * p + (l1 * p + ωK.width + 1) = i * p + (ωK.width + 1) := by
        rw [hie, Nat.add_mul]; ring
      rwa [e] at hcut
    · exact (hFC i hi hc).2
  have hn0 : constantCoeff (compN (Prof.properPaddedInverse P₂)) ≠ 0 :=
    constantCoeff_compN_ne_zero hH h0H hlastH
  -- the turned cut at `(j + 1) p` and at `p`
  have turnedCut : ∀ j, j + 1 ≤ M →
      (∀ a1 l1, LargeComp P₂ p ωK.width a1 l1 → ¬ (a1 ≤ M - 1 - j ∧ M - 1 - j < a1 + l1)) →
      IsCut (antiT (Prof.properPaddedInverse P₂)) ((j + 1) * p) := by
    intro j hj hn
    have hd : (j + 1) * p ≤ Prof.span P₂ + 1 := by
      have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
      omega
    have e : Prof.span P₂ + 1 - (j + 1) * p = (M - 1 - j) * p + (ωK.width + 1) := by
      have : (j + 1 + (M - 1 - j)) * p = (j + 1) * p + (M - 1 - j) * p := by ring
      rw [show j + 1 + (M - 1 - j) = M by omega] at this
      omega
    exact isCut_antiT_of (Prof.properPaddedInverse P₂) hd (by rw [e]; exact endCut (M - 1 - j) (by omega) hn)
  -- the rows of the windows
  have rowsF : ∀ j, j + 1 ≤ M → RowsOK (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      p ωK.width j := by
    intro j hj i' k hi' hk
    by_cases hin : ∃ a0 l, LargeComp P₂ p ωK.width a0 l ∧ a0 ≤ j ∧ j < a0 + l
    · obtain ⟨a0, l, hl, h1, h2⟩ := hin
      have hC := fwdBlock a0 l hl
      obtain ⟨c, rfl⟩ : ∃ c, j = a0 + c := ⟨j - a0, by omega⟩
      have hq : (c * p + (ωK.width + 1 + i')) / p = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
      have hnd : ¬ p ∣ c * p + (ωK.width + 1 + i') := by
        intro h
        have h' : p ∣ ωK.width + 1 + i' := (Nat.dvd_add_right (dvd_mul_left p c)).1 h
        have := Nat.le_of_dvd (by omega) h'
        omega
      have hcl : (c + 1) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
      have e2 : (c + 1) * p = c * p + p := by ring
      have e3 : (a0 + c) * p = a0 * p + c * p := by ring
      have := hC.rows (t' := c * p + (ωK.width + 1 + i')) hnd (by omega) (k := k)
        (by rw [hq]; have h5 : (a0 + c + 1) * p = a0 * p + (c + 1) * p := by ring
            omega)
      rwa [show a0 * p + (c * p + (ωK.width + 1 + i')) = (a0 + c) * p + (ωK.width + 1) + i' by
        rw [e3]; ring] at this
    · have hcut := startCut (j + 1) hj (fun a1 l1 hl1 h => hin ⟨a1, l1, hl1, by omega, by omega⟩)
      have hjp : (j + 1) * p = j * p + p := by ring
      exact ext_cut_proj _ jtSeries hcut _ _ (by omega) hk
  have rowsT : ∀ j, j + 1 ≤ M →
      RowsOK (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p ωK.width j := by
    intro j hj i' k hi' hk
    by_cases hin : ∃ a' l, LargeComp P₂.rotate p ωK.width a' l ∧ a' ≤ j ∧ j < a' + l
    · obtain ⟨a', l, hl, h1, h2⟩ := hin
      obtain ⟨a0, hlf, hsum, hC⟩ := turnBlock a' l hl
      obtain ⟨c, rfl⟩ : ∃ c, j = a' + c := ⟨j - a', by omega⟩
      have hq : (c * p + (ωK.width + 1 + i')) / p = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), zero_add]
      have hnd : ¬ p ∣ c * p + (ωK.width + 1 + i') := by
        intro h
        have h' : p ∣ ωK.width + 1 + i' := (Nat.dvd_add_right (dvd_mul_left p c)).1 h
        have := Nat.le_of_dvd (by omega) h'
        omega
      have hcl : (c + 1) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
      have e2 : (c + 1) * p = c * p + p := by ring
      have e3 : (a' + c) * p = a' * p + c * p := by ring
      have := hC.rows (t' := c * p + (ωK.width + 1 + i')) hnd (by omega) (k := k)
        (by rw [hq]; have h5 : (a' + c + 1) * p = a' * p + (c + 1) * p := by ring
            omega)
      rwa [show a' * p + (c * p + (ωK.width + 1 + i')) = (a' + c) * p + (ωK.width + 1) + i' by
        rw [e3]; ring] at this
    · have hcut := turnedCut j hj (fun a1 l1 hl1 h => by
        obtain ⟨hle, hrot⟩ := largeComp_rotate' hspP₂ hl1
        exact hin ⟨M - a1 - l1, l1, hrot, by omega, by omega⟩)
      have hjp : (j + 1) * p = j * p + p := by ring
      exact ext_cut_proj _ jtSeries hcut _ _ (by omega) hk
  -- the columns of the windows
  have colsF : ∀ j, j + 1 ≤ M →
      ColsOK (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (compN (Prof.properPaddedInverse P₂)) p ωK.width j := by
    intro j hj
    by_cases hin : ∃ a0 l, LargeComp P₂ p ωK.width a0 l ∧ a0 ≤ j ∧ j < a0 + l
    · obtain ⟨a0, l, hl, h1, h2⟩ := hin
      obtain ⟨i0, hi0, hai, hsp⟩ := hchildren a0 l hl
      have hl' : LargeComp P₂ p ωK.width (a i0) (span (Dk i0)) := by rw [hai, hsp]; exact hl
      have hc := hcutT i0 hi0
      have hlt := hl.lt_M hp0 hspP₂
      have key := colsOK_covered_of_trial hH hT h0H h0T hlastH hlastT hp0 (by omega) hspP₂
        (a := a i0) (l := span (Dk i0)) (by rw [hai, hsp]; omega)
        (hcutH_of_largeComp P₂ p ωK.width _ _ hl').1 (hcutH_of_largeComp P₂ p ωK.width _ _ hl').2
        hc.1 hc.2 (fun hw => hselT i0 hi0 hw) hRrel hRrel' (hgMi _ (hmaxl _ _ hl')) hKc
      rw [hai, hsp] at key
      exact key j h1 h2
    · exact colsOK_of_cut _ _ (hWF j hj (fun a1 l1 hl1 h => hin ⟨a1, l1, hl1, h.1, h.2⟩))
  have colsT : ∀ j, j + 1 ≤ M →
      ColsOK (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
        (compN (Prof.properPaddedInverse P₂)) p ωK.width j := by
    intro j hj
    rw [← compN_antiT (Prof.properPaddedInverse P₂)]
    by_cases hin : ∃ a' l, LargeComp P₂.rotate p ωK.width a' l ∧ a' ≤ j ∧ j < a' + l
    · obtain ⟨a', l, hl, h1, h2⟩ := hin
      obtain ⟨hle, hlf⟩ := largeComp_rotate hspP₂ hl
      obtain ⟨i0, hi0, hai, hsp⟩ := hchildren _ _ hlf
      have hpos := hlf.pos
      have hltM := hlf.lt_M hp0 hspP₂
      have hl'' : LargeComp P₂ p ωK.width (a i0) (span (Dk i0)) := by rw [hai, hsp]; exact hlf
      have hc := hcutT i0 hi0
      have hrefl : a i0 + span (Dk i0) + a' = M := by rw [hai, hsp]; omega
      -- the turned private-column bound of the trial
      have hKt : StripColsPriv (kOp (antiT LT) (unitU (Prof.span P₂) (antiT LT) jtSeries)
          (unitU (Prof.span P₂) (antiT (antiT LT)) jtSeries)) p ωK.width M := by
        have hJ : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
        have hT' := (board_antiT hT h0T hlastT)
        have hU1 : constantCoeff (unitU (Prof.span P₂) (antiT LT) jtSeries) ≠ 0 := hUT'
        have hU2 : constantCoeff (unitU (Prof.span P₂) (antiT (antiT LT)) jtSeries) ≠ 0 := by
          rw [antiT_antiT]
          rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]; exact one_ne_zero
        have e := projOpOf_mul_inv_wOf (antiT LT) hJ hU1 hU2
        have h := colsPriv_of_other (L := antiT LT) (p := p) (w := ωK.width) (M := M) hJ hU1 hU2
          hp0 (by omega) hspP₂ (by rw [antiT_antiT]; exact hRw)
        rw [← e]
        exact h
      have key := colsOK_covered_turned_of_trial hH hT h0H h0T hlastH hlastT hp0 (by omega) hspP₂
        (a := a i0) (l := span (Dk i0)) (a' := a') hrefl (by omega)
        (hcutH_of_largeComp P₂ p ωK.width _ _ hl'').1 (hcutH_of_largeComp P₂ p ωK.width _ _ hl'').2
        hc.1 hc.2 (fun hw => hselT i0 hi0 hw) hRrel hRrel' (hgPi _ (hmaxl _ _ hl'')) hKt
      rw [hsp] at key
      exact key j h1 h2
    · exact colsOK_of_cut _ _ (hWT j hj (fun a1 l1 hl1 h => hin ⟨a1, l1, hl1, h.1, h.2⟩))
  have hrp : ∀ d q, d < p → p ≤ q →
      ext (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) d q = 0 := by
    have hM1 : 1 ≤ M := by omega
    have hcut := startCut 1 hM1 (fun a1 l1 hl1 h => by have := hl1.pos; omega)
    rw [one_mul] at hcut
    exact fun d q hd hq => ext_cut_proj _ jtSeries hcut d q hd hq
  have hrpT : ∀ d q, d < p → p ≤ q →
      ext (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) d q = 0 := by
    have hcut := turnedCut 0 (by omega) (fun a1 l1 hl1 h => by
      have := hl1.lt_M hp0 hspP₂
      omega)
    rw [zero_add, one_mul] at hcut
    exact fun d q hd hq => ext_cut_proj _ jtSeries hcut d q hd hq
  exact ⟨⟨fun j hj => rowsF j hj, hrp, hn0, colsF, projOp_idem hH h0H⟩,
    ⟨fun j hj => rowsT j hj, hrpT, hn0, colsT,
      projOp_idem (board_antiT hH h0H hlastH).1 (board_antiT hH h0H hlastH).2.1⟩⟩

end SkewRestorationClock.Grid
