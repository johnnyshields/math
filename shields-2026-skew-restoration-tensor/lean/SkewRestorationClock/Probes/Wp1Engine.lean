/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Wp1Engine.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.TrialWp1
import SkewRestorationClock.Probes.ReadingTurn
import SkewRestorationClock.Probes.CompositeData

/-!
# The readings and the source data of a composite when the private window is empty (`w = p - 1`)

Formalizes `shields-2026-skew-restoration-clock.tex`, «Private return» (`lem:private-return`).

`readingLayout_of_packLate_wp1`, `readingLayout_of_trial_mate_wp1` and `composite_data_of_coframe_wp1` are
`readingLayout_of_packLate`, `readingLayout_of_trial_mate` and `composite_data_of_coframe` with `w + 1 ≤ p` in
place of `w + 2 ≤ p`; the stationarity of the blocks of size `p - w - 2 + 1` (absent when `w = p - 1`) is not
part of the data.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid PowerSeries

/-- **The `ReadingLayout` of a reading from the covered packs of its large intervals**: `StripHyp` of the
reading, the cuts of its uncovered windows, and a `CoveredPackLate` for each large interval. -/
theorem readingLayout_of_packLate_wp1 {K : Type*} [Field K] {m : ℕ}
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n : K⟦X⟧} {p w Mw : ℕ}
    (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 1 ≤ p) (hMw : 1 ≤ Mw) (hm : m = Mw * p + w)
    (SH : StripHyp P n p w Mw)
    (hcut : ∀ j, j + 1 ≤ Mw → (∀ a l, large a l → ¬ (a ≤ j ∧ j < a + l)) → WinCut P p w j)
    (hpackL : ∀ a l, large a l → CoveredPackLate P n p a l w) :
    ReadingLayout P n p w Mw large := by
  have hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j := by
    intro j hj i' k hi' hk
    have hjp : (j + 1) * p ≤ Mw * p := Nat.mul_le_mul_right p hj
    have e : (j + 1) * p = j * p + p := by ring
    have hq : (j * p + (w + 1) + i') / p = j :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hnd : ¬ p ∣ j * p + (w + 1) + i' := by
      intro h
      have h' : p ∣ (w + 1) + i' :=
        (Nat.dvd_add_right (dvd_mul_left p j)).1 (by rwa [Nat.add_assoc] at h)
      have := Nat.le_of_dvd (by omega) h'
      omega
    exact SH.rows _ _ (by omega) hnd (by rw [hq]; exact hk)
  have hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0 := by
    intro d q hd hq
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact SH.row0 q
    · exact SH.rows d q (by nlinarith) (fun h => Nat.not_dvd_of_pos_of_lt hd0 hd h)
        (by rw [Nat.div_eq_of_lt hd]; omega)
  exact
    { hrows := hrows, hrowsp := hrowsp, hn := SH.unit, hcut := hcut
      hpack := fun a l hl => (hpackL a l hl).toPack
      hbdry := fun v hv a l hl i0 h1 h2 hi =>
        edge_of_packLate P n hp (by omega) hi (by nlinarith) hrows hrowsp SH.unit (hpackL a l hl)
          h1 h2 hv
      hPP := SH.idem }

/-- **The forward reading of a composite mate**, for the large intervals of a layout. -/
theorem readingLayout_of_trial_mate_wp1 {ω : MarkedInner} {p r M N : ℕ} {a : ℕ → ℕ}
    {D : ℕ → Diagram} {A Rrow : Diagram} (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    (hw : ω.width + 1 ≤ p) (hlay : TrialLayout r M a D) (hA : IsConnectedSkew A)
    (hspA : span A = M) (hRconn : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (hcA : CoframeOf ω Rrow A p) (hcB : CoframeOf ω Rrow (trialOuter r M a D) p)
    (hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX (cellProfile (ω.compose A)).2.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY (cellProfile (ω.compose A)).2.cells (a i * p + j) = wordY (ω.compose (D i)) j)
    (hcutH : ∀ i, i < r → IsCut (bdL (ω.compose A)) (a i * p) ∧
      IsCut (bdL (ω.compose A)) (a i * p + (span (D i) * p + ω.width + 1)))
    (hfree : ∀ j, j + 1 ≤ M → (∀ a' l', trialLarge r a D a' l' → ¬ (a' ≤ j ∧ j < a' + l')) →
      IsCut (bdL (ω.compose A)) (j * p + (ω.width + 1))) :
    ReadingLayout (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
      (compN (bdL (ω.compose A))) p ω.width M (trialLarge r a D) := by
  have hp0 : 0 < p := by omega
  have hM : 1 ≤ M := hlay.pos
  have hTc := trialOuter_connected hlay
  have hTs := trialOuter_span hlay
  obtain ⟨l1, l1', h10, h10', h1, h1'⟩ := outer_strips_of_coframe (p := p) (M := M) (N := N)
    hω hper hf hA hspA hRconn hspR hMN hRrow hcA
  obtain ⟨l2, l2', h20, h20', h2, h2'⟩ := outer_strips_of_coframe (p := p) (M := M) (N := N)
    hω hper hf hTc hTs hRconn hspR hMN hRrow hcB
  obtain ⟨R, R', hR, hR', hR0, hR0', gR, gRi, gR', gR'i, -, -⟩ :=
    calibration_of_rowStrips (p := p) (M := M) (N := N) hω hper hf hA hTc hspA hTs hRconn hspR hMN
      hRrow hM hcA hcB
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', -⟩ := hcA
  have hB := hω.isConnectedSkew_compose hA
  have h1r : ∀ k, k < M * p →
      coeff k (diagU (ω.rotate.compose (rotate A))) =
        coeff k (diagU (ω.rotate.compose (rotate Rrow)) * gridExpand p l1') := by
    intro k hk
    rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hRconn]
    exact h1' k hk
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := compositeStrip_full (ω := ω) (p := p) hω hper hf hph hph' hA hRconn
    hspA hspR hMN hRrow h10 h10' h1 h1r
  have hspB : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_cellProfile hB, Strip.span_compose_nat hω hper hA, hspA]
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile (ω.compose A)).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile (ω.compose A)).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile (ω.compose A)).2)
  have SH := (stripHyp_of_mateStrip hH h0H hlastH (p := p) (w := ω.width) (M := M) hp0
    (by omega) hspB ⟨r1, r2, p1.mono (by omega), p2.mono (by omega)⟩).1
  obtain ⟨LT, CT, IT, hT, h0T, hlastT, hU, hU', hUe, hUe', hcutT, hselT, hS, hRw, hPer, hKc⟩ :=
    trialBoardFull_of_mate (p := p) (r := r) (M := M) (a := a) (D := D) (Rrow := Rrow) (l := l2)
      (l' := l2') (hph := hph) (hph' := hph') ((cellProfile (ω.compose A)).2) hω hper hf hlay hspB
      hmate hRconn hspR hMN hRrow h20 h20' h2 h2'
  have hpackL : ∀ a' l', trialLarge r a D a' l' →
      CoveredPackLate (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (compN (bdL (ω.compose A))) p a' l' ω.width := by
    rintro a' l' ⟨i, hi, rfl, rfl⟩
    have hfin : a i + span (D i) + 1 ≤ M := hlay.fin i hi
    exact coveredPackLate_of_trial (m := Prof.span (cellProfile (ω.compose A)).2) (p := p)
      (w := ω.width) (Mt := M) (a := a i) (l := span (D i)) (LH := bdL (ω.compose A)) (LT := LT)
      (CH := Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))
      (IH := Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) (CT := CT) (IT := IT)
      hH hT h0H h0T hlastH hlastT (R := R) (R' := R') hp0 (by omega) hspB hfin (hcutH i hi).1
      (hcutH i hi).2 (hcutT i hi).1 (hcutT i hi).2 (hselT i hi)
      (by rw [hUe]; exact hR) (by rw [hUe']; exact hR') hR0 hR0'
      (gR.mono (by nlinarith)) (gRi.mono (by nlinarith)) (gR'i.mono (by nlinarith)) hRw hPer hKc
  have hcut : ∀ j, j + 1 ≤ M → (∀ a' l', trialLarge r a D a' l' → ¬ (a' ≤ j ∧ j < a' + l')) →
      WinCut (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) p
        ω.width j := by
    intro j hj hnl k l hk hl
    exact ext_cut_proj _ jtSeries (hfree j hj hnl) k l hk hl
  exact readingLayout_of_packLate_wp1 _ hp0 hw hM hspB SH hcut hpackL

/-- **The strip data of a composite from the coframe input.** -/
theorem composite_data_of_coframe_wp1 {ω : MarkedInner} {p M N w : ℕ} {A Rrow : Diagram}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) (hww : ω.width = w) (hw : w + 1 ≤ p)
    (hA : IsConnectedSkew A) (hspA : span A = M) (hM : 1 ≤ M) (hRconn : IsConnectedSkew Rrow)
    (hspR : span Rrow = N) (hMN : M ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0)
    (hcA : CoframeOf ω Rrow A p) :
    StripHyp (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
        (compN (bdL (ω.compose A))) p w M ∧
    StripHyp (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
        (compN (antiT (bdL (ω.compose A)))) p w M ∧
    (∀ i ≤ M, SourceCrossZero
      (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries)
      (projOp (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries)
      (i * p) p) := by
  subst hww
  have hp0 : 0 < p := by omega
  obtain ⟨l1, l1', h10, h10', h1, h1'⟩ := outer_strips_of_coframe (p := p) (M := M) (N := N)
    hω hper hf hA hspA hRconn hspR hMN hRrow hcA
  obtain ⟨s0, t0, s1, t1, Hc, Hc', hph, hph', -⟩ := hcA
  have hB := hω.isConnectedSkew_compose hA
  have h1r : ∀ k, k < M * p →
      coeff k (diagU (ω.rotate.compose (rotate A))) =
        coeff k (diagU (ω.rotate.compose (rotate Rrow)) * gridExpand p l1') := by
    intro k hk
    rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hRconn]
    exact h1' k hk
  obtain ⟨⟨r1, p1⟩, ⟨r2, p2⟩⟩ := compositeStrip_full (ω := ω) (p := p) hω hper hf hph hph' hA hRconn
    hspA hspR hMN hRrow h10 h10' h1 h1r
  have hspB : Prof.span (cellProfile (ω.compose A)).2 = M * p + ω.width := by
    rw [span_cellProfile hB, Strip.span_compose_nat hω hper hA, hspA]
  have hH := Prof.isPaddedInverse_properPaddedInverse (P := (cellProfile (ω.compose A)).2)
  have h0H := Prof.properPadded_zero_notMem (P := (cellProfile (ω.compose A)).2)
  have hlastH := Prof.properPadded_last_notMem (P := (cellProfile (ω.compose A)).2)
  obtain ⟨S1, S2⟩ := stripHyp_of_mateStrip hH h0H hlastH (p := p) (w := ω.width) (M := M) hp0
    (by omega) hspB ⟨r1, r2, p1.mono (by omega), p2.mono (by omega)⟩
  exact ⟨S1, S2,
    fun i hi => sourceCrossZero_headStart hω hper hf hA hRconn hspA hspR hMN hRrow h10 h10' h1 h1' hi⟩

end SkewRestorationClock.Probes
