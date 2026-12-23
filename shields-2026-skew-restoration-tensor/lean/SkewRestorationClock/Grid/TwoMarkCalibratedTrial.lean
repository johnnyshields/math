/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkCalibratedTrial.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkGreatestCovered
import SkewRestorationClock.Grid.PrivateBandsFormulas
import SkewRestorationClock.Cell.FreeStopIni
import SkewRestorationClock.Cell.FreeStopTurn
import SkewRestorationClock.Cell.PropAdmissionInd

/-!
# Whole intervals of the selected calibrated trial

The trial board is the transported proper board of the literal layout. Both readings have the
whole-interval `lem:private-return` formulas and the strip bounds. The formulas do not require a
ratio comparison through the interval. A `CoveredBlock` only needs grid support below the coarse
span of that interval; a consumer of the kernel formula can separately ask for the opposite
ratio through the fine span of just that whole.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino SkewRestorationClock.Probes
  PowerSeries Matrix

private noncomputable abbrev trialKernel {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :=
  kOp L (unitU m L jtSeries) (unitU m (antiT L) jtSeries)

/-- Comparison with a fixed trial in one read, on whole large intervals. -/
structure TrialReadComparison {m : ℕ}
    (L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (R R' : LambdaField⟦X⟧) (p w M : ℕ) (large : ℕ → ℕ → Prop) : Prop where
  strip : StripBounds (projOp m T jtSeries) (trialKernel T) p w M
  formulas : PrivateReturn jtSeries (unitU m L jtSeries) (unitU m T jtSeries)
    (unitU m (antiT L) jtSeries) (unitU m (antiT T) jtSeries) R R' L T p w large
  covered : ∀ a l, large a l → GriddedBelow p (l * p) R →
    CoveredBlock (projOp m L jtSeries) (projOp m T jtSeries) R⁻¹ R p a l w M

private theorem trialReadComparison_of_windows {m p w M : ℕ}
    {L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I CT IT : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hT : IsPaddedInverse (mulMat m jtSeries) T CT IT)
    (h0L : 0 ∉ C) (h0T : 0 ∉ CT) (hLastL : Fin.last m ∉ I) (hLastT : Fin.last m ∉ IT)
    (hp : 0 < p) (hw : w < p) (hm : m = M * p + w) {large : ℕ → ℕ → Prop}
    (hend : ∀ a l, large a l → a + l < M)
    (hcutL : ∀ a l, large a l → IsCut L (a * p) ∧ IsCut L (a * p + (l * p + w + 1)))
    (hcutT : ∀ a l, large a l → IsCut T (a * p) ∧ IsCut T (a * p + (l * p + w + 1)))
    (hsel : ∀ a l, large a l → ∀ h : a * p + (l * p + w + 1) ≤ m + 1,
      winSel (a * p) (l * p + w) h C = winSel (a * p) (l * p + w) h CT ∧
        winSel (a * p) (l * p + w) h I = winSel (a * p) (l * p + w) h IT)
    {R R' : LambdaField⟦X⟧} (hR0 : constantCoeff R = 1)
    (hR : unitU m L jtSeries = R * unitU m T jtSeries)
    (hR' : unitU m (antiT L) jtSeries = R' * unitU m (antiT T) jtSeries)
    (hlo : AgreeBelow p R 1) (hlo' : AgreeBelow p R' 1)
    (hs : StripBounds (projOp m T jtSeries) (trialKernel T) p w M)
    (hper : StripPeriodicFrom (projOp m T jtSeries) p M p) :
    TrialReadComparison L T R R' p w M large := by
  have hUL : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0L)]; exact one_ne_zero
  have hUT : constantCoeff (unitU m T jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hT.row_eq_zero 0 h0T)]; exact one_ne_zero
  have P (a l : ℕ) (hl : large a l) (h : a * p + (l * p + w + 1) ≤ m + 1) :=
    private_return_projection hL hT h (hcutL a l hl).1 (hcutL a l hl).2
      (hcutT a l hl).1 (hcutT a l hl).2 (hsel a l hl h).1 (hsel a l hl h).2 hR
  have K (a l : ℕ) (hl : large a l) (h : a * p + (l * p + w + 1) ≤ m + 1) :=
    private_return_kernel hL hT h (hcutL a l hl).1 (hcutL a l hl).2
      (hcutT a l hl).1 (hcutT a l hl).2 (hsel a l hl h).1 (hsel a l hl h).2 hUL hUT hR hR'
  refine ⟨hs, ⟨P, K, ?_⟩, ?_⟩
  · intro a l hl
    have hf := hend a l hl
    have hmul := Nat.mul_le_mul_right p (show a + l + 1 ≤ M by omega)
    rw [Nat.add_mul (a + l) 1 p, Nat.add_mul a l p, one_mul] at hmul
    exact localRowsAgree_of_formulas hm hp.ne' hw P K hs hl (by omega) (by omega) hlo hlo'
  · intro a l hl hg
    exact coveredBlock_of_trial hL hT h0L h0T hLastL hLastT hp (by omega) hm
      (hend a l hl) (hcutL a l hl).1 (hcutL a l hl).2 (hcutT a l hl).1
      (hcutT a l hl).2 (hsel a l hl) hR hR0 hg
      (hg.inv hp.ne' (by rw [hR0]; exact one_ne_zero)) hs.rowP hper

/-- The trial comparison keeps the exact layout and its transported proper padded inverse. -/
structure SelectedTrial {n : ℕ} (P : Profile n) (ω : MarkedInner) (p M r : ℕ)
    (a : ℕ → ℕ) (D : ℕ → Diagram) : Prop where
  span_eq : Prof.span (trialProf ω r M a D) = Prof.span P
  forward : TrialReadComparison (Prof.properPaddedInverse P)
    (castBoard (trialProf ω r M a D) span_eq)
    (ratioP P (ω.compose (trialOuter r M a D))) (ratioM P (ω.compose (trialOuter r M a D)))
    p ω.width M (LargeComp P p ω.width)
  turned : TrialReadComparison (antiT (Prof.properPaddedInverse P))
    (antiT (castBoard (trialProf ω r M a D) span_eq))
    (ratioM P (ω.compose (trialOuter r M a D))) (ratioP P (ω.compose (trialOuter r M a D)))
    p ω.width M (LargeComp P.rotate p ω.width)
  periodicP : StripPeriodicFrom
    (projOp (Prof.span P) (castBoard (trialProf ω r M a D) span_eq) jtSeries) p M p
  periodicM : StripPeriodicFrom
    (projOp (Prof.span P) (antiT (castBoard (trialProf ω r M a D) span_eq)) jtSeries) p M p
  weightLow : AgreeBelow p
    (wOf jtSeries (unitU (Prof.span P) (castBoard (trialProf ω r M a D) span_eq) jtSeries)
      (unitU (Prof.span P) (antiT (castBoard (trialProf ω r M a D) span_eq)) jtSeries))
    (wOf jtSeries (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries))
  initialP : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 0 (ω.width + 1) =
    blk (projOp (Prof.span P) (castBoard (trialProf ω r M a D) span_eq) jtSeries) 0 0 (ω.width + 1)
  initialM : blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) 0 0 (ω.width + 1) =
    blk (projOp (Prof.span P) (antiT (castBoard (trialProf ω r M a D) span_eq)) jtSeries) 0 0 (ω.width + 1)
  noLater : ∀ j < M, NoLaterRows (Prof.span P) ω.width (j * p) (castBoard (trialProf ω r M a D) span_eq) ∧
    NoLaterRows (Prof.span P) ω.width (j * p) (antiT (castBoard (trialProf ω r M a D) span_eq))
  headDev : ∀ j, 1 ≤ j → j < M →
    Cell.headDev (castBoard (trialProf ω r M a D) span_eq) p ω.width j = 0 ∧
    Cell.headDev (antiT (castBoard (trialProf ω r M a D) span_eq)) p ω.width j = 0

namespace SelectedTrial

variable {n : ℕ} {P : Profile n} {ω : MarkedInner} {p M r : ℕ}
  {a : ℕ → ℕ} {D : ℕ → Diagram} (S : SelectedTrial P ω p M r a D)

/-- The trial board on the mate's index set. -/
noncomputable abbrev board := castBoard (trialProf ω r M a D) S.span_eq

/-- Both strips and both return formulas concern `S.board`, not independently chosen boards. -/
noncomputable abbrev stripP := S.forward.strip
noncomputable abbrev stripM := S.turned.strip
noncomputable abbrev returnP := S.forward.formulas
noncomputable abbrev returnM := S.turned.formulas
noncomputable abbrev coveredP := S.forward.covered
noncomputable abbrev coveredM := S.turned.covered

end SelectedTrial

private theorem stripBounds_cast {n m p w M : ℕ} (Q : Profile n) (e : Prof.span Q = m)
    (h : StripBounds (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
      (trialKernel (Prof.properPaddedInverse Q)) p w M) :
    StripBounds (projOp m (castBoard Q e) jtSeries) (trialKernel (castBoard Q e)) p w M := by
  subst m; exact h

private theorem agreeBelow_one_of_grid {p : ℕ} {R : LambdaField⟦X⟧}
    (h0 : constantCoeff R = 1) (h : GriddedBelow p p R) : AgreeBelow p R 1 := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, constantCoeff_one]
  · rw [h j hj (fun hd => (Nat.not_le_of_lt hj) (Nat.le_of_dvd hj0 hd)), coeff_one,
      if_neg hj0.ne']

set_option maxHeartbeats 350000 in
private theorem selectedTrial_turned_strip {m p M r : ℕ} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hlay : TrialLayout r M a D) (e : Prof.span (trialProf ω r M a D) = m) :
    let T := castBoard (trialProf ω r M a D) e
    StripBounds (projOp m (antiT T) jtSeries) (trialKernel (antiT T)) p ω.width M := by
  intro T
  let Q := trialProf ω r M a D
  let A := trialOuter r M a D
  have hA : IsConnectedSkew A := trialOuter_connected hlay
  have hAr := isConnectedSkew_rotate hA
  have hArs : span (rotate A) = M := (span_rotate : span (rotate A) = span A).trans
    (trialOuter_span hlay)
  have hR := rowOuter_connected (M + 1) (Nat.succ_pos M)
  have hRs := span_rowOuter (M + 1) (Nat.succ_pos M)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (Nat.succ_pos M)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (Nat.succ_pos M) i hi
  have hωm := MarkedInner.isLegal_rotate hω
  have hpm := (MarkedInner.period_rotate ω).trans hp
  obtain ⟨lr, lr', -, hr, hr', sr, sr', -⟩ :=
    lem_strip hωm hpm hp2 hAr hR hArs hRs (Nat.lt_succ_self M) hRrow
  have hs := Strip.stripBounds_of_strip hωm hpm hp2 hAr hR hArs hRs
    (Nat.le_succ M) hRrow hr hr' sr sr'
  unfold kPlus bdL at hs
  rw [MarkedInner.rotate_compose hA.2.1 ω, cellProfile_rotate (hω.isConnectedSkew_compose hA),
    MarkedInner.width_rotate] at hs
  have er : Prof.span Q.rotate = m := (Domino.span_rotate_eq Q).trans e
  have ht := stripBounds_cast Q.rotate er hs
  rw [← antiT_castBoard_rotate Q e er] at ht
  exact ht

set_option maxHeartbeats 350000 in
private theorem selectedTrial_initial {n p M r : ℕ} (P : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hM : 2 ≤ M)
    (hm : Prof.span P = M * p + ω.width) (hwin : WindowsAgree p ω.E P.cells)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout r M a D)
    (hQ : Prof.span (trialProf ω r M a D) = Prof.span P)
    (cw : IsCut (Prof.properPaddedInverse P) (ω.width + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (ω.width + 1)) :
    let T := castBoard (trialProf ω r M a D) hQ
    blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) 0 0 (ω.width + 1) =
        blk (projOp (Prof.span P) T jtSeries) 0 0 (ω.width + 1) ∧
      blk (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) 0 0 (ω.width + 1) =
        blk (projOp (Prof.span P) (antiT T) jtSeries) 0 0 (ω.width + 1) := by
  intro T
  let A := trialOuter r M a D
  let B := ω.compose A
  let Q := trialProf ω r M a D
  have hA : IsConnectedSkew A := trialOuter_connected hlay
  have hAs : span A = M := trialOuter_span hlay
  have hB : IsConnectedSkew B := hω.isConnectedSkew_compose hA
  have hBs : span B = M * p + ω.width := trial_span hω hp hlay
  have hqspan : Prof.span Q = M * p + ω.width := hQ.trans hm
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hw := width_lt_of_legal hω hp
  have cwT : IsCut (Prof.properPaddedInverse Q) (ω.width + 1) := by
    refine isCut_properPadded_generic Q (by omega) (by omega) ?_
    have hh := heightB_compose_head hω hp hp2 hA (j := 0) (by omega)
    rw [zero_mul, zero_add, heightB_zero] at hh
    simpa only [Nat.add_sub_cancel] using (heightB_cellProfile hB (k := ω.width) (by omega)).trans hh
  have ctend : IsCut (Prof.properPaddedInverse Q) (M * p) := by
    refine isCut_properPadded_generic Q (by omega) (by omega) ?_
    have hh := heightB_compose_private hω hp hp2 hA (j := M - 1) (by omega)
    have hlast : heightB A (M - 1) = 1 := by rw [← hAs]; exact heightB_pred hA
    rw [show M - 1 + 1 = M by omega, hlast] at hh
    exact (heightB_cellProfile hB (by omega)).trans hh
  have ctIni : IsCut (antiT (Prof.properPaddedInverse Q)) (ω.width + 1) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    rw [show Prof.span Q + 1 - (ω.width + 1) = M * p by omega]
    exact ctend
  have hwBT : WindowsAgree p B ω.E := windowsAgree_composite_inner (u := 0) hω hA hp
    (by rw [translate_zero])
  have hpP : p ≤ span P.cells := by
    calc
      p ≤ M * p := hMp
      _ ≤ Prof.span P := le_trans (Nat.le_add_right _ _) (le_of_eq hm.symm)
      _ = span P.cells := (Prof.span_cells (P := P)).symm
  obtain ⟨hfword, hlword⟩ := wordsFL_of_windowsAgree hB P.isConnectedSkew_cells hw
    (by omega) hpP (hwBT.trans hwin)
  have hwP : ω.width ≤ Prof.span P :=
    le_trans (Nat.le_add_left _ _) (le_of_eq hm.symm)
  refine hini_of_window_words P Q hQ hwP cw.1 cw.2
    (n17_cast_cut Q hQ cwT) (n17_cast_cutT Q hQ ctIni) ?_ ?_
  · intro j hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB]
    exact ⟨(hfword j hj).1.symm, (hfword j hj).2.symm⟩
  · intro j hj
    rw [← wordX_cellProfile hB, ← wordY_cellProfile hB, span_cellProfile hB]
    have h := hlword j hj
    rw [Prof.span_cells (P := P)] at h
    exact ⟨h.1.symm, h.2.symm⟩

set_option maxHeartbeats 450000 in
/-- The literal selected layout from `calibration_layout_nofree` supplies all its two-read
comparisons. Only the calibration through degree `p - 1` is needed for the first-row formulas. -/
theorem selectedTrial_of_layout {n p M r : ℕ} (P : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hM : 2 ≤ M)
    (hm : Prof.span P = M * p + ω.width) (hwin : WindowsAgree p ω.E P.cells)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hlay : TrialLayout r M a D)
    (hchd : ∀ i, i < r → ChildData P ω p (D i) (a i))
    (hchildren : ∀ b l, LargeComp P p ω.width b l → ∃ i, i < r ∧ a i = b ∧ span (D i) = l)
    (hgP : GriddedBelow p p (ratioP P (ω.compose (trialOuter r M a D))))
    (hgM : GriddedBelow p p (ratioM P (ω.compose (trialOuter r M a D))))
    (cw : IsCut (Prof.properPaddedInverse P) (ω.width + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse P)) (ω.width + 1)) : SelectedTrial P ω p M r a D := by
  classical
  have hp0 : 0 < p := by omega
  have hw := width_lt_of_legal hω hp
  let A := trialOuter r M a D
  let B := ω.compose A
  let Q := trialProf ω r M a D
  have hA : IsConnectedSkew A := trialOuter_connected hlay
  have hAs : span A = M := trialOuter_span hlay
  have hB : IsConnectedSkew B := hω.isConnectedSkew_compose hA
  have hBs : span B = M * p + ω.width := trial_span hω hp hlay
  have hQ : Prof.span Q = Prof.span P := (span_cellProfile hB).trans (hBs.trans hm.symm)
  let L := Prof.properPaddedInverse P
  let T := castBoard Q hQ
  let C := Finset.univ.filter fun j : Fin (Prof.span P + 1) => (j : ℕ) ∈ profCols Q
  let I := Finset.univ.filter fun j : Fin (Prof.span P + 1) => (j : ℕ) ∈ profRows Q
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hT : IsPaddedInverse (mulMat (Prof.span P) jtSeries) T C I := castBoard_padded Q hQ
  have h0L := Prof.properPadded_zero_notMem P
  have hLastL := Prof.properPadded_last_notMem P
  obtain ⟨h0T, hLastT⟩ := n17_cast_sel Q hQ hT
  obtain ⟨hLm, h0Lm, hLastLm⟩ := board_antiT hL h0L hLastL
  obtain ⟨hTm, h0Tm, hLastTm⟩ := board_antiT hT h0T hLastT
  have hR := rowOuter_connected (M + 1) (Nat.succ_pos M)
  have hRs := span_rowOuter (M + 1) (Nat.succ_pos M)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (Nat.succ_pos M)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (Nat.succ_pos M) i hi
  obtain ⟨ls, ls', -, hl, hl', hs, hs', -⟩ := lem_strip hω hp hp2 hA hR hAs hRs (Nat.lt_succ_self M) hRrow
  obtain ⟨s₀, t₀, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs₀, -, ht₀, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s₀ to ℕ using hs₀
  lift t₀ to ℕ using ht₀
  have hωm := MarkedInner.isLegal_rotate hω
  obtain ⟨s₁, t₁, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωm
  obtain ⟨⟨hs₁, -, ht₁, -⟩, -⟩ := MarkedInner.HasPhases.facts hωm hph'
  lift s₁ to ℕ using hs₁
  lift t₁ to ℕ using ht₁
  have hsr : ∀ k < M * p, coeff k (diagU (ω.rotate.compose (rotate A))) =
      coeff k (diagU (ω.rotate.compose (rotate (rowOuter (M + 1) (Nat.succ_pos M)))) * gridExpand p ls') := by
    intro k hk
    rw [Probes.diagU_rotate_compose_gen hω hA, Probes.diagU_rotate_compose_gen hω hR]
    exact hs' k hk
  have hperiod := trial_compositeStrip_full hω hp hp2 hph hph' hlay hR hRs (Nat.le_succ M) hRrow hl hl' hs hsr
  have hsb := stripBounds_cast Q hQ
    (Strip.stripBounds_of_strip hω hp hp2 hA hR hAs hRs (Nat.le_succ M) hRrow hl hl' hs hs')
  have hsb' := selectedTrial_turned_strip hω hp hp2 hlay hQ
  have period_cast : ∀ (m' : ℕ) (e : Prof.span Q = m'),
      StripPeriodicFrom (projOp m' (castBoard Q e) jtSeries) p M p ∧
        StripPeriodicFrom (projOp m' (antiT (castBoard Q e)) jtSeries) p M p := by
    intro m' e
    subst m'
    exact ⟨hperiod.1.2.mono (by omega), hperiod.2.2.mono (by omega)⟩
  have huT : unitU (Prof.span P) T jtSeries = diagU B := by
    have key : ∀ m' (e : Prof.span Q = m'), unitU m' (castBoard Q e) jtSeries = diagU B := by
      intro m' e; subst m'; rfl
    exact key _ hQ
  have huTm : unitU (Prof.span P) (antiT T) jtSeries =
      unitU (Prof.span Q) (antiT (bdL B)) jtSeries := by
    have key : ∀ m' (e : Prof.span Q = m'), unitU m' (antiT (castBoard Q e)) jtSeries =
        unitU (Prof.span Q) (antiT (bdL B)) jtSeries := by
      intro m' e; subst m'; rfl
    exact key _ hQ
  have hrelP : unitU (Prof.span P) L jtSeries = ratioP P B * unitU (Prof.span P) T jtSeries := by
    unfold ratioP
    rw [huT, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_diagU]; exact one_ne_zero), mul_one]
  have hrelM : unitU (Prof.span P) (antiT L) jtSeries =
      ratioM P B * unitU (Prof.span P) (antiT T) jtSeries := by
    unfold ratioM
    rw [huTm, mul_assoc, PowerSeries.inv_mul_cancel _ (by
      rw [← huTm, constantCoeff_unitU _ _ (hTm.row_eq_zero 0 h0Tm)]; exact one_ne_zero), mul_one]
  have hsel (b l : ℕ) (hc : LargeComp P p ω.width b l)
      (h : b * p + (l * p + ω.width + 1) ≤ Prof.span P + 1) :
      winSel (b * p) (l * p + ω.width) h (Finset.univ.image (Prof.properCol P)) =
          winSel (b * p) (l * p + ω.width) h C ∧
        winSel (b * p) (l * p + ω.width) h (Finset.univ.image (Prof.properRow P)) =
          winSel (b * p) (l * p + ω.width) h I := by
    have hb := Nat.mul_pos hc.pos hp0
    have hend := largeComp_end_lt hp0 hm hc
    have hmul := Nat.mul_le_mul_right p (show b + l + 1 ≤ M by omega)
    rw [Nat.add_mul (b + l) 1 p, Nat.add_mul b l p, one_mul] at hmul
    obtain ⟨i, hi, hai, hDi⟩ := hchildren b l hc
    refine hsel_of_trialWords P h hb (by omega) fun j => ?_
    have hj := j.2
    have hj' : (j : ℕ) ≤ span (D i) * p + ω.width := by rw [hDi]; omega
    have hchild := (hchd i hi).1 j hj'
    have htrial := trial_words_large hω hp hp2 hph hlay hi (j := j) hj'
    rw [hai] at hchild htrial
    have hjm : b * p + (j : ℕ) ≤ Prof.span Q := by omega
    constructor
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, winEmb]
      rw [← word_col_iff_mem Q hjm, ← wordY_cellProfile hB, htrial.2.trans hchild.2.symm]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', by omega⟩⟩
    · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, winEmb]
      rw [← word_row_iff_mem Q hjm, ← wordX_cellProfile hB, htrial.1.trans hchild.1.symm]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', by omega⟩⟩
  have ct (b l : ℕ) (hc : LargeComp P p ω.width b l) :
      IsCut T (b * p) ∧ IsCut T (b * p + (l * p + ω.width + 1)) := by
    obtain ⟨i, hi, hai, hDi⟩ := hchildren b l hc
    rw [← hai, ← hDi]
    obtain ⟨c₁, c₂⟩ := trial_cuts hω hp hp2 hlay hi
    exact ⟨n17_cast_cut Q hQ c₁, n17_cast_cut Q hQ c₂⟩
  have cuts := hcutH_of_largeComp P p ω.width
  have reflected (b l : ℕ) (hc : LargeComp P.rotate p ω.width b l) :
      ∃ x, LargeComp P p ω.width x l ∧
        x * p + (l * p + ω.width) + b * p = Prof.span P := by
    obtain ⟨hle, h⟩ := Strip.largeComp_rotate hm hc
    let x := M - b - l
    have ex : x + l + b = M := by dsimp [x]; omega
    have ex' : M * p = x * p + l * p + b * p := by rw [← ex, Nat.add_mul, Nat.add_mul]
    exact ⟨x, h, by omega⟩
  have flipCuts {U : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
      {b l x : ℕ} (e : x * p + (l * p + ω.width) + b * p = Prof.span P)
      (h : IsCut U (x * p) ∧ IsCut U (x * p + (l * p + ω.width + 1))) :
      IsCut (antiT U) (b * p) ∧ IsCut (antiT U) (b * p + (l * p + ω.width + 1)) :=
    ⟨Ribbon.isCut_antiT_of U (by omega) (by
      rw [show Prof.span P + 1 - b * p = x * p + (l * p + ω.width + 1) by omega]; exact h.2),
      Ribbon.isCut_antiT_of U (by omega) (by
        rw [show Prof.span P + 1 - (b * p + (l * p + ω.width + 1)) = x * p by omega]; exact h.1)⟩
  have hP0 : constantCoeff (ratioP P B) = 1 := ratio_p_const P
  have hM0 : constantCoeff (ratioM P B) = 1 := ratio_m_const P B
  have hloP := agreeBelow_one_of_grid hP0 hgP
  have hloM := agreeBelow_one_of_grid hM0 hgM
  have forward : TrialReadComparison L T (ratioP P B) (ratioM P B)
      p ω.width M (LargeComp P p ω.width) :=
    trialReadComparison_of_windows hL hT h0L h0T hLastL hLastT hp0 hw hm
    (fun _ _ h => largeComp_end_lt hp0 hm h) cuts ct hsel hP0 hrelP hrelM hloP hloM hsb
    (period_cast _ hQ).1
  have hmR := (Domino.span_rotate_eq P).trans hm
  have hrelPflip : unitU (Prof.span P) (antiT (antiT L)) jtSeries =
      ratioP P B * unitU (Prof.span P) (antiT (antiT T)) jtSeries := by
    simpa only [Operators.antiT_antiT] using hrelP
  have turned : TrialReadComparison (antiT L) (antiT T) (ratioM P B) (ratioP P B)
      p ω.width M (LargeComp P.rotate p ω.width) :=
    trialReadComparison_of_windows hLm hTm h0Lm h0Tm hLastLm hLastTm hp0 hw hm
    (large := LargeComp P.rotate p ω.width) (fun _ _ h => largeComp_end_lt hp0 hmR h)
    (fun b l hc => by obtain ⟨x, hx, e⟩ := reflected b l hc; exact flipCuts e (cuts x l hx))
    (fun b l hc => by obtain ⟨x, hx, e⟩ := reflected b l hc; exact flipCuts e (ct x l hx))
    (fun b l hc h => by
      obtain ⟨x, hx, e⟩ := reflected b l hc
      have hs' := hsel x l hx (by omega)
      have e' : x * p + b * p + (l * p + ω.width) = Prof.span P := by omega
      exact ⟨winSel_turned_eq (a := b * p) e' h (by omega) hs'.2,
        winSel_turned_eq (a := b * p) e' h (by omega) hs'.1⟩)
    hM0 hrelM hrelPflip hloM hloP hsb' (period_cast _ hQ).2
  obtain ⟨iniP, iniM⟩ := selectedTrial_initial P hω hp hp2 hM hm hwin hlay hQ cw
  have huP : AgreeBelow p (unitU (Prof.span P) L jtSeries) (unitU (Prof.span P) T jtSeries) := by
    rw [hrelP]
    simpa only [one_mul] using hloP.mul (AgreeBelow.refl p (unitU (Prof.span P) T jtSeries))
  have huM : AgreeBelow p (unitU (Prof.span P) (antiT L) jtSeries)
      (unitU (Prof.span P) (antiT T) jtSeries) := by
    rw [hrelM]
    simpa only [one_mul] using hloM.mul (AgreeBelow.refl p (unitU (Prof.span P) (antiT T) jtSeries))
  have weightLow := (AgreeBelow.refl p jtSeries).mul (huP.symm.mul huM.symm)
  have hrows : ∀ m' (e : Prof.span Q = m') j, j < M →
      NoLaterRows m' ω.width (j * p) (castBoard Q e) ∧
        NoLaterRows m' ω.width (j * p) (antiT (castBoard Q e)) := by
    intro m' e j hj
    subst m'
    exact composite_noLaterRows hω hp hp2 hA hR hAs hRs (Nat.le_succ M) hRrow hl hl' hs hs' hj
  have hdev : ∀ m' (e : Prof.span Q = m') j, 1 ≤ j → j < M →
      Cell.headDev (castBoard Q e) p ω.width j = 0 ∧
        Cell.headDev (antiT (castBoard Q e)) p ω.width j = 0 := by
    intro m' e j hj hjM
    subst m'
    exact trial_dev_zero hω hp hp2 hlay hM hj hjM
  exact ⟨hQ, forward, turned, (period_cast _ hQ).1, (period_cast _ hQ).2, weightLow,
    iniP, iniM, hrows _ hQ, hdev _ hQ⟩

end SkewRestorationClock.Grid
