/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TrialBoardDev.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TrialBoardTurned
import SkewRestorationClock.Grid.FreeActionSourceDev
import SkewRestorationClock.Grid.ChartSourceAny

/-!
# The board of the trial on the index set of the mate: the deviations of its heads vanish

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, `lem:strip`) and «Compensated inputs and the last column» (`lem:free-action`).

The trial `ω ∘ T` is a chart source with the proper legal chart `⟨T, ω⟩`: its heads `1 ≤ j < M` have the
initial rows in both reads (`source_headDev_zero`).  `trialBoardDev_of_mate` is
`trialBoardTurned_of_mate` with this vanishing of `Cell.headDev` for the board `LT` of the trial on the
index set of the mate added; the board is the proper padded inverse of the trial profile.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino SkewRestorationClock.Grid PowerSeries

variable {ω : MarkedInner} {s0 t0 s1 t1 p : ℕ} {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

set_option maxHeartbeats 1600000 in
/-- **The heads of the trial have the initial rows**, in both reads. -/
theorem trial_dev_zero (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hlay : TrialLayout r M a D)
    (hM2 : 2 ≤ M) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) :
    Cell.headDev (Prof.properPaddedInverse (cellProfile (ω.compose (trialOuter r M a D))).2) p
        ω.width j = 0 ∧
      Cell.headDev (antiT (Prof.properPaddedInverse
        (cellProfile (ω.compose (trialOuter r M a D))).2)) p ω.width j = 0 := by
  have hA := trialOuter_connected hlay
  have hspA := trialOuter_span hlay
  have hC := hω.isConnectedSkew_compose hA
  have hEc := hω.1.1
  have hE2 : 2 ≤ ω.E.card := by
    have h1 := SkewRestorationClock.Windows.span_le_card' ω.E
    have h2 : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at h2
    omega
  have hD2 : 2 ≤ (trialOuter r M a D).card := by
    have h1 := SkewRestorationClock.Windows.span_le_card' (trialOuter r M a D)
    omega
  let χ : Chart := ⟨trialOuter r M a D, ω⟩
  have hχ : χ.IsProperLegal := ⟨hA, hD2, hE2, hω⟩
  obtain ⟨v, hv⟩ := hC.exists_translate_cells
  have hF : χ.IsChartOf (ω.compose (trialOuter r M a D)) := by
    unfold Chart.IsChartOf Chart.parent
    exact ⟨0, SkewGluing.translate_zero.symm⟩
  obtain ⟨h1, h2⟩ := chart_rows_initial_any ⟨hχ, hp⟩ hF _ v hv hj1
    (by change j < span (trialOuter r M a D); omega)
  constructor
  · rw [headDev_zero_iff_rows]
    intro i hi k
    rw [Matrix.sub_apply]
    exact sub_eq_zero.mpr (h1 i hi k)
  · rw [headDev_zero_iff_rows]
    intro i hi k
    rw [Matrix.sub_apply]
    exact sub_eq_zero.mpr (h2 i hi k)

set_option maxHeartbeats 1600000 in
/-- **The board of the trial on the index set of the mate**, with the strip bounds and the vanishing of the
row-deleted deviations of its heads in both reads. -/
theorem trialBoardDev_of_mate {n : ℕ} (PH : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hph : ω.HasPhases s0 t0) (hph' : ω.rotate.HasPhases s1 t1) (hlay : TrialLayout r M a D)
    (hm : Prof.span PH = M * p + ω.width) (hM2 : 2 ≤ M)
    (hmate : ∀ i, i < r → ∀ j, j ≤ span (D i) * p + ω.width →
      wordX PH.cells (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY PH.cells (a i * p + j) = wordY (ω.compose (D i)) j)
    {N : ℕ} {Rrow : Diagram} {l l' : LambdaField⟦X⟧}
    (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0) (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ k, k < M * p →
      coeff k (diagU (ω.compose (trialOuter r M a D))) =
        coeff k (diagU (ω.compose Rrow) * gridExpand p l))
    (hstrip' : ∀ k, k < M * p →
      coeff k (unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
          (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries) =
        coeff k (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
          (antiT (bdL (ω.compose Rrow))) jtSeries * gridExpand p l')) :
    ∃ (LT : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField)
      (CT IT : Finset (Fin (Prof.span PH + 1))),
      IsPaddedInverse (mulMat (Prof.span PH) jtSeries) LT CT IT ∧ (0 : Fin (Prof.span PH + 1)) ∉ CT ∧
      Fin.last (Prof.span PH) ∉ IT ∧
      constantCoeff (unitU (Prof.span PH) LT jtSeries) ≠ 0 ∧
      constantCoeff (unitU (Prof.span PH) (antiT LT) jtSeries) ≠ 0 ∧
      unitU (Prof.span PH) LT jtSeries = diagU (ω.compose (trialOuter r M a D)) ∧
      unitU (Prof.span PH) (antiT LT) jtSeries =
        unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
          (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries ∧
      (∀ i, i < r → IsCut LT (a i * p) ∧ IsCut LT (a i * p + (span (D i) * p + ω.width + 1))) ∧
      (∀ i, i < r → ∀ hw : a i * p + (span (D i) * p + ω.width + 1) ≤ Prof.span PH + 1,
        winSel (a i * p) (span (D i) * p + ω.width) hw
            (Finset.univ.image (Prof.properCol PH)) =
          winSel (a i * p) (span (D i) * p + ω.width) hw CT ∧
        winSel (a i * p) (span (D i) * p + ω.width) hw
            (Finset.univ.image (Prof.properRow PH)) =
          winSel (a i * p) (span (D i) * p + ω.width) hw IT) ∧
      StripBounds (projOp (Prof.span PH) LT jtSeries)
        (kOp LT (unitU (Prof.span PH) LT jtSeries) (unitU (Prof.span PH) (antiT LT) jtSeries))
        p ω.width M ∧
      StripRows (projOp (Prof.span PH) LT jtSeries) p M ∧
      StripPeriodicFrom (projOp (Prof.span PH) LT jtSeries) p M p ∧
      StripColsPriv (kOp LT (unitU (Prof.span PH) LT jtSeries)
        (unitU (Prof.span PH) (antiT LT) jtSeries)) p ω.width M ∧
      StripRows (projOp (Prof.span PH) (antiT LT) jtSeries) p M ∧
      StripPeriodicFrom (projOp (Prof.span PH) (antiT LT) jtSeries) p M p ∧
      (∀ j, 1 ≤ j → j < M → Cell.headDev LT p ω.width j = 0 ∧
        Cell.headDev (antiT LT) p ω.width j = 0) := by
  have hp0 : 0 < p := by omega
  have hA := trialOuter_connected hlay
  have hC := hω.isConnectedSkew_compose hA
  have hspT := trial_span hω hp hlay
  have hsp : Prof.span (trialProf ω r M a D) = Prof.span PH := by
    show Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2 = Prof.span PH
    rw [span_cellProfile hC, hspT, hm]
  have hmemY : ∀ u : Fin (Prof.span (trialProf ω r M a D) + 1),
      u ∈ Finset.univ.image (Prof.properCol (trialProf ω r M a D)) ↔
        wordY (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ 0 := by
    intro u
    rw [mem_properCol_iff, ← wordY_cellProfile hC]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
  have hmemX : ∀ u : Fin (Prof.span (trialProf ω r M a D) + 1),
      u ∈ Finset.univ.image (Prof.properRow (trialProf ω r M a D)) ↔
        wordX (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ Prof.span (trialProf ω r M a D) := by
    intro u
    rw [mem_properRow_iff, ← wordX_cellProfile hC]
    simp only [ne_eq, Fin.ext_iff, Fin.val_last]
  have hstripR : ∀ k, k < M * p →
      coeff k (diagU (ω.rotate.compose (rotate (trialOuter r M a D)))) =
        coeff k (diagU (ω.rotate.compose (rotate Rrow)) * gridExpand p l') := by
    intro k hk
    rw [diagU_rotate_compose_gen hω hA, diagU_rotate_compose_gen hω hRrow']
    exact hstrip' k hk
  have comp := trial_compositeStrip_full hω hp hf hph hph' hlay hRrow' hspR hMN hRrow hl0 hl0'
    hstrip hstripR
  have key : ∀ (m : ℕ) (hmm : Prof.span (trialProf ω r M a D) = m),
      ∃ (LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CT IT : Finset (Fin (m + 1))),
        IsPaddedInverse (mulMat m jtSeries) LT CT IT ∧ (0 : Fin (m + 1)) ∉ CT ∧
        Fin.last m ∉ IT ∧
        constantCoeff (unitU m LT jtSeries) ≠ 0 ∧
        constantCoeff (unitU m (antiT LT) jtSeries) ≠ 0 ∧
        unitU m LT jtSeries = diagU (ω.compose (trialOuter r M a D)) ∧
        unitU m (antiT LT) jtSeries =
          unitU (Prof.span (cellProfile (ω.compose (trialOuter r M a D))).2)
            (antiT (bdL (ω.compose (trialOuter r M a D)))) jtSeries ∧
        (∀ i, i < r → IsCut LT (a i * p) ∧ IsCut LT (a i * p + (span (D i) * p + ω.width + 1))) ∧
        (∀ u : Fin (m + 1), u ∈ CT ↔
          wordY (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ 0) ∧
        (∀ u : Fin (m + 1), u ∈ IT ↔
          wordX (ω.compose (trialOuter r M a D)) u = 1 ∧ (u : ℕ) ≠ m) ∧
        StripBounds (projOp m LT jtSeries)
          (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p ω.width M ∧
        StripRows (projOp m LT jtSeries) p M ∧ StripPeriodicFrom (projOp m LT jtSeries) p M p ∧
        StripColsPriv (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p ω.width M ∧
        StripRows (projOp m (antiT LT) jtSeries) p M ∧
        StripPeriodicFrom (projOp m (antiT LT) jtSeries) p M p ∧
        (∀ j, 1 ≤ j → j < M → Cell.headDev LT p ω.width j = 0 ∧
          Cell.headDev (antiT LT) p ω.width j = 0) := by
    intro m hmm
    subst hmm
    have hH := Prof.isPaddedInverse_properPaddedInverse (P := (trialProf ω r M a D))
    have h0H := Prof.properPadded_zero_notMem (P := (trialProf ω r M a D))
    have hlast := Prof.properPadded_last_notMem (P := (trialProf ω r M a D))
    obtain ⟨hL', h0', -⟩ := board_antiT hH h0H hlast
    refine ⟨Prof.properPaddedInverse (trialProf ω r M a D), Finset.univ.image (Prof.properCol (trialProf ω r M a D)),
      Finset.univ.image (Prof.properRow (trialProf ω r M a D)), hH, h0H, hlast, ?_, ?_, rfl, rfl,
      fun i hi => trial_cuts hω hp hf hlay hi, hmemY, hmemX,
      ⟨stripBounds_of_strip hω hp hf hA hRrow' (trialOuter_span hlay) hspR hMN hRrow hl0 hl0'
        hstrip hstrip', comp.1.1, comp.1.2.mono (by omega),
        stripColsPriv_kPlus hω hp hf hA hRrow' (trialOuter_span hlay) hspR hMN hRrow hl0' hstrip',
        comp.2.1, comp.2.2.mono (by omega), fun j hj1 hjM => trial_dev_zero hω hp hf hlay hM2 hj1 hjM⟩⟩
    · rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  obtain ⟨LT, CT, IT, hT, h0, hlastT, hU, hU', hUe, hUe', hcut, hCT, hIT, hS, hRw, hPer, hKc, hRwT, hPerT, hDev⟩ :=
    key (Prof.span PH) hsp
  refine ⟨LT, CT, IT, hT, h0, hlastT, hU, hU', hUe, hUe', hcut, fun i hi hw => ?_, hS, hRw, hPer,
    hKc, hRwT, hPerT, hDev⟩
  have hst := hlay.start i hi
  have hfin := hlay.fin i hi
  have hMp : (a i + span (D i) + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have e1 : (a i + span (D i) + 1) * p = a i * p + span (D i) * p + p := by ring
  have hap : 1 ≤ a i * p := Nat.mul_pos hst hp0
  have hw' := width_lt_of_legal hω hp
  constructor
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [word_iff_mem_properCol PH hw j (by omega), hCT]
    have hj := j.2
    obtain ⟨m1, m2⟩ := hmate i hi j (by omega)
    obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi (j := j) (by omega)
    simp only [winEmb]
    rw [m2, t2]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1
  · ext j
    simp only [winSel, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := j.2
    rw [word_iff_mem_properRow PH hw j (by omega), hIT]
    obtain ⟨m1, m2⟩ := hmate i hi j (by omega)
    obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi (j := j) (by omega)
    simp only [winEmb]
    rw [m1, t1]
    constructor
    · intro h; exact ⟨h, by omega⟩
    · intro h; exact h.1


end SkewRestorationClock.Probes
