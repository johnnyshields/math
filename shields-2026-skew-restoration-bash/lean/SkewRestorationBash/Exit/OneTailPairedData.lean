/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPaired
import SkewRestorationBash.Exit.SourcePairedReadings

/-!
# The paired native readings of the source, with their gauges and board flags

The data of `paired_readings_exist` and `source_paired_readings`, together with the gauge of each
reading (the unit of its marked cap), its cap board, the flags of its live board (those of the
mark and of its half-turn) and the flags of its zero board (the live flags with one row and one
column deleted).

Sorry-free.
-/

-- TODO-COPIED: `actual_cap_reading_data`, `actual_cap_reading_data_gen` and
-- `paired_readings_exist` of `RibbonOrdinaryAsymPaired.lean`, with the extra exports.

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField isConnectedSkew_of_isSourceMinimal)
open SkewRibbonPeriod (betaX betaY)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)

/-- The forward reading with its data: its left series is a prescribed series with the coefficients
of the opposite coframe. -/
theorem actual_cap_reading_data' {H U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (hw : 0 < w) (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hb : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (Lc : PowerSeries PhysicalCoframeField)
    (hLc : ∀ i : Seat, PowerSeries.coeff i.val Lc =
      PowerSeries.coeff i.val (SkewAreaInduction.cellPhysicalCoframe (rotate U) :
        PowerSeries PhysicalCoframeField))
    (hLc1 : PowerSeries.constantCoeff Lc = 1) :
    ∃ (R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
      (V Z : OrdinaryGapBoard (rawBeforePole w)),
      R.s = a ∧ R.t = b.rev ∧ R.live = V ∧ R.zero = Z ∧ R.left = Lc ∧
      R.center = ordinaryMappedCapCenter H w α ∧ R.slope = ordinaryMappedCapSlope H w ∧
      R.gauge = ordinaryMarkedCapUnit H w cH ∧ R.cap = A.physicalBoard ∧
      (∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
        (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Z.rows = V.rows.erase a ∧ Z.cols = V.cols.erase b.rev := by
  obtain ⟨pr, V, hV, hprr, hprc, hres, hborder⟩ := ordinary_one_tail_native_mark_border hU hUw hw α hα
  obtain ⟨Z, hflags, hzero⟩ := ordinary_one_tail_literal_zero hU hUw A B a b ha hb hn V hV
  have hcols : pr.cols = A.physicalBoard.cols := by rw [hprc, hflags.cap_cols]
  have hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows := by
    intro i hi hne
    rw [hflags.cap_rows] at hi
    rw [hprr]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase hi⟩
  have hcenter := ordinary_one_tail_reference_center A hU hUw α hα
    (OneTailClosedFlags.ofSpan U hU hUw) a ha
  have hT : coframeTensor w (ordinaryMappedCapCenter H w α) Lc =
      coframeTensor w (SkewAreaInduction.cellPhysicalCoframe U : PowerSeries PhysicalCoframeField)
        (SkewAreaInduction.cellPhysicalCoframe (rotate U) : PowerSeries PhysicalCoframeField) := by
    apply Matrix.ext
    intro i j
    simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, hcenter i, hLc]
  have hres' : (fun j => (1 : Matrix Seat Seat PhysicalCoframeField) (Fin.last w) j +
      (rawBeforePole w * pr.physicalInverse) (Fin.last w) j) = coframeRow w Lc := by
    rw [hres]
    funext j
    simp only [coframeRow, coframeColumn, hLc]
  refine ⟨ordinaryOneTailReadingOfNativeBorder A cH α pr V Z a b.rev hflags hcols hrows Lc hLc1
    hres' (by rw [hT]; exact hborder) hzero, V, Z, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hV,
    hflags.zero_rows, hflags.zero_cols⟩

/-- The data lemma with the second cap and overlap given up to equations. -/
theorem actual_cap_reading_data_gen' {H U H₂ U₂ : Diagram} (eH : H₂ = rotate H)
    (eU : U₂ = rotate U) (hU : IsConnectedSkew U) (hUw : span U = w) (hw : 0 < w)
    (A : OneTailActualCap H w) (B : OneTailActualCap H₂ w)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hU₂ : IsConnectedSkew U₂) (hU₂w : span U₂ = w)
    (hb : (OneTailClosedFlags.ofSpan U₂ hU₂ hU₂w).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (Lc : PowerSeries PhysicalCoframeField)
    (hLc : ∀ i : Seat, PowerSeries.coeff i.val Lc =
      PowerSeries.coeff i.val (SkewAreaInduction.cellPhysicalCoframe (rotate U) :
        PowerSeries PhysicalCoframeField))
    (hLc1 : PowerSeries.constantCoeff Lc = 1) :
    ∃ (R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α))
      (V Z : OrdinaryGapBoard (rawBeforePole w)),
      R.s = a ∧ R.t = b.rev ∧ R.live = V ∧ R.zero = Z ∧ R.left = Lc ∧
      R.center = ordinaryMappedCapCenter H w α ∧ R.slope = ordinaryMappedCapSlope H w ∧
      R.gauge = ordinaryMarkedCapUnit H w cH ∧ R.cap = A.physicalBoard ∧
      (∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
        (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Z.rows = V.rows.erase a ∧ Z.cols = V.cols.erase b.rev := by
  subst eH eU
  exact actual_cap_reading_data' hU hUw hw A B cH a b ha hb hn α hα Lc hLc hLc1

/-- The two native readings, paired. -/
theorem paired_readings_exist' {F H U : Diagram} {χ : Chart} {s : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur F = cellSchur H) (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hwd : χ.ω.width = w)
    (hU : IsConnectedSkew U) (hUw : span U = w) (hw : 0 < w)
    (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hb : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α),
      Ra.s = a ∧ Rb.s = b ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
      (∀ n ≤ w, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
      (∀ n ≤ w, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
      ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
      ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
      ordinaryCapTurn Ra.live.physicalInverse = Rb.live.physicalInverse ∧
      ordinaryCapTurn Ra.zero.physicalInverse = Rb.zero.physicalInverse ∧
      Ra.center = ordinaryMappedCapCenter H w α ∧ Ra.slope = ordinaryMappedCapSlope H w ∧
      Rb.center = ordinaryMappedCapCenter (rotate H) w α ∧
      Rb.slope = ordinaryMappedCapSlope (rotate H) w ∧
      Ra.gauge = ordinaryMarkedCapUnit H w cH ∧ Rb.gauge = ordinaryMarkedCapUnit (rotate H) w cHr ∧
      Ra.cap = A.physicalBoard ∧ Rb.cap = B.physicalBoard ∧
      (∀ i : Seat, (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
        (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Ra.zero.rows = Ra.live.rows.erase a ∧ Ra.zero.cols = Ra.live.cols.erase b.rev ∧
      (∀ i : Seat, (i ∈ Rb.live.rows ↔ (i.val : ℤ) ∈ betaX (rotate U)) ∧
        (i ∈ Rb.live.cols ↔ (i.val : ℤ) ∈ betaY (rotate U))) ∧
      Rb.zero.rows = Rb.live.rows.erase b ∧ Rb.zero.cols = Rb.live.cols.erase a.rev := by
  have hUr : IsConnectedSkew (rotate U) := isConnectedSkew_rotate hU
  have hUrw : span (rotate U) = w := span_rotate.trans hUw
  have hα' : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate U)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hU hUr (cellSchur_rotate U).symm)
  have hcA := ordinary_one_tail_reference_center A hU hUw α hα
    (OneTailClosedFlags.ofSpan U hU hUw) a ha
  have hcB := ordinary_one_tail_reference_center B hUr hUrw α hα'
    (OneTailClosedFlags.ofSpan (rotate U) hUr hUrw) b hb
  have hn' : ¬ OrdinaryZeroSpans (rotate U) (b.val : ℤ) ((w : ℤ) - a.val) := by
    intro h
    apply hn
    have h2 := ordinaryZeroSpans_rotate hUr h
    rw [SkewGluing.rotate_rotate] at h2
    have e1 : (span (rotate U) : ℤ) - ((w : ℤ) - a.val) = a.val := by rw [hUrw]; ring
    have e2 : (span (rotate U) : ℤ) - b.val = (w : ℤ) - b.val := by rw [hUrw]
    rwa [e1, e2] at h2
  have hc0 : ∀ D : Diagram, ∀ (U' : Diagram),
      (∀ i : Seat, PowerSeries.coeff i.val (ordinaryMappedCapCenter D w α) =
        PowerSeries.coeff i.val (SkewAreaInduction.cellPhysicalCoframe U' : PowerSeries
          PhysicalCoframeField)) →
      PowerSeries.constantCoeff (ordinaryMappedCapCenter D w α) = 1 := by
    intro D U' h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have := h ⟨0, Nat.succ_pos w⟩
    rw [Fin.val_mk] at this
    rw [this, Polynomial.coeff_coe]
    exact SkewAreaInduction.cellPhysicalCoframe_coeff_zero _
  obtain ⟨Ra, V, Z, hRs, hRt, hRlive, hRzero, hRleft, hRcenter, hRslope, hRg, hRcap, hV, hZr, hZc⟩ :=
    actual_cap_reading_data' hU hUw hw A B cH a b ha hb hn α hα (ordinaryMappedCapCenter (rotate H) w α)
      hcB (hc0 _ _ hcB)
  have hcA' : ∀ i : Seat, PowerSeries.coeff i.val (ordinaryMappedCapCenter H w α) =
      PowerSeries.coeff i.val (SkewAreaInduction.cellPhysicalCoframe (rotate (rotate U)) :
        PowerSeries PhysicalCoframeField) := by
    intro i
    rw [SkewGluing.rotate_rotate]
    exact hcA i
  obtain ⟨Rb, V', Z', hRs', hRt', hRlive', hRzero', hRleft', hRcenter', hRslope', hRg', hRcap', hV',
      hZr', hZc'⟩ := actual_cap_reading_data_gen' (SkewGluing.rotate_rotate (D := H)).symm
    (SkewGluing.rotate_rotate (D := U)).symm hUr hUrw hw B A cHr b a hb hU hUw ha hn' α hα'
    (ordinaryMappedCapCenter H w α) hcA' (hc0 _ _ hcA)
  have hlive : ordinaryCapTurn V'.physicalInverse = V.physicalInverse := by
    apply turn_identity_of_flags V V'
    · intro i
      rw [(hV' i).1, SkewRibbonPeriod.mem_betaX_rotate hU, hUw, ← rev_val_int, ← (hV _).2]
    · intro i
      rw [(hV' i).2, SkewRibbonPeriod.mem_betaY_rotate hU, hUw, ← rev_val_int, ← (hV _).1]
  have hzero : ordinaryCapTurn Z'.physicalInverse = Z.physicalInverse := by
    apply turn_identity_of_flags Z Z'
    · intro i
      rw [hZr', hZc, Finset.mem_erase, Finset.mem_erase, (hV' i).1,
        SkewRibbonPeriod.mem_betaX_rotate hU, hUw, ← rev_val_int, ← (hV _).2]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by simpa using congrArg Fin.rev h), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by rw [h]), h2⟩
    · intro i
      rw [hZc', hZr, Finset.mem_erase, Finset.mem_erase, (hV' i).2,
        SkewRibbonPeriod.mem_betaY_rotate hU, hUw, ← rev_val_int, ← (hV _).1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by simpa using congrArg Fin.rev h), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by rw [h, Fin.rev_rev]), h2⟩
  have hquad : ∀ n ≤ w, PowerSeries.coeff n (ordinaryMappedCapSlope H w *
      ordinaryMappedCapSlope (rotate H) w) = 0 := by
    subst hwd
    exact (ordinary_one_tail_original_reference_products hχ hW hHH hI hH hEq hph hshort α).2.2.2.1
  refine ⟨Ra, Rb, hRs, hRs', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRcenter, hRslope, hRcenter', hRslope', hRg, hRg', hRcap, hRcap', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRleft, hRcenter']
  · rw [hRleft', hRcenter]
  · rw [hRslope, hRslope']; exact hquad
  · rw [hRslope, hRslope', mul_comm]; exact hquad
  · rw [hRlive', hRlive]; exact hlive
  · rw [hRzero', hRzero]; exact hzero
  · rw [hRlive', hRlive, ← hlive, ordinaryCapTurn_involutive]
  · rw [hRzero', hRzero, ← hzero, ordinaryCapTurn_involutive]
  · rw [hRlive]; exact hV
  · rw [hRzero, hRlive]; exact hZr
  · rw [hRzero, hRlive]; exact hZc
  · rw [hRlive']; exact hV'
  · rw [hRzero', hRlive']; exact hZr'
  · rw [hRzero', hRlive']; exact hZc'

/-- **The paired native readings of the source, with their gauges and board flags.** -/
theorem source_paired_readings_data {χ : Chart} {N : ℕ} {s₀ : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s₀ 0)
    (hshort : s₀ < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∃ Ra Rb : OrdinaryBalancedReading (rawBeforePole χ.ω.width) (ordinaryBalancedRaw χ.ω.width α),
      Rb.s = Fin.last χ.ω.width ∧ Ra.left = Rb.center ∧ Rb.left = Ra.center ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Ra.slope * Rb.slope) = 0) ∧
      (∀ n ≤ χ.ω.width, PowerSeries.coeff n (Rb.slope * Ra.slope) = 0) ∧
      ordinaryCapTurn Rb.live.physicalInverse = Ra.live.physicalInverse ∧
      ordinaryCapTurn Rb.zero.physicalInverse = Ra.zero.physicalInverse ∧
      Ra.center = ordinaryMappedCapCenter (χ.ω.compose χ.D) χ.ω.width α ∧
      Ra.slope = ordinaryMappedCapSlope (χ.ω.compose χ.D) χ.ω.width ∧
      Rb.center = ordinaryMappedCapCenter (rotate (χ.ω.compose χ.D)) χ.ω.width α ∧
      Rb.slope = ordinaryMappedCapSlope (rotate (χ.ω.compose χ.D)) χ.ω.width ∧
      Ra.gauge = ordinaryMarkedCapUnit (χ.ω.compose χ.D) χ.ω.width hc₀ ∧
      Rb.gauge = ordinaryMarkedCapUnit (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁ ∧
      Ra.cap = (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀).physicalBoard ∧
      Rb.cap = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁).physicalBoard ∧
      ∃ a : Fin (χ.ω.width + 1), (a.val : ℤ) = s₀ ∧ Ra.s = a ∧
        (∀ i : Fin (χ.ω.width + 1), (i ∈ Ra.live.rows ↔ (i.val : ℤ) ∈ betaX χ.ω.W) ∧
          (i ∈ Ra.live.cols ↔ (i.val : ℤ) ∈ betaY χ.ω.W)) ∧
        Ra.zero.rows = Ra.live.rows.erase a ∧ Ra.zero.cols = Ra.live.cols.erase 0 ∧
        (∀ i : Fin (χ.ω.width + 1), (i ∈ Rb.live.rows ↔ (i.val : ℤ) ∈ betaX (rotate χ.ω.W)) ∧
          (i ∈ Rb.live.cols ↔ (i.val : ℤ) ∈ betaY (rotate χ.ω.W))) ∧
        Rb.zero.rows = Rb.live.rows.erase (Fin.last χ.ω.width) ∧
        Rb.zero.cols = Rb.live.cols.erase a.rev := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hw : 0 < χ.ω.width := by
    have h : (1 : ℤ) ≤ (χ.ω.width : ℤ) := hω.width_pos
    omega
  obtain ⟨a, ha0, h₀, h₁, -, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp hD hph hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁)
  have hn : ¬ OrdinaryZeroSpans χ.ω.W (a.val : ℤ)
      ((χ.ω.width : ℤ) - (Fin.last χ.ω.width).val) := by
    apply ordinary_zero_not_spanning_of_extreme
    right
    simp
  obtain ⟨Ra, Rb, h⟩ := paired_readings_exist' (F := χ.ω.compose χ.D) (H := χ.ω.compose χ.D)
    (U := χ.ω.W) (χ := χ) (s := s₀) hχ hW hHH hI (isConnectedSkew_of_isSourceMinimal hχ) rfl hph
    hshort rfl hWc rfl hw (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁) hc₀ hc₁ a (Fin.last _) h₀ h₁
    hn α hα
  obtain ⟨hRa, hRb, hl, hr, hq1, hq2, hRL, hRZ, -, -, hRc, hRsl, hRc', hRsl', hg, hg', hcap, hcap',
    hV, hZr, hZc, hV', hZr', hZc'⟩ := h
  refine ⟨Ra, Rb, hRb, hl, hr, hq1, hq2, hRL, hRZ, hRc, hRsl, hRc', hRsl', hg, hg', hcap, hcap', a,
    ha0, hRa, hV, hZr, ?_, hV', hZr', ?_⟩
  · rw [hZc]; simp
  · rw [hZc']

end SkewRestorationBash
