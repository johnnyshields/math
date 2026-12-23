/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPaired

/-!
# The paired native readings, with the cap board and gauge named

The readings of `paired_readings_exist` are built from the actual caps; these versions record that
each reading's cap board is the physical board of its actual cap and its gauge is the marked cap
unit of the cut.  The proofs are copies of the originals with two further equations that hold by
construction.
-/

-- TODO-COPIED: `actual_cap_reading_data`, `actual_cap_reading_data_gen` and
-- `paired_readings_exist` of `RibbonOrdinaryAsymPaired.lean`, with two further conclusions.

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)
open SkewRibbonPeriod (betaX betaY)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)

/-- The forward reading with its data: its left series is a prescribed series with the coefficients
of the opposite coframe. -/
theorem actual_cap_reading_data_cap {H U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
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
      (∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
        (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Z.rows = V.rows.erase a ∧ Z.cols = V.cols.erase b.rev ∧
      R.cap = A.physicalBoard ∧ R.gauge = ordinaryMarkedCapUnit H w cH := by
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
    hres' (by rw [hT]; exact hborder) hzero, V, Z, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hV,
    hflags.zero_rows, hflags.zero_cols, rfl, rfl⟩

/-- The data lemma with the second cap and overlap given up to equations. -/
theorem actual_cap_reading_data_gen_cap {H U H₂ U₂ : Diagram} (eH : H₂ = rotate H)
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
      (∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
        (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      Z.rows = V.rows.erase a ∧ Z.cols = V.cols.erase b.rev ∧
      R.cap = A.physicalBoard ∧ R.gauge = ordinaryMarkedCapUnit H w cH := by
  subst eH eU
  exact actual_cap_reading_data_cap hU hUw hw A B cH a b ha hb hn α hα Lc hLc hLc1

/-- The two native readings, paired. -/
theorem paired_readings_exist_cap {F H U : Diagram} {χ : Chart} {s : ℤ}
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
      Ra.cap = A.physicalBoard ∧ Ra.gauge = ordinaryMarkedCapUnit H w cH ∧
      Rb.cap = B.physicalBoard ∧ Rb.gauge = ordinaryMarkedCapUnit (rotate H) w cHr := by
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
  obtain ⟨Ra, V, Z, hRs, hRt, hRlive, hRzero, hRleft, hRcenter, hRslope, hV, hZr, hZc, hRcap, hRg⟩ :=
    actual_cap_reading_data_cap hU hUw hw A B cH a b ha hb hn α hα (ordinaryMappedCapCenter (rotate H) w α)
      hcB (hc0 _ _ hcB)
  have hcA' : ∀ i : Seat, PowerSeries.coeff i.val (ordinaryMappedCapCenter H w α) =
      PowerSeries.coeff i.val (SkewAreaInduction.cellPhysicalCoframe (rotate (rotate U)) :
        PowerSeries PhysicalCoframeField) := by
    intro i
    rw [SkewGluing.rotate_rotate]
    exact hcA i
  obtain ⟨Rb, V', Z', hRs', hRt', hRlive', hRzero', hRleft', hRcenter', hRslope', hV', hZr',
      hZc', hRcap', hRg'⟩ := actual_cap_reading_data_gen_cap (SkewGluing.rotate_rotate (D := H)).symm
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
  refine ⟨Ra, Rb, hRs, hRs', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRcenter, hRslope, hRcenter', hRslope', hRcap, hRg, hRcap', hRg'⟩
  · rw [hRleft, hRcenter']
  · rw [hRleft', hRcenter]
  · rw [hRslope, hRslope']; exact hquad
  · rw [hRslope, hRslope', mul_comm]; exact hquad
  · rw [hRlive', hRlive]; exact hlive
  · rw [hRzero', hRzero]; exact hzero
  · rw [hRlive', hRlive, ← hlive, ordinaryCapTurn_involutive]
  · rw [hRzero', hRzero, ← hzero, ordinaryCapTurn_involutive]

end SkewRestorationBash
