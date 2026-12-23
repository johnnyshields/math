/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymReading
import SkewRestorationBash.NonspanningZero
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists
import SkewRestorationBash.OrdinaryOneTailCapReturn

/-!
# The opposite reading

The native reading of the rotated diagram follows from the forward construction applied to the
rotated data, with the second cap transported along `rotate (rotate H) = H`.  The nonspanning
test for the rotated overlap is the half-turn of the original one.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)

-- TODO-COPIED: proofs of `betaX_eq_ordinaryFullRows` and `betaY_eq_ordinaryFullCols` in
-- `NonspanningZero.lean`, where they are private.
theorem asym_betaX_eq_fullRows {Z : Diagram} (hZ : IsConnectedSkew Z) :
    SkewRibbonPeriod.betaX Z = ordinaryFullRows Z := by
  ext i
  simp only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hZ, ordinaryFullRows,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]

theorem asym_betaY_eq_fullCols {Z : Diagram} (hZ : IsConnectedSkew Z) :
    SkewRibbonPeriod.betaY Z = ordinaryFullCols Z := by
  ext i
  simp only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hZ, ordinaryFullCols,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]

/-- Half-turn of the full row and column lists. -/
theorem fullRows_rotate_iff {Z : Diagram} (hZ : IsConnectedSkew Z) (x : ℤ) :
    x ∈ ordinaryFullRows (rotate Z) ↔ (span Z : ℤ) - x ∈ ordinaryFullCols Z := by
  rw [← asym_betaX_eq_fullRows (isConnectedSkew_rotate hZ), ← asym_betaY_eq_fullCols hZ,
    SkewRibbonPeriod.mem_betaX_rotate hZ]

theorem fullCols_rotate_iff {Z : Diagram} (hZ : IsConnectedSkew Z) (y : ℤ) :
    y ∈ ordinaryFullCols (rotate Z) ↔ (span Z : ℤ) - y ∈ ordinaryFullRows Z := by
  rw [← asym_betaY_eq_fullCols (isConnectedSkew_rotate hZ), ← asym_betaX_eq_fullRows hZ,
    SkewRibbonPeriod.mem_betaY_rotate hZ]

/-- The zero-spanning test is symmetric under the half-turn. -/
theorem ordinaryZeroSpans_rotate {W : Diagram} (hW : IsConnectedSkew W) {s t : ℤ}
    (h : OrdinaryZeroSpans W s t) :
    OrdinaryZeroSpans (rotate W) ((span W : ℤ) - t) ((span W : ℤ) - s) := by
  obtain ⟨Z, hZ, hspan, hr, hc⟩ := h
  refine ⟨rotate Z, isConnectedSkew_rotate hZ, by rw [span_rotate, span_rotate, hspan], ?_, ?_⟩
  · ext x
    rw [Finset.mem_erase, fullRows_rotate_iff hZ, hspan, fullRows_rotate_iff hW, hc,
      Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  · ext y
    rw [Finset.mem_erase, fullCols_rotate_iff hZ, hspan, fullCols_rotate_iff hW, hr,
      Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

/-- The forward reading lemma, with the second cap and the second overlap given up to an equation. -/
theorem actual_cap_reading_exists_gen {H U H₂ U₂ : Diagram} (eH : H₂ = rotate H)
    (eU : U₂ = rotate U) (hU : IsConnectedSkew U) (hUw : span U = w) (hw : 0 < w)
    (A : OneTailActualCap H w) (B : OneTailActualCap H₂ w)
    (cH : HasPhysicalSquareCutBefore H (w + 1)) (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hU₂ : IsConnectedSkew U₂) (hU₂w : span U₂ = w)
    (hb : (OneTailClosedFlags.ofSpan U₂ hU₂ hU₂w).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∃ R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α), R.s = a := by
  subst eH eU
  exact actual_cap_reading_exists hU hUw hw A B cH a b ha hb hn α hα

/-- The native reading of the rotated diagram, from the same data. -/
theorem actual_cap_opposite_reading_exists {H U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w) (hw : 0 < w) (A : OneTailActualCap H w)
    (B : OneTailActualCap (rotate H) w) (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hb : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val)) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∃ R : OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α), R.s = b := by
  have hUr : IsConnectedSkew (rotate U) := isConnectedSkew_rotate hU
  have hUrw : span (rotate U) = w := span_rotate.trans hUw
  have hn' : ¬ OrdinaryZeroSpans (rotate U) (b.val : ℤ) ((w : ℤ) - a.val) := by
    intro h
    apply hn
    have h2 := ordinaryZeroSpans_rotate hUr h
    rw [SkewGluing.rotate_rotate] at h2
    have e1 : (span (rotate U) : ℤ) - ((w : ℤ) - a.val) = a.val := by rw [hUrw]; ring
    have e2 : (span (rotate U) : ℤ) - b.val = (w : ℤ) - b.val := by rw [hUrw]
    rwa [e1, e2] at h2
  have hα' : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile (rotate U)).2 :=
    hα.trans (ordinary_one_tail_monic_of_whole hU hUr (cellSchur_rotate U).symm)
  exact actual_cap_reading_exists_gen (SkewGluing.rotate_rotate (D := H)).symm
    (SkewGluing.rotate_rotate (D := U)).symm hUr hUrw hw B A cHr b a hb hU hUw ha hn' α hα'

end SkewRestorationBash
