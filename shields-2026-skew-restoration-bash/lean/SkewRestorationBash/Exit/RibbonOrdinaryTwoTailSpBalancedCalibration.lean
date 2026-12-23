/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSpBothLiveMate
import SkewRestorationBash.Exit.MateOmitsRow
import SkewRestorationBash.Exit.MateFlagsRotate
import SkewRestorationBash.OrdinaryOneTailCapFlags

/-!
# The calibration of the mate at a pin live in both readings, spanning zero board

A pin where both source bits are live gives the two true caps of the mate and a connected overlap
\(U\) of the width of the mark, whose first and last windows delete one row and one column.  The
sector is the one of the asymmetric exit: the native zero board of the mark spans.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowSet colSet)

/-- **The calibration at a pin live in both readings.** -/
theorem tts_balanced_calibration {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hlf : ordinarySourceLiveBit χ.D j = true)
    (hlt : ordinarySourceLiveBit (rotate χ.D) j = true) :
    ∃ (U : Diagram), IsConnectedSkew U ∧ span U = χ.ω.width ∧ cellSchur χ.ω.W = cellSchur U ∧
      ∃ x y : ℤ, 0 < x ∧ x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
        OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y ∧
        ∀ k : ℕ, k ≤ χ.ω.width →
          Xw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw U (k : ℤ) ∧
            Yw H ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw U (k : ℤ) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  obtain ⟨m₀, m₁, U₀, U₁, hm, ⟨⟨hcols0, s0, hs0mem, -, hrows0⟩, ⟨hcols1, s1, hs1mem, -, hrows1⟩⟩,
      ⟨hU₀, hU₁, hcW₀, hcW₁, hsp₀, hsp₁, hsch₀, hsch₁, hwords₀, hwords₁⟩, hU₀', hU₁', hprof⟩ :=
    tts_mate_both_live_flags hχ hW hHH hI hH hs hph hTT hTT.1 hNF hNH α hα hj hjM hlf hlt hd₀ hd₁
  have hUs₀ : SkewCoframeRigidity.Coframe.span U₀ = χ.ω.width :=
    (betaRealize_span U₀ hU₀).symm.trans hsp₀
  have hUs₁ : SkewCoframeRigidity.Coframe.span U₁ = χ.ω.width :=
    (betaRealize_span U₁ hU₁).symm.trans hsp₁
  have hs0' : s0 ∈ insert (SkewCoframeRigidity.Coframe.span U₀) (rowSet U₀) := by
    rw [hUs₀]; exact hs0mem
  have hs1' : s1 ∈ insert (SkewCoframeRigidity.Coframe.span U₁) (rowSet U₁) := by
    rw [hUs₁]; exact hs1mem
  obtain ⟨-, hs0w⟩ := bounds_of_mem_insert_rowSet U₀ hs0'
  obtain ⟨-, hs1w⟩ := bounds_of_mem_insert_rowSet U₁ hs1'
  rw [hUs₀] at hs0w
  rw [hUs₁] at hs1w
  have ha₀ := omitsRow_of_cap_flags U₀ hU₀ hUs₀ (OneTailActualCap.ofCut H χ.ω.width hd₀)
    hrows0 hcols0 hs0mem hs0w hsp₀
  have ha₁ := omitsRow_of_cap_flags U₁ hU₁ hUs₁ (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
    hrows1 hcols1 hs1mem hs1w hsp₁
  have hsp₀' : span (rotate (betaRealize U₀ hU₀)) = χ.ω.width := span_rotate.trans hsp₀
  have hb := omitsRow_rotate_realize U₀ U₁ hU₀ hU₁ hUs₀ hprof hsp₁ hsp₀' ha₁
  have d : 0 < ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) :=
    mul_pos (by exact_mod_cast (by omega : 0 < span χ.D))
      (by exact_mod_cast (by omega : 0 < χ.ω.period.toNat))
  have hSize : (span H : ℤ) = ((span χ.D : ℕ) : ℤ) * (χ.ω.period.toNat : ℤ) + χ.ω.width := by
    have : span H = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [hNH]; exact hN
    exact_mod_cast this
  obtain ⟨hB₀, hBw, hC₀', hCw, -, -, hFirst, hLast⟩ :=
    ordinary_one_tail_end_words_of_calibrated_caps hH hcW₀ hNH hw hsp₀ d hSize hd₀ hd₁
      (OneTailActualCap.ofCut H χ.ω.width hd₀) (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁)
      (OneTailClosedFlags.ofSpan (betaRealize U₀ hU₀) (betaRealize_connected U₀ hU₀) hsp₀)
      (OneTailClosedFlags.ofSpan (rotate (betaRealize U₀ hU₀))
        (isConnectedSkew_rotate (betaRealize_connected U₀ hU₀)) hsp₀')
      ⟨s0, by omega⟩ ⟨s1, by omega⟩ ha₀ hb
  refine ⟨betaRealize U₀ hU₀, hcW₀, hsp₀, hsch₀.symm, _, _, hB₀, hBw, hC₀', hCw, ⟨hFirst, ?_⟩,
    hwords₀⟩
  simpa [mul_comm] using hLast

end SkewRestorationBash
