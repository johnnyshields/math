/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteCaps
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.OrdinaryOneTailBootstrap
import SkewRestorationBash.Exit.TwoTailReadingsCap

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/LiveSiteCaps.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# The calibrated caps of a mate, from the flags of its two actual caps

The calibrated overlap `U` of the mate, with its two omitted slots, carries the end words of the
mate, the calibration of the caps against the source, and the nonspanning conclusion.  Here they are
derived from the omitted-row flags of the two actual caps of the mate alone, with no asymmetry of
the source: the flags are those of `tt_mate_sector_readings_cap`.

Sorry-free.
-/

-- TODO-COPIED: `calibrated_slot_labels` and the tail of `ordinary_one_tail_calibrated_original_at_witness`, which takes the
-- same flags from an asymmetric single-corner pair.

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Caps

private noncomputable def live_slot_labels {w : ℕ} {H U : Diagram} (hU : IsConnectedSkew U)
    (hw : span U = w) (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (C : OneTailClosedFlags U w) (C' : OneTailClosedFlags (rotate U) w)
    (a b : Fin (w + 1)) (ha : C.OmitsRow A.physicalBoard a) (hb : C'.OmitsRow B.physicalBoard b) :
    OrdinarySourceCapLabels H U (a.val : ℤ) ((w : ℤ) - b.val) := by
  subst w
  exact ordinary_one_tail_actual_labels_of_omits hU A B C C' a b ha hb

/-- **The calibrated caps of the mate, from its omitted-row flags.** -/
theorem tt_calibrated_caps_of_mate_flags {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hH : IsConnectedSkew H) (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t) (hshort : s < χ.ω.widthZ)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (α : markedCapLowerField χ.ω.width)
    (hMono : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (U : Diagram) (hU : IsConnectedSkew U) (hUw : span U = χ.ω.width)
    (a b : Fin (χ.ω.width + 1))
    (hB : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow
      (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard a)
    (hC : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard b)
    (hUm : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile U).2) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    let x := (a.val : ℤ)
    let y := (w : ℤ) - b.val
    cellSchur χ.ω.W = cellSchur U ∧
      x - y = s - t ∧ 0 < x ∧ x ≤ w ∧ 0 ≤ y ∧ y < w ∧
      ¬ OrdinaryZeroSpans U x y ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U k - (if k = x then 1 else 0) ∧ Yw H k = Yw U k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H ((M : ℤ) * p + k) = Xw U k ∧
          Yw H ((M : ℤ) * p + k) = Yw U k - (if k = y then 1 else 0)) := by
  intro M p w
  let F := χ.ω.compose χ.D
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc := hω.nonemptyMark.2.1
  have hper : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨hM, hw, hp, _, hSpanH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hN : N + 1 = M * p + w := by
    have : span (χ.ω.compose χ.D) = M * p + w := by
      have := (ordinary_one_tail_original_grid hχ hW hI hH hEq).2.2.2.1
      exact this
    omega
  have hc₀ : HasPhysicalSquareCutBefore F (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hc₁ : HasPhysicalSquareCutBefore (rotate F) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  obtain ⟨a₀, b₀, ha, hb₀, h₀, h₁, _, _⟩ := two_tail_source_cap_flags hω hHH hper hχ.1.1 hph hTT.2.1 hNF
    (OneTailActualCap.ofCut F w hc₀) (OneTailActualCap.ofCut (rotate F) w hc₁)
  let C := OneTailClosedFlags.ofSpan χ.ω.W hWc rfl
  let C' := OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc) span_rotate
  have hWU := ordinary_no_tail_same_monic_schur hWc hU (hMono.symm.trans hUm)
  let U₀ := OneTailClosedFlags.ofSpan U hU hUw
  let U₁ := OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU) (span_rotate.trans hUw)
  have hCap := ordinary_one_tail_original_true_cap_pair hF hH hEq hNF hNH hN hp hM
    cF cFr cH cHr (OneTailActualCap.ofCut F w hc₀) (OneTailActualCap.ofCut (rotate F) w hc₁)
    (OneTailActualCap.ofCut H w hd₀) (OneTailActualCap.ofCut (rotate H) w hd₁)
  have hx : 0 < a₀.val := by
    have h := hph.1
    omega
  have hWeight := two_tail_contacts_of_literal_caps hWc hU hWU C C' U₀ U₁
    (OneTailActualCap.ofCut F w hc₀).physicalBoard
    (OneTailActualCap.ofCut (rotate F) w hc₁).physicalBoard
    (OneTailActualCap.ofCut H w hd₀).physicalBoard
    (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard
    a₀ a b b₀ h₀ h₁ hB hC hCap
  have d : 0 < (M : ℤ) * p := mul_pos (by omega) (by omega)
  have hSize : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hSpanH
  obtain ⟨hB₀, hBw, hC₀', hCw, hBr, hCc, hFirst, hLast⟩ :=
    ordinary_one_tail_end_words_of_calibrated_caps hH hU hNH hw hUw d hSize hd₀ hd₁
      (OneTailActualCap.ofCut H w hd₀) (OneTailActualCap.ofCut (rotate H) w hd₁) U₀ U₁ a b hB hC
  have hRows : (a.val : ℤ) ∈ ordinaryFullRows U := by
    simpa only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.mem_xi_iff_word hU,
      ordinaryFullRows, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI] using hBr
  have hCols : ((w : ℤ) - b.val) ∈ ordinaryFullCols U := by
    simpa only [SkewRibbonPeriod.betaY, SkewRibbonPeriod.mem_zeta_iff_word hU,
      ordinaryFullCols, Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC] using hCc
  have hLabels := live_slot_labels hU hUw (OneTailActualCap.ofCut H w hd₀)
    (OneTailActualCap.ofCut (rotate H) w hd₁) U₀ U₁ a b hB hC
  have hZero := two_tail_calibrated_zero_nonspanning hχ hW hHH hI hH hU hEq
    hph hshort hTT.2.1 hTT.2.2 hUw hRows hCols hLabels
  exact ⟨hWU, by have := hWeight.1; omega, hB₀, hBw, hC₀', hCw, hZero, hFirst, hLast⟩

end Caps

end SkewRestorationBash
