/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveSourcePair
import SkewRestorationBash.Exit.MixedLiveMatePlaced
import SkewRestorationBash.Exit.MixedLiveChartWords
import SkewRestorationBash.Exit.MixedAllLiveExit

/-!
# The branch data of a live pin, from an all-live chart

The binders of `mixed_live_pin_branch_data_flags` that concern the two source reads, the mate
reads, the cuts, the pair identity, the words and the monic root are produced from a chart of
the all-live shape and a pin: the source windows are the mark (forward) and its half-turn
(turned), the mate windows carry a connected copy of the mark's prime (`mixed_live_mate_corner`),
the cuts come from the grid, the pair identity from the original band pair, and the root from
the intrinsic anchor.  The mate caps are the only input.

Sorry-free.
-/

open scoped Matrix Polynomial
open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (span)

section PinChart

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding
local notation "incl" => algebraMap (markedCapLowerField w) PhysicalCoframeField

/-- **The branch data of a live pin, from the chart.**  Every binder of
`mixed_live_pin_branch_data_flags` that concerns the sources, the cuts, the pair identity, the
words and the monic root is produced from a chart of the all-live shape and a pin; the mate caps
`A σ` are the only input. -/
theorem mixed_live_pin_branch_data_of_chart {N : ℕ} {F H W : Diagram} {χ : Chart}
    (hwid : χ.ω.width = w) (hF₀ : F = χ.ω.compose χ.D) (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hWd : χ.ω.W = W) (hP : MixedAllLiveShape χ)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (A : ∀ σ : Bool, OneTailActualCap (if σ then rotate H else H) w) :
    ∃ (U' : Bool → Diagram) (α : Low), (∀ σ, IsConnectedSkew (U' σ)) ∧
      (∀ σ, span (U' σ) = w) ∧ (∀ σ, cellSchur (U' σ) = cellSchur W) ∧
      noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2 ∧
    ∃ (S : PowerSeries Low)
      (E : Bool → SkewCofactorIndependence.BetaDiagram ((cellProfile W).1 + 1))
      (R : Bool → PowerSeries Low) (Fpair : Matrix Seat Seat PhysicalCoframeField)
      (Hhead : Bool → Matrix Seat Seat PhysicalCoframeField) (v : Bool → PowerSeries Low),
      (∀ σ, (E σ).Connected) ∧ (∀ σ, span (E σ) = w) ∧ PowerSeries.constantCoeff S = 1 ∧
      (∀ σ (i : Seat), incl (PowerSeries.coeff i.val (R σ)) =
        (physicalCoframe (E σ)).coeff i.val) ∧
      Fpair = Hhead false + Hhead true ∧
      HasClearedLiveMatrix (markedCapRawEval w) α Fpair
        (-(coframeTensor w 1 S + coframeTensor w 1 S)) ∧
      (∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (Hhead σ)
        (-coframeTensor w ((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ :
          PowerSeries Low) * R σ) (v σ))) ∧
      (∀ σ, PowerSeries.constantCoeff (v σ) = 1) ∧
      (∀ σ, PowerSeries.trunc (w + 1)
        (((↑(liveCapGaugeResidue α (A σ).lowerInverse (A σ).no_zero)⁻¹ : PowerSeries Low) *
          R σ) * v σ) = PowerSeries.trunc (w + 1) S) ∧
      (∀ σ, (∀ x : ℕ, x ∈ insert w (SkewCoframeRigidity.Coframe.rowSet (E σ)) ↔
          (x : ℤ) ∈ SkewRibbonPeriod.betaX (U' σ)) ∧
        (∀ y : ℕ, y ∈ insert 0 (SkewCoframeRigidity.Coframe.colSet (E σ)) ↔
          (y : ℤ) ∈ SkewRibbonPeriod.betaY (U' σ))) := by
  subst hwid
  subst hF₀
  subst hWd
  classical
  obtain ⟨hcase, h3, hall⟩ := hP
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hSF
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hspF
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have hωLN : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωLN.nonemptyMark.2.1
  have hbit : ordinarySourceLiveBit χ.D j = true := hall j hj hjM
  have hbit' : ordinarySourceLiveBit χ.D (span χ.D - j : ℕ) = true :=
    hall _ (by omega) (by omega)
  have hJ : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := tts_band_bound hN' hpw hjM
  have hU := fun σ : Bool => mixed_live_mate_corner hχ hW hcase hI hph hF hNF hH hs hNH hj hjM
    hbit hbit' hJ σ
  choose U' hU'c hrest using hU
  have hU'sp : ∀ σ, span (U' σ) = χ.ω.width := fun σ => (hrest σ).1
  have hU'S : ∀ σ, cellSchur (U' σ) = cellSchur χ.ω.W := fun σ => (hrest σ).2.1
  have hU'w := fun σ => (hrest σ).2.2.1
  have hQ : (cellProfile χ.ω.W).2.xi 0 = (χ.ω.width : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hWc]; rfl
  obtain ⟨α, hα⟩ : ∃ α : markedCapLowerField χ.ω.width,
      noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2 :=
    ⟨_, (ordinary_no_tail_intrinsic_anchor (cellProfile χ.ω.W).2 hQ hw0).2⟩
  have hspW : span χ.ω.W = χ.ω.width := rfl
  have hspWr : span (rotate χ.ω.W) = χ.ω.width := span_rotate
  have hcapF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcapFr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hcapH : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcapHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hjc : ∀ (G : Diagram) (cG : OrdinaryRibbonGridCuts G (span χ.D) χ.ω.period.toNat χ.ω.width)
      (hc0 : HasPhysicalSquareCutBefore G (χ.ω.width + 1)),
      TtsPinCuts G χ.ω.period.toNat χ.ω.width j := fun G cG hc0 =>
    ⟨hc0, cG.1 j hj hjM.le, by simpa only [Nat.add_assoc] using cG.2 j hjM⟩
  have hDsC : ∀ σ : Bool, IsConnectedSkew (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
    | false => hF
    | true => isConnectedSkew_rotate hF
  have hDC : ∀ σ : Bool, IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram
    | false => hH
    | true => isConnectedSkew_rotate hH
  have cutsS : ∀ σ : Bool,
      TtsPinCuts (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram χ.ω.period.toNat
        χ.ω.width j
    | false => hjc _ cF hcapF
    | true => hjc _ cFr hcapFr
  have cuts : ∀ σ : Bool,
      TtsPinCuts (oneTailOriginalRead H hH hNH σ).diagram χ.ω.period.toNat χ.ω.width j
    | false => hjc _ cH hcapH
    | true => hjc _ cHr hcapHr
  let capS : ∀ σ : Bool, OneTailActualCap
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram χ.ω.width
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcapF
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcapFr
  let US : Bool → Diagram := fun σ => if σ then rotate χ.ω.W else χ.ω.W
  have hUS : ∀ σ, IsConnectedSkew (US σ)
    | false => hWc
    | true => isConnectedSkew_rotate hWc
  have hspUS : ∀ σ, span (US σ) = χ.ω.width
    | false => hspW
    | true => hspWr
  have hSS : ∀ σ, cellSchur (US σ) = cellSchur χ.ω.W
    | false => rfl
    | true => cellSchur_rotate _
  have hwordS : ∀ σ (k : ℕ), k ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (US σ) k ∧
        Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
          ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (US σ) k
    | false, k, hk => mixed_live_window_words hχ hW hcase hI hph hF hspF hj hjM hbit hk
    | true, k, hk => mixed_live_turned_window_words hχ hW hcase hI hph hF hspF hj hjM hbit' hk
  have hbitW : ∀ k : ℕ, k ≤ χ.ω.width → Xw χ.ω.W k = 0 ∨ Xw χ.ω.W k = 1 := fun k hk =>
    Xw_bit hWc (by positivity) (by rw [hspW]; exact_mod_cast hk)
  have hcapX : ∀ σ (x : ℕ), 1 ≤ x → x ≤ χ.ω.width →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (x : ℤ) = 1 →
      Xw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
    | false, x, h1, h2, h => by
      have hcw := (mixed_live_cap_words hχ hW hcase hph rfl h2).1
      have hww := (mixed_live_window_words hχ hW hcase hI hph hF hspF hj hjM hbit h2).1
      change Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x : ℕ) : ℤ) = 1
      change Xw (χ.ω.compose χ.D) (x : ℤ) = 1 at h
      rw [hww]
      rw [hcw] at h
      have hb := hbitW x h2
      by_cases hxs : (x : ℤ) = s
      · rw [ite_eq_left hxs] at h
        omega
      · rw [ite_eq_right hxs] at h
        omega
    | true, x, h1, h2, h => mixed_live_turned_capX hχ hW hcase hph hF rfl hspF hj hjM h2 h
  have hcapY : ∀ σ (y : ℕ), 1 ≤ y → y ≤ χ.ω.width →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram
        ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 →
      Yw (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ).diagram (y : ℤ) = 1
    | false, y, h1, h2, h => by
      have hcw := (mixed_live_cap_words hχ hW hcase hph rfl h2).2
      have hww := (mixed_live_window_words hχ hW hcase hI hph hF hspF hj hjM hbit h2).2
      change Yw (χ.ω.compose χ.D) (y : ℤ) = 1
      change Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + y : ℕ) : ℤ) = 1 at h
      rw [hww] at h
      rw [hcw]
      exact h
    | true, y, h1, h2, h => mixed_live_turned_capY hχ hW hcase hI hph hF rfl hspF hj hjM hbit' h2 h
  have hband := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hpw hjM
  refine ⟨U', α, hU'c, hU'sp, hU'S, hα, ?_⟩
  exact mixed_live_pin_branch_data_flags (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
    (oneTailOriginalRead H hH hNH)
    hDsC hDC hN' hw0 hpw hj hjM cutsS cuts capS
    (Dg := fun σ => if σ then rotate H else H) (fun σ => by cases σ <;> rfl) A hUS hU'c hWc hspUS
    hU'sp hspW hSS hU'S hwordS hU'w hcapX hcapY α hα hband

end PinChart

end SkewRestorationBash
