/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitTrailSource
import SkewRestorationBash.Exit.TwoTailSplitTrailWords
import SkewRestorationBash.Exit.TwoTailSplitTrailCuts
import SkewRestorationBash.Exit.TwoTailSplitFlagsOuter

/-!
# The trailing block of the pin window agrees with the cap at equal end spans and primes

For equal end spans and equal end primes, the pin-1 window of each mate reading, on the trailing
end block `[c, w]`, has the rows and columns of the same reading's cap.  The reference is the
source: its windows at offset `c` (the cap) and at offset `p + c` (the first interior pin) are the
same matrix in each reading, and its two readings have the same two-sided residue at the root of
the end monic, because the cap gauge of each reading is the right coframe of its leading board and
the leading board of one reading is the half-turn of the trailing board of the other.  The mate
windows add to the source windows at each offset, so the doubled residue is polarized and each
mate pole has the reference output at both offsets; the board of a connected pole is determined by
its output.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- **The trailing block of the pin-1 window of each mate reading has the flags of the cap.**
For `c ≤ x ≤ width`, a position of the window is a proper row (column) of the reading exactly when
the position `x` of the cap is. -/
def TtsEqTrailFlags : Prop :=
  ∀ (H : Diagram) (χ : Chart) (N : ℕ) (s t : ℤ),
    χ.IsSourceMinimal (χ.ω.compose χ.D) → χ.ω.W.Nonempty → χ.ω.case = .a →
    SkewRibbonPeriod.interior χ.D = ∅ → ∀ (hH : IsConnectedSkew H),
    cellSchur (χ.ω.compose χ.D) = cellSchur H → χ.ω.IsPhases s t → TwoTailSector χ.ω s t →
    span (χ.ω.compose χ.D) = N + 1 → ∀ (hNH : span H = N + 1),
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false) →
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit (rotate χ.D) j = false) →
    ∀ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf →
    BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)
      ct →
    t < (cf.val : ℤ) → (χ.ω.width : ℤ) - s < ct.val → cf.val = ct.val →
    TtsSplitCuts χ cf ct →
    (¬ ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val) →
    ∀ (σ : Bool) (x : ℕ), cf.val ≤ x → x ≤ χ.ω.width →
      (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1) ∧
      (Yw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Yw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)

/-- Two windows of an original read with the words of one connected board and the cuts around
them are the same matrix. -/
theorem tts_window_eq_of_words {n a a' w : ℕ} (D : NoTailRead n) (hD : IsConnectedSkew D.diagram)
    (ha : 0 < a) (ha' : 0 < a') (h : a + (w + 1) ≤ n + 1) (h' : a' + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    (c₀' : HasPhysicalSquareCutBefore D.diagram a')
    (c₁' : HasPhysicalSquareCutBefore D.diagram (a' + (w + 1)))
    {U : Diagram} (hU : IsConnectedSkew U) (hspan : span U = w)
    (hword : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k)
    (hword' : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a' + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a' + k : ℕ) : ℤ) = Yw U k) :
    D.Q.submatrix (strideWindow h) (strideWindow h) =
      D.Q.submatrix (strideWindow h') (strideWindow h') := by
  have hU' : (cellProfile U).2.xi 0 = (w : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hspan]
  have e1 := ordinary_no_tail_actual_panel_inverse D hD ha h c₀ c₁ hU hspan hU' hword
  have e2 := ordinary_no_tail_actual_panel_inverse D hD ha' h' c₀' c₁' hU hspan hU' hword'
  exact e1.trans e2.symm

/-- Equal boards have the same rows and columns as sets. -/
theorem tts_range_eq_of_heq {r s : ℕ} {D : BetaDiagram (r + 1)} {E : BetaDiagram (s + 1)}
    (h : r = s) (hDE : HEq D E) :
    Set.range D.row = Set.range E.row ∧ Set.range D.col = Set.range E.col := by
  subst h
  cases eq_of_heq hDE
  exact ⟨rfl, rfl⟩

/-- Two series with the same coframe coefficients through degree `w` have the same truncation. -/
theorem tts_trunc_eq_of_incl {w : ℕ} {x y : PowerSeries (markedCapLowerField w)}
    (h : ∀ k : ℕ, k ≤ w → algebraMap (markedCapLowerField w) PhysicalCoframeField
      (PowerSeries.coeff k x) = algebraMap (markedCapLowerField w) PhysicalCoframeField
        (PowerSeries.coeff k y)) :
    PowerSeries.trunc (w + 1) x = PowerSeries.trunc (w + 1) y := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · simp only [PowerSeries.coeff_trunc, ite_eq_left hk]
    exact (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
      (h k (by omega))
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

set_option maxHeartbeats 3200000 in
-- The proof opens the end components, the reader starts, the cuts and both poles in one context.
/-- **The trailing block of the pin-1 window of each mate reading has the flags of the cap.** -/
theorem tts_EqTrailFlags : TtsEqTrailFlags := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts hnd
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  have hnd' : ¬ TtsEndDistinct χ hF hNF cf.val := fun hd => hnd (fun _ _ => hd)
  obtain ⟨b, a, hf, hl, htb, hbs, hba, haw, DL, DR, hDL, hDR, hspL, hspR, hXL, hYL, hXR, hYR,
      hfwd, htrn⟩ := tts_end_beta_flags hχ hW hHH hph ht0 hs0 hnon
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut
  let Bc := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr
  obtain ⟨b1, a1, hf1, hl1, -, -, -, c1, hc1, hR1⟩ :=
    tts_split_readerStart hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  obtain ⟨b2, a2, hf2, hl2, -, -, -, -, c2, hc2, hR2⟩ :=
    tts_split_readerStart_turned hχ hW hHH hph ht0 hs0 hnon hNF A Bc
  have ec1 : c1 = cf := readerStart_unique hR1 hcf
  have ec2 : c2 = ct := readerStart_unique hR2 hct
  have ea : a1 = a := placedWeak_first_unique hl1 hl
  have eb : b2 = b := placedWeak_last_unique hf2 hf
  have hcfa : (cf.val : ℤ) = a := by rw [← ec1, hc1, ea]
  have hctb : (ct.val : ℤ) = (span χ.ω.W : ℤ) - b := by rw [← ec2, hc2, eb]; rfl
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hab : a = (χ.ω.width : ℤ) - b := by omega
  have hb0 : 0 ≤ b := hf.ordered
  have hsch : cellSchur DL = cellSchur DR :=
    tts_cellSchur_end_eq_of_not_distinct hDL hDR (by omega) (by omega) hspR hfwd htrn
      (by omega) (by omega) hnd' hspL
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨b', a', hf', hl', -, -, -, hmc⟩ :=
    tts_split_mate_cuts hχ hW hHH hph ht0 hs0 hnon hNF hF hH hs hcut hcutr
  have e1 : b' = b := placedWeak_last_unique hf' hf
  have e2 : a' = a := placedWeak_first_unique hl' hl
  rw [e1, e2] at hmc
  obtain ⟨hd₀, hd₁⟩ := hmc hab
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hBpos : 0 < b.toNat := by omega
  have hBw : b.toNat ≤ χ.ω.width := by omega
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hcfN : cf.val = a.toNat := by omega
  have hctN : ct.val = a.toNat := by omega
  have hwab : χ.ω.width = a.toNat + b.toNat := by omega
  have hNsp : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hSF
  have hspLN : span DL = b.toNat := by omega
  have hspRN : span DR = b.toNat := by omega
  have hrDL := isConnectedSkew_rotate hDL
  have hrDR := isConnectedSkew_rotate hDR
  obtain ⟨αf, Sf, St, ρ, hα, hSf, hSt, hρ0, hρk, hresid, -, -, cutsF, cutsFr⟩ :=
    tts_split_source_residue_of hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hNF hf hl htb hba haw hDL
      hDR hspL hspR hXL hYL hXR hYR hab hsch
  obtain ⟨W1, W2, W3, W4, W5, W6⟩ := tts_split_trail_words hχ hW hHH hI hph ht0 hs0 hz0 hM hf
    htb hbs hba haw hDL hDR hspL hspR hXL hYL hXR hYR hab
  -- the cuts of the source and of the mate
  have cutAF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) a.toNat := by
    rw [← hcfN]
    exact physical_cut_of_bal A hcut (by omega) hcf.bal0
  have cutAT : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) a.toNat := by
    rw [← hctN]
    exact physical_cut_of_bal Bc hcutr (by omega) hct.bal0
  obtain ⟨b3, a3, hf3, hl3, -, -, -, hpa⟩ :=
    tts_split_trail_cuts hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hSF
  have e3 : b3 = b := placedWeak_last_unique hf3 hf
  have e4 : a3 = a := placedWeak_first_unique hl3 hl
  rw [e3, e4] at hpa
  obtain ⟨cutPAF, cutPAT⟩ := hpa hab
  have hLa : a.toNat ≤ span (χ.ω.compose χ.D) := by omega
  have hLpa : χ.ω.period.toNat + a.toNat ≤ span (χ.ω.compose χ.D) := by omega
  obtain ⟨cutAH, cutAHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLa cutAF cutAT
  obtain ⟨cutPAH, cutPAHr⟩ := paired_physical_square_cut_of_whole hF hH hs hLpa cutPAF cutPAT
  have cutW1 : HasPhysicalSquareCutBefore H (χ.ω.width + 1) ∧
      HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) :=
    paired_physical_square_cut_of_whole hF hH hs (by omega) hcut hcutr
  have cutPW1F := cF.2 1 (by omega)
  have cutPW1Fr := cFr.2 1 (by omega)
  have cutPW1H := cH.2 1 (by omega)
  have cutPW1Hr := cHr.2 1 (by omega)
  -- the caps of width `b`, the two offsets and the readings
  let rdS := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let rdH := oneTailOriginalRead H hH hNH
  let capS : ∀ σ : Bool, OneTailActualCap (rdS σ).diagram b.toNat
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat cutsF.1
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat cutsFr.1
  let capH : ∀ σ : Bool, OneTailActualCap (rdH σ).diagram b.toNat
    | false => OneTailActualCap.ofCut H b.toNat hd₀
    | true => OneTailActualCap.ofCut (rotate H) b.toNat hd₁
  let offs : Bool → ℕ := fun o => cond o (χ.ω.period.toNat + a.toNat) a.toNat
  let Ut : Bool → Diagram := fun σ => cond σ (rotate DL) DR
  have hoff : ∀ o : Bool, offs o + (b.toNat + 1) ≤ N + 1 := by
    intro o; cases o <;> (simp only [offs, Bool.cond_true, Bool.cond_false]; omega)
  have hapos : ∀ o : Bool, 0 < offs o := by
    intro o; cases o <;> (simp only [offs, Bool.cond_true, Bool.cond_false]; omega)
  have h₀ : 0 + (b.toNat + 1) ≤ N + 1 := by omega
  have hconnS : ∀ σ : Bool, IsConnectedSkew (rdS σ).diagram := by
    intro σ; cases σ
    · exact hF
    · exact isConnectedSkew_rotate hF
  have hconnH : ∀ σ : Bool, IsConnectedSkew (rdH σ).diagram := by
    intro σ; cases σ
    · exact hH
    · exact isConnectedSkew_rotate hH
  have hUc : ∀ σ : Bool, IsConnectedSkew (Ut σ) := by
    intro σ; cases σ
    · exact hDR
    · exact hrDL
  have hUspan : ∀ σ : Bool, span (Ut σ) = b.toNat := by
    intro σ; cases σ
    · exact hspRN
    · change span (rotate DL) = b.toNat
      rw [span_rotate]; exact hspLN
  have hαU : ∀ σ : Bool, noTailTopEval b.toNat (X - C αf) =
      noTailPanelMonic (cellProfile (Ut σ)).2 := by
    intro σ; cases σ
    · exact hα.trans (tts_monic_eq_of_schur hDL hDR hsch (hspLN.trans hspRN.symm))
    · exact hα.trans (tts_monic_eq_of_schur hDL hrDL (cellSchur_rotate DL).symm
        (span_rotate (D := DL)).symm)
  have hcS : ∀ σ o : Bool, HasPhysicalSquareCutBefore (rdS σ).diagram (b.toNat + 1) ∧
      HasPhysicalSquareCutBefore (rdS σ).diagram (offs o) ∧
      HasPhysicalSquareCutBefore (rdS σ).diagram (offs o + (b.toNat + 1)) := by
    have e1 : a.toNat + (b.toNat + 1) = χ.ω.width + 1 := by omega
    have e2 : χ.ω.period.toNat + a.toNat + (b.toNat + 1) =
        1 * χ.ω.period.toNat + χ.ω.width + 1 := by omega
    intro σ o; cases σ <;> cases o
    · exact ⟨cutsF.1, cutAF, by
        show HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (a.toNat + (b.toNat + 1))
        rw [e1]; exact hcut⟩
    · exact ⟨cutsF.1, cutPAF, by
        show HasPhysicalSquareCutBefore (χ.ω.compose χ.D)
          (χ.ω.period.toNat + a.toNat + (b.toNat + 1))
        rw [e2]; exact cutPW1F⟩
    · exact ⟨cutsFr.1, cutAT, by
        show HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
          (a.toNat + (b.toNat + 1))
        rw [e1]; exact hcutr⟩
    · exact ⟨cutsFr.1, cutPAT, by
        show HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
          (χ.ω.period.toNat + a.toNat + (b.toNat + 1))
        rw [e2]; exact cutPW1Fr⟩
  have hcH : ∀ σ o : Bool, HasPhysicalSquareCutBefore (rdH σ).diagram (b.toNat + 1) ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram (offs o) ∧
      HasPhysicalSquareCutBefore (rdH σ).diagram (offs o + (b.toNat + 1)) := by
    have e1 : a.toNat + (b.toNat + 1) = χ.ω.width + 1 := by omega
    have e2 : χ.ω.period.toNat + a.toNat + (b.toNat + 1) =
        1 * χ.ω.period.toNat + χ.ω.width + 1 := by omega
    intro σ o; cases σ <;> cases o
    · exact ⟨hd₀, cutAH, by
        show HasPhysicalSquareCutBefore H (a.toNat + (b.toNat + 1))
        rw [e1]; exact cutW1.1⟩
    · exact ⟨hd₀, cutPAH, by
        show HasPhysicalSquareCutBefore H (χ.ω.period.toNat + a.toNat + (b.toNat + 1))
        rw [e2]; exact cutPW1H⟩
    · exact ⟨hd₁, cutAHr, by
        show HasPhysicalSquareCutBefore (rotate H) (a.toNat + (b.toNat + 1))
        rw [e1]; exact cutW1.2⟩
    · exact ⟨hd₁, cutPAHr, by
        show HasPhysicalSquareCutBefore (rotate H)
          (χ.ω.period.toNat + a.toNat + (b.toNat + 1))
        rw [e2]; exact cutPW1Hr⟩
  have hwS : ∀ σ o : Bool, ∀ k : ℕ, k ≤ b.toNat →
      Xw (rdS σ).diagram ((offs o + k : ℕ) : ℤ) = Xw (Ut σ) k ∧
        Yw (rdS σ).diagram ((offs o + k : ℕ) : ℤ) = Yw (Ut σ) k := by
    intro σ o; cases σ <;> cases o
    · exact W1
    · exact W2
    · exact W3
    · exact W4
  -- the source poles at the trailing end block, at both offsets
  have hSpoles : ∀ σ o : Bool, ∃ (P : Matrix (Fin (b.toNat + 1)) (Fin (b.toNat + 1))
      PhysicalCoframeField) (r : ℕ) (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := b.toNat) E
        (liveCapGaugeResidue αf (capS σ).lowerInverse (capS σ).no_zero) αf P),
      P.map positiveRawEmbedding =
        (rdS σ).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) ∧
      cellProfile (Ut σ) = ⟨r, connectedBetaProfile E Pole.normalized Pole.connected⟩ ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval b.toNat (X - C αf) := by
    intro σ o
    exact tts_window_pole (rdS σ) (hconnS σ) hBpos (hapos o) h₀ (hoff o) (hcS σ o).1
      (hcS σ o).2.1 (hcS σ o).2.2 (capS σ) (hUc σ) (hUspan σ) (hwS σ o) αf (hαU σ)
  choose AS rS ES PS' hAS using hSpoles
  -- the source windows at the two offsets agree
  have hsrc : ∀ σ : Bool, AS σ false = AS σ true := by
    intro σ
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    refine ((hAS σ false).1.trans ?_).trans (hAS σ true).1.symm
    exact tts_window_eq_of_words (rdS σ) (hconnS σ) (hapos false) (hapos true) (hoff false)
      (hoff true) (hcS σ false).2.1 (hcS σ false).2.2 (hcS σ true).2.1 (hcS σ true).2.2
      (hUc σ) (hUspan σ) (hwS σ false) (hwS σ true)
  -- the leading poles and the cap gauges
  have hJ : 1 * χ.ω.period.toNat + (b.toNat + 1) ≤ N + 1 := by omega
  let Ul : Bool → Diagram := fun σ => cond σ (rotate DR) DL
  have hUlc : ∀ σ : Bool, IsConnectedSkew (Ul σ) := by
    intro σ; cases σ
    · exact hDL
    · exact hrDR
  have hUlspan : ∀ σ : Bool, span (Ul σ) = b.toNat := by
    intro σ; cases σ
    · exact hspLN
    · change span (rotate DR) = b.toNat
      rw [span_rotate]; exact hspRN
  have hαL : ∀ σ : Bool, noTailTopEval b.toNat (X - C αf) =
      noTailPanelMonic (cellProfile (Ul σ)).2 := by
    intro σ; cases σ
    · exact hα
    · exact hα.trans (tts_monic_eq_of_schur hDL hrDR (hsch.trans (cellSchur_rotate DR).symm)
        (hspLN.trans ((span_rotate (D := DR)).trans hspRN).symm))
  have hcL : ∀ σ : Bool, HasPhysicalSquareCutBefore (rdS σ).diagram (b.toNat + 1) ∧
      HasPhysicalSquareCutBefore (rdS σ).diagram (1 * χ.ω.period.toNat) ∧
      HasPhysicalSquareCutBefore (rdS σ).diagram (1 * χ.ω.period.toNat + (b.toNat + 1)) := by
    intro σ; cases σ
    · exact ⟨cutsF.1, cutsF.2.1, cutsF.2.2⟩
    · exact ⟨cutsFr.1, cutsFr.2.1, cutsFr.2.2⟩
  have hwL : ∀ σ : Bool, ∀ k : ℕ, k ≤ b.toNat →
      Xw (rdS σ).diagram ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (Ul σ) k ∧
        Yw (rdS σ).diagram ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (Ul σ) k := by
    intro σ; cases σ
    · exact W5
    · exact W6
  have hLpoles : ∀ σ : Bool, ∃ (P : Matrix (Fin (b.toNat + 1)) (Fin (b.toNat + 1))
      PhysicalCoframeField) (r : ℕ) (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := b.toNat) E
        (liveCapGaugeResidue αf (capS σ).lowerInverse (capS σ).no_zero) αf P),
      P.map positiveRawEmbedding =
        (rdS σ).Q.submatrix (strideWindow hJ) (strideWindow hJ) ∧
      cellProfile (Ul σ) = ⟨r, connectedBetaProfile E Pole.normalized Pole.connected⟩ ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval b.toNat (X - C αf) := by
    intro σ
    exact tts_window_pole (rdS σ) (hconnS σ) hBpos (by omega) h₀ hJ (hcL σ).1 (hcL σ).2.1
      (hcL σ).2.2 (capS σ) (hUlc σ) (hUlspan σ) (hwL σ) αf (hαL σ)
  choose AL rL EL PL hAL using hLpoles
  have hprodE : ∀ {r : ℕ} {E : BetaDiagram (r + 1)}
      {g : (PowerSeries (markedCapLowerField b.toNat))ˣ}
      {Q : Matrix (Fin (b.toNat + 1)) (Fin (b.toNat + 1)) PhysicalCoframeField}
      (P : ConnectedMarkedPole (w := b.toNat) E g αf Q),
      noTailPanelMonic (connectedBetaProfile E P.normalized P.connected) =
        noTailTopEval b.toNat (X - C αf) →
      PowerSeries.trunc (b.toNat + 1) (P.right * P.left) = PowerSeries.trunc (b.toNat + 1) ρ := by
    intro r E g Q P hmon
    have h := tts_head_product_identity hBpos P.connected P.normalized P.width hmon hDL hspLN hα
    apply Polynomial.ext
    intro k
    by_cases hk : k < b.toNat + 1
    · simp only [PowerSeries.coeff_trunc, ite_eq_left hk]
      apply (algebraMap (markedCapLowerField b.toNat) PhysicalCoframeField).injective
      rw [tts_incl_coeff_mul P (Nat.lt_succ_iff.mp hk), h k (Nat.lt_succ_iff.mp hk),
        hρk k (Nat.lt_succ_iff.mp hk)]
    · simp [PowerSeries.coeff_trunc, hk]
  have hgc : ∀ σ : Bool, PowerSeries.constantCoeff
      (liveCapGaugeResidue αf (capS σ).lowerInverse (capS σ).no_zero :
        PowerSeries (markedCapLowerField b.toNat)) = 1 := fun σ => tts_cap_gauge_one (capS σ) αf
  have hgcH : ∀ σ : Bool, PowerSeries.constantCoeff
      (liveCapGaugeResidue αf (capH σ).lowerInverse (capH σ).no_zero :
        PowerSeries (markedCapLowerField b.toNat)) = 1 := fun σ => tts_cap_gauge_one (capH σ) αf
  have hSfeq : Sf = AL false :=
    Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
      ((hSf.trans (tts_band_eq (rdS false) hJ)).trans (hAL false).1.symm)
  have hStEq : St = AL true :=
    Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
      ((hSt.trans (tts_band_eq (rdS true) hJ)).trans (hAL true).1.symm)
  have hres' : HasClearedLiveMatrix (markedCapRawEval b.toNat) αf (AL false + AL true)
      (-(2 • coframeTensor b.toNat (1 : PowerSeries (markedCapLowerField b.toNat)) ρ)) := by
    rw [← hSfeq, ← hStEq]; exact hresid
  have hsplit := tts_zero_pin_split hBpos (hgc false) (hgc true) (PL false) (PL true) ρ hρ0 hres'
  have hgF := tts_head_right_eq_gauge (PL false) ρ (hprodE (PL false) (hAL false).2.2)
    (hsplit.imp (·.1) (·.1))
  have hgT := tts_head_right_eq_gauge (PL true) ρ (hprodE (PL true) (hAL true).2.2)
    (hsplit.imp (·.2) (·.2))
  -- the two reference residues agree
  have c₁ : PowerSeries.trunc (b.toNat + 1) (PL true).right =
      PowerSeries.trunc (b.toNat + 1) (PS' false false).left :=
    tts_trunc_eq_of_incl fun k hk =>
      ((tts_pole_coframes (hUlc true) (PL true) (hAL true).2.1 k hk).1).trans
        ((tts_pole_coframes (hUc false) (PS' false false) (hAS false false).2.1 k hk).2.symm)
  have c₂ : PowerSeries.trunc (b.toNat + 1) (PS' true false).right =
      PowerSeries.trunc (b.toNat + 1) (PL false).left :=
    tts_trunc_eq_of_incl fun k hk =>
      ((tts_pole_coframes (hUc true) (PS' true false) (hAS true false).2.1 k hk).1).trans
        ((tts_pole_coframes (hUlc false) (PL false) (hAL false).2.1 k hk).2.symm)
  have hT : (PS' false false).tensor = (PS' true false).tensor :=
    tts_source_tensor_eq (PL false) (PL true) (PS' false false) (PS' true false) (hgc false)
      hgF hgT c₁ c₂ ρ (hprodE (PL false) (hAL false).2.2)
      (hprodE (PS' false false) (hAS false false).2.2)
      (hprodE (PS' true false) (hAS true false).2.2)
  -- the mate poles at both offsets
  have qpair : (rdH false).Q + (rdH true).Q = (rdS false).Q + (rdS true).Q :=
    no_tail_q_pair hF hH hs (rdS false).top (rdS true).top (rdH false).top (rdH true).top
  have hsumW : ∀ o : Bool,
      (rdH false).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) +
        (rdH true).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) =
      (rdS false).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) +
        (rdS true).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) := by
    intro o
    apply Matrix.ext
    intro i k
    exact congrArg (fun Q : Matrix (Fin (N + 1)) (Fin (N + 1)) _ =>
      Q (strideWindow (hoff o) i) (strideWindow (hoff o) k)) qpair
  have hsumAS : ∀ o : Bool, (AS false o + AS true o).map positiveRawEmbedding =
      (rdS false).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) +
        (rdS true).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) := by
    intro o
    rw [Matrix.map_add _ (fun a b => map_add _ a b), (hAS false o).1, (hAS true o).1]
  have hHpoles : ∀ σ o : Bool, ∃ (P : Matrix (Fin (b.toNat + 1)) (Fin (b.toNat + 1))
      PhysicalCoframeField) (r : ℕ) (E : BetaDiagram (r + 1))
      (Pole : ConnectedMarkedPole (w := b.toNat) E
        (liveCapGaugeResidue αf (capH σ).lowerInverse (capH σ).no_zero) αf P),
      P.map positiveRawEmbedding =
        (rdH σ).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) ∧
      (∀ x : Fin (b.toNat + 1),
        (strideWindow (hoff o) x ∈ Set.range
            (wholeProperRows (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
          (x.val : ℤ) ∈ Set.range E.row) ∧
        (strideWindow (hoff o) x ∈ Set.range
            (wholeProperCols (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
          (x.val : ℤ) ∈ Set.range E.col)) ∧
      noTailPanelMonic (connectedBetaProfile E Pole.normalized Pole.connected) =
        noTailTopEval b.toNat (X - C αf) := by
    intro σ o
    exact tts_trail_mate_poles hBpos h₀ (hoff o) rdH (fun σ => hcH σ o) capH αf
      (fun σ => PS' σ o) (fun σ => hgc σ)
      ((hsumAS o).trans (hsumW o).symm) σ
  choose AH rH EH PH hAH using hHpoles
  have hsumAH : ∀ o : Bool, AH false o + AH true o = AS false o + AS true o := by
    intro o
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change (AH false o + AH true o).map positiveRawEmbedding =
      (AS false o + AS true o).map positiveRawEmbedding
    rw [Matrix.map_add _ (fun a b => map_add _ a b), (hAH false o).1, (hAH true o).1,
      hsumW o, hsumAS o]
  have hpol := tts_trail_polarization hBpos (α := αf)
    (gS := fun σ => liveCapGaugeResidue αf (capS σ).lowerInverse (capS σ).no_zero)
    (gH := fun σ => liveCapGaugeResidue αf (capH σ).lowerInverse (capH σ).no_zero)
    (fun σ => hgc σ) (fun σ => hgcH σ) PS' PH hsumAH hsrc hT
    (fun σ o => (hprodE (PH σ o) (hAH σ o).2.2).trans
      (hprodE (PS' false false) (hAS false false).2.2).symm)
  intro σ x hxc hxw
  have hxa : a.toNat ≤ x := by omega
  obtain ⟨hr, hE⟩ := hpol σ
  obtain ⟨hrows, hcols⟩ := tts_range_eq_of_heq hr hE
  let y : Fin (b.toNat + 1) := ⟨x - a.toNat, by omega⟩
  have e0 : offs false + y.val = x := by
    change a.toNat + (x - a.toNat) = x
    omega
  have e1 : offs true + y.val = 1 * χ.ω.period.toNat + x := by
    change χ.ω.period.toNat + a.toNat + (x - a.toNat) = 1 * χ.ω.period.toNat + x
    omega
  have hw0 := tts_window_word_iff (rdH σ) (hconnH σ) (hoff false) y
    (by have := hapos false; omega)
  have hw1 := tts_window_word_iff (rdH σ) (hconnH σ) (hoff true) y
    (by have := hapos true; omega)
  rw [e0] at hw0
  rw [e1] at hw1
  refine ⟨?_, ?_⟩
  · exact hw1.1.symm.trans (((hAH σ true).2.1 y).1.trans ((by rw [hrows] : ((y.val : ℤ) ∈
      Set.range (EH σ true).row) ↔ ((y.val : ℤ) ∈ Set.range (EH σ false).row)).trans
      (((hAH σ false).2.1 y).1.symm.trans hw0.1)))
  · exact hw1.2.symm.trans (((hAH σ true).2.1 y).2.trans ((by rw [hcols] : ((y.val : ℤ) ∈
      Set.range (EH σ true).col) ↔ ((y.val : ℤ) ∈ Set.range (EH σ false).col)).trans
      (((hAH σ false).2.1 y).2.symm.trans hw0.2)))

end SkewRestorationBash
