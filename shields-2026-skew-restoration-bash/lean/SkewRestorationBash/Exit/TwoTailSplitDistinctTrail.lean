/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitDistinctPole
import SkewRestorationBash.Exit.TwoTailSplitSourcePair
import SkewRestorationBash.Exit.TwoTailSplitEqPolarityGrid

/-!
# The trailing block of the pin window at distinct end primes

At equal end spans with distinct end primes, the pin-1 window of each mate reading agrees with the
window at offset `c` on the trailing end block `[c, w]`.  The two source readings at the offsets
`c` and `p + c` are the same matrices, one with the pole of each end prime, so the sum of the two
mate windows at either offset carries one source residue at each root, and exactly one reading is
occupied at each root.  The reading occupied at the root of the forward end prime is the same at
both offsets: a placed copy of that prime in it at the offset is a placed copy at the reflected
corner `(M p, M p + d)` or `((M - 1) p, (M - 1) p + d)` of the opposite reading, and the end-prime
bits at the leading blocks of every grid, the terminal grid included, fix which reading carries it
there.  A reading occupied at one root at both offsets has the same board at both, since a
connected pole is determined by its output through the width and the residue tensor fixes the
output.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- **The trailing block of the pin-1 window of each mate reading has the flags of the cap, with
distinct end primes.**  For `c ≤ x ≤ width`, a position of the window is a proper row (column) of
the reading exactly when the position `x` of the cap is. -/
def TtsDistinctTrailFlags : Prop :=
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
    (∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF' : span (χ.ω.compose χ.D) = N + 1),
      TtsEndDistinct χ hF hNF' cf.val) →
    ∀ (σ : Bool) (x : ℕ), cf.val ≤ x → x ≤ χ.ω.width →
      (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1) ∧
      (Yw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        Yw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)

set_option maxHeartbeats 6400000 in
-- The end components, both roots, both offsets, both readings and the polarity are assembled in one
-- context.
/-- **The trailing block of the pin-1 window of each mate reading, with distinct end primes.** -/
theorem tts_distinct_trail_flags : TtsDistinctTrailFlags := by
  intro H χ N s t hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1 hcut hcutr cf ct hcf hct htf hst hcc
    hcuts hD
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hs0, ht0, hnon⟩ := hTT
  have hDF := hD hF hNF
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
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  obtain ⟨b', a', hf', hl', -, -, -, hmc⟩ :=
    tts_split_mate_cuts hχ hW hHH hph ht0 hs0 hnon hNF hF hH hs hcut hcutr
  have e1 : b' = b := placedWeak_last_unique hf' hf
  have e2 : a' = a := placedWeak_first_unique hl' hl
  rw [e1, e2] at hmc
  obtain ⟨hd₀, hd₁⟩ := hmc hab
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have hBpos : 0 < b.toNat := by omega
  have hBw : b.toNat ≤ χ.ω.width := by omega
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hcfN : cf.val = a.toNat := by omega
  have hctN : ct.val = a.toNat := by omega
  have hwab : χ.ω.width = a.toNat + b.toNat := by omega
  have hBcf : χ.ω.width - cf.val = b.toNat := by omega
  have hNsp : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hSF
  have hspos : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hspLN : span DL = b.toNat := by omega
  have hspRN : span DR = b.toNat := by omega
  have hrDL := isConnectedSkew_rotate hDL
  have hrDR := isConnectedSkew_rotate hDR
  obtain ⟨W1, W2, W3, W4, W5, W6⟩ := tts_split_trail_words hχ hW hHH hI hph ht0 hs0 hz0 hM hf
    htb hbs hba haw hDL hDR hspL hspR hXL hYL hXR hYR hab
  have cutAF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) a.toNat := by
    rw [← hcfN]
    exact physical_cut_of_bal A hcut (by omega) hcf.bal0
  have cutAT : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) a.toNat := by
    rw [← hctN]
    exact physical_cut_of_bal Bc hcutr (by omega) hct.bal0
  -- the end Schur functions differ
  have hNe : cellSchur DL ≠ cellSchur DR := by
    have hDa : TtsEndDistinct χ hF hNF a.toNat := hcfN ▸ hDF
    exact tts_schur_ne_of_distinct hDa hDL hDR hspLN hspRN hwab.symm (by omega) (by omega)
      cutAF hcut cutAT hcutr W1 W3
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hBp : b.toNat < χ.ω.period.toNat := by omega
  have hN' : span χ.D * χ.ω.period.toNat ≤ N + 1 := by omega
  have h₀ : 0 + (b.toNat + 1) ≤ N + 1 := by omega
  have hspRrot : span (rotate DR) = b.toNat := by rw [span_rotate]; exact hspRN
  have hspLrot : span (rotate DL) = b.toNat := by rw [span_rotate]; exact hspLN
  obtain ⟨αf, αt, -, -, -, -, -, -, hαf, hαt, -, -, -, -, -, -, -, -, cutsF, cutsFr⟩ :=
    tts_split_source_pair_of hχ hW hHH hI hph ht0 hs0 hnon hz0 hM hNF hf hl htb hba haw hDL hDR
      hspL hspR hXL hYL hXR hYR hab
  have hmL : noTailTopEval b.toNat (X - C αf) = noTailPanelMonic (cellProfile (rotate DL)).2 :=
    hαf.trans (tts_monic_eq_of_schur hDL hrDL (cellSchur_rotate DL).symm
      (span_rotate (D := DL)).symm)
  have hmR : noTailTopEval b.toNat (X - C αt) = noTailPanelMonic (cellProfile DR).2 :=
    hαt.trans (tts_monic_eq_of_schur hrDR hDR (cellSchur_rotate DR) (span_rotate (D := DR)))
  -- the cuts of the source and of the mate at both offsets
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
  -- the readings
  let rdS := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let rdH := oneTailOriginalRead H hH hNH
  let capS : ∀ σ : Bool, OneTailActualCap (rdS σ).diagram b.toNat
    | false => OneTailActualCap.ofCut (χ.ω.compose χ.D) b.toNat cutsF.1
    | true => OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) b.toNat cutsFr.1
  let capH : ∀ σ : Bool, OneTailActualCap (rdH σ).diagram b.toNat
    | false => OneTailActualCap.ofCut H b.toNat hd₀
    | true => OneTailActualCap.ofCut (rotate H) b.toNat hd₁
  let offs : Bool → ℕ := fun o => cond o (χ.ω.period.toNat + a.toNat) a.toNat
  have hoff : ∀ o : Bool, offs o + (b.toNat + 1) ≤ N + 1 := by
    intro o; cases o <;> (simp only [offs, Bool.cond_true, Bool.cond_false]; omega)
  have hapos : ∀ o : Bool, 0 < offs o := by
    intro o; cases o <;> (simp only [offs, Bool.cond_true, Bool.cond_false]; omega)
  have hconnS : ∀ σ : Bool, IsConnectedSkew (rdS σ).diagram := by
    intro σ; cases σ
    · exact hF
    · exact isConnectedSkew_rotate hF
  have hconnH : ∀ σ : Bool, IsConnectedSkew (rdH σ).diagram := by
    intro σ; cases σ
    · exact hH
    · exact isConnectedSkew_rotate hH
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
  have hwF : ∀ o : Bool, ∀ k : ℕ, k ≤ b.toNat →
      Xw (rdS false).diagram ((offs o + k : ℕ) : ℤ) = Xw DR k ∧
        Yw (rdS false).diagram ((offs o + k : ℕ) : ℤ) = Yw DR k := by
    intro o; cases o
    · exact W1
    · exact W2
  have hwT : ∀ o : Bool, ∀ k : ℕ, k ≤ b.toNat →
      Xw (rdS true).diagram ((offs o + k : ℕ) : ℤ) = Xw (rotate DL) k ∧
        Yw (rdS true).diagram ((offs o + k : ℕ) : ℤ) = Yw (rotate DL) k := by
    intro o; cases o
    · exact W3
    · exact W4
  -- the source poles at the offset `c`
  obtain ⟨PF, rF, EF, PoleF, hPF, -, -⟩ := tts_window_pole (rdS false) hF hBpos (hapos false) h₀
    (hoff false) (hcS false false).1 (hcS false false).2.1 (hcS false false).2.2 (capS false)
    hDR hspRN (hwF false) αt hmR
  obtain ⟨PT, rT, ET, PoleT, hPT, -, -⟩ := tts_window_pole (rdS true) (hconnS true) hBpos
    (hapos false) h₀ (hoff false) (hcS true false).1 (hcS true false).2.1 (hcS true false).2.2
    (capS true) hrDL hspLrot (hwT false) αf hmL
  -- and each is regular at the root of the other prime
  obtain ⟨PF0, hPF0, hZF⟩ := tts_window_regular_of_ne (a := offs false) (rdS false) hF hBpos
    (hapos false) h₀ (hoff false) (hcS false false).1 (hcS false false).2.1
    (hcS false false).2.2 (capS false) hDR hDL hspRN (hwF false) αf hαf hNe.symm
  obtain ⟨PT0, hPT0, hZT⟩ := tts_window_regular_of_ne (a := offs false) (rdS true)
    (hconnS true) hBpos (hapos false) h₀ (hoff false) (hcS true false).1 (hcS true false).2.1
    (hcS true false).2.2 (capS true) hrDL hrDR hspLrot (hwT false) αt hαt
    (by rw [cellSchur_rotate, cellSchur_rotate]; exact hNe)
  have hPFe : PF = PF0 := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change PF.map positiveRawEmbedding = PF0.map positiveRawEmbedding
    rw [hPF, hPF0]
  have hPTe : PT = PT0 := by
    apply Matrix.map_injective (f := positiveRawEmbedding) positiveRawEmbedding.injective
    change PT.map positiveRawEmbedding = PT0.map positiveRawEmbedding
    rw [hPT, hPT0]
  rw [← hPFe] at hZF
  rw [← hPTe] at hZT
  have hFst : HasClearedLiveMatrix (markedCapRawEval b.toNat) αt (PF + PT) (-PoleF.tensor) :=
    cleared_live_matrix_add_zero (markedCapRawEval b.toNat) αt PoleF.residue hZT
  have hFsf : HasClearedLiveMatrix (markedCapRawEval b.toNat) αf (PF + PT) (-PoleT.tensor) := by
    have h := cleared_live_matrix_add_zero (markedCapRawEval b.toNat) αf PoleT.residue hZF
    rwa [add_comm] at h
  have hc1 : PoleF.tensor 0 (Fin.last b.toNat) = 1 :=
    tts_pole_tensor_corner PoleF (tts_cap_gauge_one (capS false) αt)
  have hc2 : PoleT.tensor 0 (Fin.last b.toNat) = 1 :=
    tts_pole_tensor_corner PoleT (tts_cap_gauge_one (capS true) αf)
  -- the sum of the mate windows at each offset is the source sum
  have qpair : (rdH false).Q + (rdH true).Q = (rdS false).Q + (rdS true).Q :=
    no_tail_q_pair hF hH hs (rdS false).top (rdS true).top (rdH false).top (rdH true).top
  have hsrcF : (rdS false).Q.submatrix (strideWindow (hoff false)) (strideWindow (hoff false)) =
      (rdS false).Q.submatrix (strideWindow (hoff true)) (strideWindow (hoff true)) :=
    tts_window_eq_of_words (rdS false) hF (hapos false) (hapos true) (hoff false) (hoff true)
      (hcS false false).2.1 (hcS false false).2.2 (hcS false true).2.1 (hcS false true).2.2 hDR
      hspRN (hwF false) (hwF true)
  have hsrcT : (rdS true).Q.submatrix (strideWindow (hoff false)) (strideWindow (hoff false)) =
      (rdS true).Q.submatrix (strideWindow (hoff true)) (strideWindow (hoff true)) :=
    tts_window_eq_of_words (rdS true) (hconnS true) (hapos false) (hapos true) (hoff false)
      (hoff true) (hcS true false).2.1 (hcS true false).2.2 (hcS true true).2.1
      (hcS true true).2.2 hrDL hspLrot (hwT false) (hwT true)
  have hsum : ∀ o : Bool, (PF + PT).map positiveRawEmbedding =
      (rdH false).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) +
        (rdH true).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) := by
    intro o
    have hq : ∀ o : Bool,
        (rdH false).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) +
          (rdH true).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) =
        (rdS false).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) +
          (rdS true).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) := by
      intro o
      apply Matrix.ext
      intro i k
      exact congrArg (fun Q : Matrix (Fin (N + 1)) (Fin (N + 1)) _ =>
        Q (strideWindow (hoff o) i) (strideWindow (hoff o) k)) qpair
    rw [hq o, Matrix.map_add _ (fun x y => map_add _ x y), hPF, hPT]
    cases o
    · rfl
    · rw [hsrcF, hsrcT]
  -- one reading is occupied at each root at each offset
  obtain ⟨τa, Pa, ra, Ea, Polea, hPa, hEa, hmona, hcora, hTa, -⟩ := tts_one_occupied_tensor
    hBpos h₀ (hoff false) rdH (fun σ => hcH σ false) capH αt PoleF.tensor hc1 (PF + PT) hFst
    (hsum false)
  obtain ⟨τb, Pb, rb, Eb, Poleb, hPb, hEb, hmonb, hcorb, hTb, -⟩ := tts_one_occupied_tensor
    hBpos h₀ (hoff true) rdH (fun σ => hcH σ true) capH αt PoleF.tensor hc1 (PF + PT) hFst
    (hsum true)
  obtain ⟨κa, Pla, rla, Ela, Polela, hPla, hEla, hmonla, hcorla, hTla, -⟩ :=
    tts_one_occupied_tensor hBpos h₀ (hoff false) rdH (fun σ => hcH σ false) capH αf
      PoleT.tensor hc2 (PF + PT) hFsf (hsum false)
  obtain ⟨κb, Plb, rlb, Elb, Polelb, hPlb, hElb, hmonlb, hcorlb, hTlb, -⟩ :=
    tts_one_occupied_tensor hBpos h₀ (hoff true) rdH (fun σ => hcH σ true) capH αf
      PoleT.tensor hc2 (PF + PT) hFsf (hsum true)
  -- the end-prime bits at the leading blocks of every grid, the terminal grid included
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ0, hbits⟩ := tts_eq_polarity_grid_forward hχ hW hHH hI
    hph ht0 hF hNF (rdS false).top hH hs hNH hz0 hcut hcutr hcf hct htf hst hcc hcuts hDF
    (rdH false).top
  obtain ⟨U', hU', hπ, hj, -, -, hw'⟩ := hprime
  have hspU' : span U' = b.toNat := by
    have h := hj
    change χ.ω.width = cf.val + span U' at h
    omega
  have hSU : cellSchur U = cellSchur DR := by
    rw [← hπ]
    refine tts_schur_eq_of_words hU' hDR (hspU'.trans hspRN.symm) (fun k hk => ?_)
    have h1 : Xw (rdS false).diagram ((cf.val + k : ℕ) : ℤ) = Xw U' k ∧
        Yw (rdS false).diagram ((cf.val + k : ℕ) : ℤ) = Yw U' k := hw' k hk
    rw [hcfN] at h1
    have h2 := W1 k (by omega)
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have hrot : ∀ τ : Bool, (rdH (!τ)).diagram = rotate (rdH τ).diagram := by
    intro τ; cases τ
    · rfl
    · exact rotate_rotate.symm
  have hspanH : ∀ τ : Bool, span (rdH τ).diagram = N + 1 := by
    intro τ; cases τ
    · exact hNH
    · exact span_rotate.trans hNH
  have ho0 : offs false = a.toNat := rfl
  have ho1 : offs true = χ.ω.period.toNat + a.toNat := rfl
  have hM1 : (span χ.D - 1) * χ.ω.period.toNat + χ.ω.period.toNat =
      span χ.D * χ.ω.period.toNat := by
    rw [← Nat.succ_mul]; congr 1; omega
  -- the reading occupied at the forward end root is the same at both offsets
  have hτa : τa = σ0 := by
    have hpl := tts_occupied_placed (rdH τa) (hconnH τa) (hapos false) (hoff false)
      (hcH τa false).2.1 (hcH τa false).2.2 Polea hEa hDR (hmona.trans hmR)
    have hpl' : OrdinaryPlacedPrivatePrime (rdH τa) ⟨offs false, by have := hoff false; omega⟩
        ⟨offs false + b.toNat, by have := hoff false; omega⟩ (cellSchur U) := by
      rw [hSU]; exact hpl
    have h0 := (hbits (span χ.D) (by omega) le_rfl).1
    have hap := hapos false
    have hof := hoff false
    exact tts_occupant_polarity rdH hrot hconnH hspanH σ0 (cellSchur U) (by omega) (by omega)
      (by omega) (by omega) (u := span χ.D * χ.ω.period.toNat)
      (v := span χ.D * χ.ω.period.toNat + (χ.ω.width - cf.val)) (by omega) (by omega) h0 τa hpl'
  have hτb : τb = σ0 := by
    have hpl := tts_occupied_placed (rdH τb) (hconnH τb) (hapos true) (hoff true)
      (hcH τb true).2.1 (hcH τb true).2.2 Poleb hEb hDR (hmonb.trans hmR)
    have hpl' : OrdinaryPlacedPrivatePrime (rdH τb) ⟨offs true, by have := hoff true; omega⟩
        ⟨offs true + b.toNat, by have := hoff true; omega⟩ (cellSchur U) := by
      rw [hSU]; exact hpl
    have h0 := (hbits (span χ.D - 1) (by omega) (by omega)).1
    have hap := hapos true
    have hof := hoff true
    exact tts_occupant_polarity rdH hrot hconnH hspanH σ0 (cellSchur U) (by omega) (by omega)
      (by omega) (by omega) (u := (span χ.D - 1) * χ.ω.period.toNat)
      (v := (span χ.D - 1) * χ.ω.period.toNat + (χ.ω.width - cf.val)) (by omega) (by omega) h0 τb
      hpl'
  -- the readings occupied at the two roots differ
  have hdiff : ∀ (o : Bool) (τ κ : Bool) (r r' : ℕ) (E : BetaDiagram (r + 1))
      (E' : BetaDiagram (r' + 1)) (P P' : Matrix (Fin b.toNat.succ) (Fin b.toNat.succ)
        PhysicalCoframeField),
      (rdH τ).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) 0 (Fin.last b.toNat) =
        -(noTailTopEval b.toNat (X - C αt))⁻¹ →
      (rdH κ).Q.submatrix (strideWindow (hoff o)) (strideWindow (hoff o)) 0 (Fin.last b.toNat) =
        -(noTailTopEval b.toNat (X - C αf))⁻¹ → κ ≠ τ := by
    intro o τ κ r r' E E' P P' h1 h2 hk
    subst hk
    have h3 := h1.symm.trans h2
    rw [neg_inj, inv_inj] at h3
    have h4 : noTailPanelMonic (cellProfile DR).2 = noTailPanelMonic (cellProfile DL).2 :=
      hmR.symm.trans (h3.trans hαf)
    exact hNe (ordinary_no_tail_same_monic_schur hDR hDL h4).symm
  have hda : κa ≠ τa := hdiff false τa κa ra rla Ea Ela Pa Pla hcora hcorla
  have hdb : κb ≠ τb := hdiff true τb κb rb rlb Eb Elb Pb Plb hcorb hcorlb
  have hbn : ∀ c d : Bool, c ≠ d → c = (!d) := by decide
  have hτ : τa = τb := hτa.trans hτb.symm
  have hκ : κa = κb :=
    (hbn κa τa hda).trans ((congrArg (fun z : Bool => !z) hτ).trans (hbn κb τb hdb).symm)
  subst hτ
  subst hκ
  have hbs : ∀ c d e : Bool, d ≠ c → e = c ∨ e = d := by decide
  intro σ x hcx hxw
  have hya : x - a.toNat ≤ b.toNat := by omega
  have e1 : χ.ω.period.toNat + a.toNat + (x - a.toNat) = 1 * χ.ω.period.toNat + x := by omega
  have e2 : a.toNat + (x - a.toNat) = x := by omega
  rcases hbs τa κa σ hda with rfl | rfl
  · have key := tts_trail_words_of_poles (p := χ.ω.period.toNat) (a := a.toNat) (rdH σ)
      (hconnH σ) (hoff false) (hoff true) (hapos false) (capH σ) αt Polea Poleb
      (hTa.trans hTb.symm) hEa hEb (x - a.toNat) hya
    rw [e1, e2] at key
    exact key
  · have key := tts_trail_words_of_poles (p := χ.ω.period.toNat) (a := a.toNat) (rdH σ)
      (hconnH σ) (hoff false) (hoff true) (hapos false) (capH σ) αf Polela Polelb
      (hTla.trans hTlb.symm) hEla hElb (x - a.toNat) hya
    rw [e1, e2] at key
    exact key

end SkewRestorationBash
