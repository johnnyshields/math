/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TotalsSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TotalsFor
import SkewRestorationClock.Cell.FreeStopChart
import SkewRestorationClock.Cell.FreeStopHeights
import SkewRestorationClock.Cell.TwoStartsChart
import SkewRestorationClock.Cell.UniqTermRows
import SkewRestorationClock.Ribbon.ChartMate

/-!
# Source cuts, heights, and terminal first-row vanishing from `EnterBoardData`

Formalizes the source-side facts used by both the positive-span (`TotalsColor`) and unit
(`TotalsUnit`) proofs of `HTot` and `HTotU` from `EnterBoardData` alone (no `WordsFL`/`FirstWords`):

* `enter_source_cuts_and_heights`: for a proper legal chart source `P₁` with nonribbon outer `χ.D`,
  a Schur mate `P₂`, and `D : EnterBoardData (Prof.span P₁) w p` (`D.LF = properPaddedInverse P₁`,
  `D.LH = castBoard P₂ hspan`), we have `2 < span χ.D`, cuts at `0, p, (M - 1) p, M p` in both
  reads of `D.LF`, outer heights `H_D(0) = H_D(1)` and `H_D(M - 2) = H_D(M - 1)`, and the cuts
  at `M p` and `M p + w + 1` in both reads of `D.LH`.
* `source_head_M1_row0_vanish`: from `hrS` and `hrT` (bare first rows of the source first heads
  `1 * p` vanishing above `d`), the bare first rows of the source heads at `(M - 1) * p` also
  vanish above `d` (by `source_heads_eq_loc`, `head_sel_eq_loc`, and `blk_eq_of_winSel`).
* `source_terminal_row0_vanish`: by `Operators.source_terminal_rows_vanish` (and `blk_antiT` at
  `1 * p` and `(M - 1) * p` when `d = 0`), the bare first rows of the source terminal heads
  `M * p` vanish above `d`.
* `mate_terminal_row0_vanish`: by `common_P_sum` and `row0_vanish_above` at the terminal window
  `M * p`, the bare first rows of the mate terminal heads (`M * p`) vanish above `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows PowerSeries Matrix

/-- If `χ.D` is not a ribbon and `H_D(1) = 1`, then `2 < span χ.D`. -/
theorem two_lt_span_of_nonribbon_height_one {D : Diagram} (hD : ¬ IsRibbon D)
    (hconn : IsConnectedSkew D) (h2 : 2 ≤ span D) (h1 : heightB D 1 = 1) : 2 < span D := by
  by_contra hle
  have hsp : span D = 2 := by omega
  apply hD
  refine ⟨hconn, fun k hk => ?_⟩
  rcases Nat.lt_trichotomy k 1 with h0 | rfl | hgt
  · have : k = 0 := by omega
    subst this; exact heightB_zero_eq_one D
  · exact h1
  · omega

/-- **Source cuts, outer heights, and terminal cuts from `EnterBoardData` and `¬ IsRibbon χ.D`.** -/
theorem enter_source_cuts_and_heights {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} {χ : Chart}
    (hχp : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P₁.cells) (hD : ¬ IsRibbon χ.D)
    (hwid : χ.ω.width = w) (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan) :
    let M := span χ.D
    2 < M ∧ Prof.span P₁ = M * p + w ∧
      (∀ i, i ≤ M → (i = 0 ∨ i = 1 ∨ i = M - 1 ∨ i = M) →
        IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
          IsCut (Prof.properPaddedInverse P₁) (i * p + (w + 1))) ∧
      (∀ i, i ≤ M → (i = 0 ∨ i = 1 ∨ i = M - 1 ∨ i = M) →
        IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
          IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (w + 1))) ∧
      heightB χ.D 0 = heightB χ.D 1 ∧
      heightB χ.D (M - 1 - 1) = heightB χ.D (M - 1) ∧
      IsCut D.LH (M * p) ∧ IsCut D.LH (M * p + (w + 1)) ∧
      IsCut (antiT D.LH) (M * p) ∧ IsCut (antiT D.LH) (M * p + (w + 1)) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := hχp.span_data hch
  rw [hwid] at hspF hwp
  set M := span χ.D with hMdef
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have rev : ∀ i, i ≤ M → Prof.span P₁ + 1 - (i * p) = (M - i) * p + (w + 1) := by
    intro i hi
    obtain ⟨t, ht⟩ : ∃ t, M = i + t := ⟨M - i, by omega⟩
    have hmul : M * p = i * p + t * p := by rw [ht, Nat.add_mul]
    have e : M - i = t := by omega
    rw [e]; omega
  have rev' : ∀ i, i ≤ M → Prof.span P₁ + 1 - (i * p + (w + 1)) = (M - i) * p := by
    intro i hi; have := rev i hi; omega
  have cR : IsCut (castBoard P₂ hspan) (p + (χ.ω.width + 1)) := by
    rw [hwid, ← hLH]
    simpa only [add_assoc] using D.cH2
  have h1M : Prof.span P₁ + 1 - (p + (w + 1)) = (M - 1) * p := by
    have := rev' 1 (by omega)
    simpa using this
  have hM1 : Prof.span P₁ + 1 - (M - 1) * p = p + (w + 1) := by
    have := rev (M - 1) (by omega)
    rw [show M - (M - 1) = 1 by omega, one_mul] at this
    exact this
  have cL : IsCut (castBoard P₂ hspan) ((M - 1) * p) := by
    rw [← hLH]
    have hc := Ribbon.isCut_of_antiT_cut D.LH (d := p + (w + 1)) (by
      have := D.hws; omega) D.cK2
    rwa [h1M] at hc
  obtain ⟨hh1, hh2⟩ := free_heads_heights hχp hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS
    hspan cR cL
  have hM3 : 2 < M := two_lt_span_of_nonribbon_height_one hD hχp.1.1 hM2 hh1
  have hhM : heightB χ.D (M - 1) = 1 := heightB_pred hχp.1.1
  have hjh : heightB χ.D 0 = heightB χ.D 1 := by rw [heightB_zero_eq_one, hh1]
  have hjhR : heightB χ.D (M - 1 - 1) = heightB χ.D (M - 1) := by
    rw [hhM, show M - 1 - 1 = M - 2 by omega, hh2]
  have eM0 : Prof.span P₁ + 1 - (w + 1) = M * p := by omega
  have hLH_Mp : IsCut D.LH (M * p) := by
    have := Ribbon.isCut_of_antiT_cut D.LH (d := w + 1) (by have := D.hws; omega) D.cK0
    rwa [eM0] at this
  have hLH_Mpw : IsCut D.LH (M * p + (w + 1)) := by
    rw [show M * p + (w + 1) = Prof.span P₁ + 1 by omega]
    exact Operators.isCut_top _
  have haLH_Mp : IsCut (antiT D.LH) (M * p) :=
    Cell.isCut_antiT_of D.LH (d := M * p) (by
      rw [show Prof.span P₁ + 1 - M * p = w + 1 by omega]; simpa using D.cH0)
  have haLH_Mpw : IsCut (antiT D.LH) (M * p + (w + 1)) := by
    rw [show M * p + (w + 1) = Prof.span P₁ + 1 by omega]
    exact Operators.isCut_top _
  have hLH_cuts : ∀ i, i ≤ M → (i = 0 ∨ i = 1 ∨ i = M - 1 ∨ i = M) →
      IsCut D.LH (i * p) ∧ IsCut D.LH (i * p + (w + 1)) ∧
      IsCut (antiT D.LH) (i * p) ∧ IsCut (antiT D.LH) (i * p + (w + 1)) := by
    intro i hi hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cH0,
        by rw [zero_mul]; exact Strip.isCut_zero' _, by rw [zero_mul, zero_add]; exact D.cK0⟩
    · refine ⟨by simpa using D.cH1, by simpa using D.cH2,
        by simpa using D.cK1, by simpa using D.cK2⟩
    · refine ⟨by rw [hLH]; exact cL, ?_, ?_, ?_⟩
      · have hc := Ribbon.isCut_of_antiT_cut D.LH (d := p) (by have := D.hws; omega) D.cK1
        rwa [show Prof.span P₁ + 1 - p = (M - 1) * p + (w + 1) by
          have := rev' (M - 1) (by omega)
          rw [show M - (M - 1) = 1 by omega, one_mul] at this
          omega] at hc
      · exact Cell.isCut_antiT_of D.LH (d := (M - 1) * p) (by
          rw [show Prof.span P₁ + 1 - (M - 1) * p = p + (w + 1) by exact hM1]
          exact D.cH2)
      · exact Cell.isCut_antiT_of D.LH (d := (M - 1) * p + (w + 1)) (by
          rw [show Prof.span P₁ + 1 - ((M - 1) * p + (w + 1)) = p by
            have := rev' (M - 1) (by omega)
            rw [show M - (M - 1) = 1 by omega, one_mul] at this
            exact this]
          exact D.cH1)
    · exact ⟨hLH_Mp, hLH_Mpw, haLH_Mp, haLH_Mpw⟩
  have tr := fun i hi hc =>
    cutPair_transfer_back D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ
      (hLH_cuts i hi hc).1 (hLH_cuts i hi hc).2.2.1
  have trw := fun i hi hc =>
    cutPair_transfer_back D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ
      (hLH_cuts i hi hc).2.1 (hLH_cuts i hi hc).2.2.2
  refine ⟨hM3, hsp, fun i hi hc => ?_, fun i hi hc => ?_, hjh, hjhR, hLH_Mp, hLH_Mpw, haLH_Mp, haLH_Mpw⟩
  · rw [← hLF]; exact ⟨(tr i hi hc).1, (trw i hi hc).1⟩
  · rw [← hLF]; exact ⟨(tr i hi hc).2, (trw i hi hc).2⟩

/-- On a head board whose first row vanishes above `d`, no initial signature of span `d' > d`
exists. -/
theorem not_readSig_of_row0_zero {m w a d : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hwa : a + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1)))
    (hrow : ∀ y : Fin (w + 1), d < (y : ℕ) → (HeadBoard.ofWindow he hweak hL hwa ca caw).L 0 y = 0) :
    ∀ d', d < d' → d' ≤ w → ¬ ReadSig L a d' := by
  intro d' hd1 hd2 hRS
  have h := hrow ⟨d', by omega⟩ hd1
  apply hRS.2
  have hb : (HeadBoard.ofWindow he hweak hL hwa ca caw).L 0 ⟨d', by omega⟩ =
      Operators.blk L a a (d' + 1) 0 (Fin.last d') := by
    change Operators.blk L a a (w + 1) 0 ⟨d', by omega⟩ =
      Operators.blk L a a (d' + 1) 0 (Fin.last d')
    simp only [Operators.blk, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_last]
  rwa [← hb]

/-- From `hrS`, `hrT` on the source first heads `1 * p`, the bare first rows of the source
heads at `(M - 1) * p` vanish above `d` as well. -/
theorem source_head_M1_row0_vanish {r p w d : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχp : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P₁.cells) (hwid : χ.ω.width = w)
    (hw0 : 0 < w) (hM3 : 2 < span χ.D) (hsp : Prof.span P₁ = span χ.D * p + w)
    (cutsF : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
        IsCut (Prof.properPaddedInverse P₁) (i * p + (w + 1)))
    (cutsG : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (w + 1)))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0 y = 0)
    (hdw : d < w) :
    ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) ((span χ.D - 1) * p) ((span χ.D - 1) * p)
          (w + 1) 0 y = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) ((span χ.D - 1) * p)
          ((span χ.D - 1) * p) (w + 1) 0 y = 0 := by
  classical
  subst hwid
  obtain ⟨-, -, -, hp2, -⟩ := hχp.span_data hch
  set M := span χ.D with hMdef
  have hcP : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := hrS (Fin.last χ.ω.width) (by simp; omega)
  have hcM : Operators.blk (Prof.properPaddedInverse P₁) ((M - 1) * p) ((M - 1) * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
    have h := hrT (Fin.last χ.ω.width) (by simp; omega)
    have e1 : (M - 1) * p + (χ.ω.width + 1) + 1 * p = Prof.span P₁ + 1 := by
      have : M * p = (M - 1) * p + p := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    rw [Operators.blk_antiT (Prof.properPaddedInverse P₁) e1, antiT_apply, Fin.rev_last,
      Fin.rev_zero] at h
    exact h
  have hneq := source_heads_eq_loc hχp hch P₁ 0 (SkewGluing.translate_zero).symm hw0 (J := M - 1)
    (fun i hi hc => ⟨(cutsF i hi.le (by omega)).1, (cutsF i hi.le (by omega)).2,
      (cutsG i hi.le (by omega)).1, (cutsG i hi.le (by omega)).2⟩)
    (fun t ht1 htM hc => by rcases hc with rfl | rfl; exact hcP; exact hcM)
  have hneutral : ∀ i, 1 ≤ i → i < M →
      (i = M - 1 ∨ i = 1 ∨ i = M - (M - 1) ∨ i = M - 1) →
      headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width i =
        headLists (wordX P₁.cells) (wordY P₁.cells) p χ.ω.width 1 := by
    intro i hi1 hiM hiS
    by_cases h : i = M - 1
    · exact hneq i hi1 hiM h
    · have : i = 1 := by omega
      rw [this]
  have hbd : ∀ i, i ≤ M → i * p ≤ M * p := fun i hi => Nat.mul_le_mul_right p hi
  have hwM1 : (M - 1) * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by
    have := hbd (M - 1) (by omega); omega
  have hw1 : 1 * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by
    have := hbd 1 (by omega); omega
  obtain ⟨sC, sI, sCr, sIr⟩ := head_sel_eq_loc P₁ hsp (by omega) (j := M - 1) (j' := 1)
    (by omega) (by omega) le_rfl (by omega) hneutral hwM1 hw1
  have hPF := Prof.isPaddedInverse_properPaddedInverse P₁
  obtain ⟨hPF', -, -⟩ := board_antiT hPF (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)
  have hblkP : Operators.blk (Prof.properPaddedInverse P₁) ((M - 1) * p) ((M - 1) * p)
      (χ.ω.width + 1) =
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) :=
    blk_eq_of_winSel hPF hwM1 hw1 (cutsF (M - 1) (by omega) (by omega)).1
      (cutsF (M - 1) (by omega) (by omega)).2 (cutsF 1 (by omega) (by omega)).1
      (cutsF 1 (by omega) (by omega)).2 sC sI
  have hblkT : Operators.blk (antiT (Prof.properPaddedInverse P₁)) ((M - 1) * p) ((M - 1) * p)
      (χ.ω.width + 1) =
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (χ.ω.width + 1) :=
    blk_eq_of_winSel hPF' hwM1 hw1 (cutsG (M - 1) (by omega) (by omega)).1
      (cutsG (M - 1) (by omega) (by omega)).2 (cutsG 1 (by omega) (by omega)).1
      (cutsG 1 (by omega) (by omega)).2 sIr sCr
  intro y hy
  rw [hblkP, hblkT]
  exact ⟨hrS y hy, hrT y hy⟩

/-- **The bare first rows of the source terminal heads `M * p` vanish above `d`**, when the
source first heads `1 * p` vanish above `d`. -/
theorem source_terminal_row0_vanish {r p w d : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχp : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P₁.cells) (hwid : χ.ω.width = w)
    (hw0 : 0 < w) (hM3 : 2 < span χ.D) (hsp : Prof.span P₁ = span χ.D * p + w)
    (cutsF : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (Prof.properPaddedInverse P₁) (i * p) ∧
        IsCut (Prof.properPaddedInverse P₁) (i * p + (w + 1)))
    (cutsG : ∀ i, i ≤ span χ.D → (i = 0 ∨ i = 1 ∨ i = span χ.D - 1 ∨ i = span χ.D) →
      IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse P₁)) (i * p + (w + 1)))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0 y = 0)
    (hdw : d < w) :
    ∀ y : Fin (w + 1), d < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (span χ.D * p) (span χ.D * p) (w + 1) 0 y = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (span χ.D * p) (span χ.D * p)
          (w + 1) 0 y = 0 := by
  classical
  subst hwid
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := hχp.span_data hch
  set M := span χ.D with hMdef
  have hrowT := source_head_M1_row0_vanish hχp hch rfl hw0 hM3 hsp cutsF cutsG hrS hrT hdw
  have hPF := Prof.isPaddedInverse_properPaddedInverse P₁
  obtain ⟨eF, heF, hwF'⟩ := Windows.exists_sorted_weak_pairing hPF
  have hPF' := (board_antiT hPF (Prof.properPadded_zero_notMem P₁)
    (Prof.properPadded_last_notMem P₁)).1
  have hw1 : 1 * p + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by
    have := Nat.mul_le_mul_right p (show 1 ≤ M by omega); omega
  have hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse P₁) (1 * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse P₁)) (1 * p) d' := by
    intro d' hd1 hd2
    refine ⟨not_readSig_of_row0_zero heF hwF' hPF hw1 (cutsF 1 (by omega) (by omega)).1
        (cutsF 1 (by omega) (by omega)).2 (fun y hy => hrS y hy) d' hd1 hd2,
      not_readSig_of_row0_zero (turnPair_mono eF heF) (turnPair_weak eF hwF') hPF' hw1
        (cutsG 1 (by omega) (by omega)).1 (cutsG 1 (by omega) (by omega)).2
        (fun y hy => hrT y hy) d' hd1 hd2⟩
  have cR : IsCut (Prof.properPaddedInverse P₁) (p + (χ.ω.width + 1)) := by
    simpa only [one_mul] using (cutsF 1 (by omega) (by omega)).2
  have cL : IsCut (Prof.properPaddedInverse P₁) ((M - 1) * p) :=
    (cutsF (M - 1) (by omega) (by omega)).1
  obtain ⟨hh1, hh2⟩ := free_heads_heights hχp hch P₁ P₁ 0 (SkewGluing.translate_zero).symm rfl
    rfl cR cL
  have hhM : heightB χ.D (M - 1) = 1 := heightB_pred hχp.1.1
  have hjh : heightB χ.D (1 - 1) = heightB χ.D 1 := by
    rw [Nat.sub_self, heightB_zero_eq_one, hh1]
  have hjhR : heightB χ.D (M - 1 - 1) = heightB χ.D (M - 1) := by
    rw [hhM, show M - 1 - 1 = M - 2 by omega, hh2]
  exact source_terminal_rows_vanish hχp hch P₁ 0 (SkewGluing.translate_zero).symm hPF eF heF hwF'
    (by omega) hjh hjhR
    (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsF j hj hjs)
    (fun t' ⟨j, hj, ht', hjs⟩ => by rw [ht']; exact cutsG j hj hjs)
    hrowT hmax

/-- **The bare first rows of the mate terminal heads `M * p` vanish above `d`**, from the
same vanishing on the source terminal heads (`common_P_sum` and `row0_vanish_above`). -/
theorem mate_terminal_row0_vanish {m w a d : ℕ} {C I CF IF : Finset (Fin (m + 1))}
    {L LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I} {eF : CF ≃ IF}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m L jtSeries))
    (hwa : a + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1)))
    (ka : IsCut (antiT L) a) (kaw : IsCut (antiT L) (a + (w + 1)))
    (fa : IsCut LF a) (faw : IsCut LF (a + (w + 1)))
    (ga : IsCut (antiT LF) a) (gaw : IsCut (antiT LF) (a + (w + 1)))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF hF hwa fa faw).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT hF h0F hlastF).1 hwa ga gaw).L 0 y = 0) :
    (∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hwa ca caw).L 0 y = 0) ∧
    (∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hwa ka kaw).L 0 y = 0) := by
  classical
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlastF
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hP := common_P_sum hF hL h0F h0 hlastF hlast hH0 hχ (exists_letter_derivation m)
    (exists_variation m)
  have hsum : ∀ y : ℕ, dDiag (mulMat w (unitU m L jtSeries)⁻¹ *
        (HeadBoard.ofWindow he hweak hL hwa ca caw).L * mulMat w (valueV m L jtSeries)) y 0 +
      dDiag (mulMat w (unitU m (antiT L) jtSeries)⁻¹ *
        (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak) hL' hwa ka kaw).L *
        mulMat w (valueV m (antiT L) jtSeries)) y 0 =
      dDiag (mulMat w (unitU m LF jtSeries)⁻¹ *
        (HeadBoard.ofWindow heF hwF hF hwa fa faw).L * mulMat w (valueV m LF jtSeries)) y 0 +
      dDiag (mulMat w (unitU m (antiT LF) jtSeries)⁻¹ *
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' hwa ga gaw).L *
        mulMat w (valueV m (antiT LF) jtSeries)) y 0 := by
    intro y
    rw [← projOp_head he hweak hL h0 hwa ca caw,
      ← projOp_head (turnPair_mono e he) (turnPair_weak e hweak) hL' h0' hwa ka kaw,
      ← projOp_head heF hwF hF h0F hwa fa faw,
      ← projOp_head (turnPair_mono eF heF) (turnPair_weak eF hwF) hF' h0F' hwa ga gaw]
    by_cases hy : y ≤ w
    · have hblk : Operators.blk (projOp m L jtSeries) a a (w + 1) +
          Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1) =
          Operators.blk (projOp m LF jtSeries) a a (w + 1) +
          Operators.blk (projOp m (antiT LF) jtSeries) a a (w + 1) := by
        rw [← blk_add, ← blk_add, hP]
      have hd := congrFun (congrFun hblk 0) ⟨y, by omega⟩
      simp only [Matrix.add_apply] at hd
      have e : ∀ P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
          dDiag (Operators.blk P a a (w + 1)) y 0 =
            Operators.blk P a a (w + 1) 0 ⟨y, by omega⟩ := fun P => by
        unfold dDiag; rw [dif_pos (by omega)]; simp [Fin.ext_iff]
      rw [e, e, e, e]
      exact hd
    · unfold dDiag
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have h := row0_vanish_above _ _ _ _ _ _ _ _ _ _ _ _ (gauge_inv_const hL h0) (valueV_const hL h0)
    (gauge_inv_const hL' h0') (valueV_const hL' h0') (gauge_inv_const hF h0F) (valueV_const hF h0F)
    (gauge_inv_const hF' h0F') (valueV_const hF' h0F') hsum d hrS hrT
  exact ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩

end SkewRestorationClock.Cell
