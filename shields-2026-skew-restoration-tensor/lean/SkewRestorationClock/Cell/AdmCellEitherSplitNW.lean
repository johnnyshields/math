/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellEitherSplitNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.AdmCellEitherCasesFirst
import SkewRestorationClock.Cell.AdmCellEitherCasesNW
import SkewRestorationClock.Cell.UniqAdmCasesFirst
import SkewRestorationClock.Cell.UniqAdmCasesNW
import SkewRestorationClock.Cell.UniqAdmSpanningFirst
import SkewRestorationClock.Cell.UniqAdmSpanningNW
import SkewRestorationClock.Cell.UniqAdmFinalFirst
import SkewRestorationClock.Cell.UniqAdmFinalNW
import SkewRestorationClock.Cell.TotalsFor
import SkewRestorationClock.Cell.AdmCellEitherReducedFirst
import SkewRestorationClock.Cell.AdmCellEitherReducedNW
import SkewRestorationClock.Cell.AdmCellEitherSplitFirst

/-!
# `prop:admission` in the cell setting, either read, the stop inputs at the branch that uses them

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Otherwise stop at the first `k ≥ 2` with `X_k = 0` [...] A spanning pair is a stop".

`prop_admission_two_free_split_first` is `prop_admission_two_free_cases_first` with the corner alternative
`hcasesD` indexed by the board data of the first head and by its signature (`0 < d < w`, `SrcAbove`,
`SrcDiffer`): it is asked only when the first head has a nonspanning signature and the proof stops.
The branches of the first head that spans or is tied or has a unit signature do not ask for it.  The
tied branch is closed by `tiedIncl_of_cell`, `tiedIncl_spanning_of_cell`; the first-window signature and
the mate corners are derived.  `prop_admission_cell_either_split_first` is the combined statement for every
earliest start `k ≥ 1`; the inputs are `hUnit(R)`, `hcasesD(R)`, `hlastCol(R)`, `hFreeT`, `hFreeP`.

The word hypotheses `hwF`, `hwL` of the original statements are replaced by `hib : HiniBlocks P₁ P₂ hspan w` (the initial blocks of the two reads); each statement is otherwise that of its original.

The totals `hTot`, `hTotU` (`HTot`, `HTotU`: `MateTotals`, `MateTotalsUnit` on the board data of the source and the mate, under the premise of the branch) are inputs of the first-words chain that are not derived here; `hTotR`, `hTotUR` are the same for the half-turned pair.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

variable {m w s : ℕ}

theorem prop_admission_two_free_split_nw {r kk kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w) (hKk : 1 ≤ kK) (hconn : SkewGluing.IsConnectedSkew K.cells)
    (hc1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (hcp : IsCut (Prof.properPaddedInverse K) p)
    (hWA : Windows.WindowsAgree p K.cells P₂.cells)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTot : HTot P₁ P₂ hspan p w)
    (hcasesD : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    -- the unit branch: the `0`-diagonal of `lem:unique-end`
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hlastCol : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) p p (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) x (Fin.last w) = 0)
    -- the spanning first head: the inclusion
    (hSpan : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH) :
    AdmitsLegalMark p w K.cells := by
  classical
  obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hwid] at hwp; exact hwp) hsK (by
      obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hM, hwid] at hspF; rw [hM] at hM2
      have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) hWA
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  -- the board data of the first internal head
  have hD1 : ∃ D : EnterBoardData (Prof.span P₁) χ.ω.width (1 * p),
      D.LF = Prof.properPaddedInverse P₁ ∧ D.LH = castBoard P₂ hspan := by
    have hfc' : FreeHeadCuts (castBoard P₂ hspan) p χ.ω.width (span χ.D)
        (CoverHead P₂ p w) := by rw [hwid, hM]; exact hfc
    exact enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS hspan
      hfc' (j := 1) le_rfl (by rw [hM]; omega) not_cover_zero hfr.1
      (by rw [hM]; exact hfr.2) (by rw [hM]; exact not_cover_top hsp₂)
  subst hwid
  subst hM
  obtain ⟨D1, hF1, hH1⟩ := hD1
  obtain ⟨D, hLF, hLH⟩ := enterData_cast (one_mul p) D1
  rw [hF1] at hLF
  rw [hH1] at hLH
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  obtain ⟨eF, heF, hwF'⟩ := Windows.exists_sorted_weak_pairing D.hF
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  have hmain : FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D ∨
      TiedIncl D hw0 := by
    rcases signature_dichotomy
      (fun y => (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y)
      (fun y => (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y) with h0 | ⟨d, hd0, hd, hne⟩
    · by_cases h00 : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 =
          (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
            (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0
      · exact Or.inl (Compensation.firstRowZero_of_source D he hweak heF hwF'
          (fun y hy => (h0 y hy).1) (fun y hy => (h0 y hy).2) h00)
      · right; left
        have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
            ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
          fun k hk1 hkm => by
            obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
            exact ⟨Dk, hD⟩
        obtain ⟨hvP, hvM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF' D.hF
          D.h0F D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0
          D.cK0 D.cF0 D.cG0 hvar (fun y hy => (h0 y hy).1) (fun y hy => (h0 y hy).2)
        have hrz := firstRowSigAt_agree_of_bare D.LH (d := 0) D.hws D.cH1 D.cH2 D.cK1 D.cK2 hvP hvM
        exact ⟨hrz, hUnit D hLF hLH heF hwF' (fun y hy => h0 y hy) h00⟩
    · by_cases hdd : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 d =
          (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
            (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d
      · -- tied
        have hST : SourceTied D heF hwF' := by
          refine ⟨d, hd0, hd, hdd, ?_⟩
          rcases hne with h | h
          · exact h
          · rw [hdd]; exact h
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        by_cases hc : Operators.blk D.LF p p (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
        · exact tiedIncl_of_cell hS hχ hch hper rfl rfl hspan D hLF hLH heF hwF' hST hc
            (by rw [hLH]; simpa only [one_mul] using hfreeP)
        · exact tiedIncl_spanning_of_cell hS hχ hch hper rfl rfl hspan D hLF hLH heF hwF' hST hc
      · by_cases hdw : (d : ℕ) < χ.ω.width
        · right; right; right; left
          obtain ⟨hnsP, hnsM⟩ := mateCorners_zero_of_src hS hχ hch hper rfl rfl hspan D hLF hLH heF
            hwF' d hd0 hdw (fun y hy => hd y hy)
          have hlo : LargestOnceAt (Prof.properPaddedInverse P₁)
              (antiT (Prof.properPaddedInverse P₁)) (1 * p) χ.ω.width d := by
            have := largestOnceAt_of_src D heF hwF' d hd0 (fun y hy => hd y hy) hdd
            rw [one_mul]; rwa [hLF] at this
          have hcount := hlastCol D hLF hLH heF hwF' d hd0 hdw (fun y hy => hd y hy) hdd
          rcases hcasesD D hLF hLH heF hwF' d hd0 hdw (fun y hy => hd y hy) hdd with hcorn | ⟨j₀, hj₀, hj₀k, hsp, hc⟩
          · exact firstRowStop_of_cell_final_nw K hS hχ hch hper rfl rfl hspan hk2 hkM hsK hini hterm hcells
              hKwin hearlyP hearlyT hattain hTot
              (c := χ.ω.width - d) (d := d) (by omega) (by omega) hd0 hlo hcorn hnsP hnsM D hLF hLH heF
              hwF' (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2) hdd
              (fun x hx0 hx => by rw [hLH]; exact hcount x hx0 hx)
          · exact firstRowStop_of_cell_spanning_nw K hS hχ hch hper rfl rfl hspan hk2 hkM hsK hini hterm hcells
              hKwin hearlyP hearlyT hattain hTot
              (c := χ.ω.width - d) (d := d) (by omega) (by omega) hd0 hlo j₀ hj₀ hj₀k hsp hc hnsP hnsM D hLF hLH heF
              hwF' (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2) hdd
              (fun x hx0 hx => by rw [hLH]; exact hcount x hx0 hx)
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (hSpan D hLF hLH heF hwF' d hd0 (by omega) (fun y hy => hd y hy) hdd))))
  exact admission_of_profiles_none' P₁ P₂ K hKk hspan hp2 hwp (b := span χ.D * p)
    (by have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega); omega)
    (by omega) hw0 D hLH hmain (by rw [hLH]; exact cbM)
    (by rw [hLH]; simpa only [one_mul] using hfreeP) hconn hsK hc1 hcp hWA




theorem prop_admission_cell_split_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk1 : 1 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w) (hKk : 1 ≤ kK) (hconn : SkewGluing.IsConnectedSkew K.cells)
    (hc1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (hcp : IsCut (Prof.properPaddedInverse K) p)
    (hWA : Windows.WindowsAgree p K.cells P₂.cells)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTot : HTot P₁ P₂ hspan p w)
    -- the unit branch: the `0`-diagonal of `lem:unique-end`
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hcasesD : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    (hlastCol : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) p p (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) x (Fin.last w) = 0)
    -- the spanning first head: the inclusion
    (hSpan : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH)
    -- the one-start case: `eq:free-first` of the free first head, on the actual board of the mate
    (hFreeT : ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x)
    (hFreeP : ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) :
    AdmitsLegalMark p w K.cells := by
  classical
  obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hwid] at hwp; exact hwp) hsK (by
      obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hM, hwid] at hspF; rw [hM] at hM2
      have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) hWA
  by_cases hk2 : 2 ≤ k
  · exact prop_admission_two_free_split_nw (kk := 0) K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn
      hc1 hcp hWA hcells hKwin hearlyP hearlyT hattain hTot hcasesD hUnit hlastCol hSpan
  · have hk : k = 1 := by omega
    subst hk
    obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
    rw [hM, hwid] at hspF
    rw [hM] at hM2
    rw [hwid] at hwp
    have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
    have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
    have hp0 : 0 < p := by omega
    obtain ⟨r', rfl⟩ : ∃ r', kK = r' + 1 := ⟨kK - 1, by omega⟩
    have hHw : heightB K.cells w = 1 := by
      have := Domino.heightB_of_isCut K (d := w + 1) (by omega) (by omega) hc1
      simpa using this
    have hHp : heightB K.cells (p - 1) = 1 := Domino.heightB_of_isCut K hp0 (by omega) hcp
    have hcomp : ∀ a l, LargeComp P₂ p w a l → l = 1 ∧
        IsPosComp (profRows P₂, profCols P₂) (a * p) (a * p + (p + w)) :=
      fun a l h => largeComp_cell hp0 hcells h
    by_cases hboth : (∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1
    · obtain ⟨⟨l, hl⟩, ⟨a, l', hl', hal⟩⟩ := hboth
      obtain ⟨rfl, hc₁⟩ := hcomp 1 l hl
      obtain ⟨rfl, hc₂⟩ := hcomp a l' hl'
      have ha : a = M - 2 := by omega
      subst ha
      rw [one_mul] at hc₁
      have hop := lem_two_starts_paper (F := P₁.cells) (χ := χ) ⟨hχ, hper⟩ hch hwid P₁ P₂ K 0
        (SkewGluing.translate_zero).symm hS hspan.symm hsK hc1 hcp hini hterm ((M - 2) * p)
        (by have := Nat.mul_le_mul_right p (show 2 ≤ M by omega)
            have e : (M - 2) * p = M * p - 2 * p := Nat.sub_mul _ _ _
            omega)
        hc₁ hc₂
        (fun x h1 h2 => (hKwin _ hc₁).1 x h1 h2)
        (fun x hx => (hKwin _ hc₁).2 x hx)
        (fun x h1 h2 => (hKwin _ hc₂).1 x h1 h2)
        (fun x hx => (hKwin _ hc₂).2 x hx)
      exact admitsLegalMark_of_heights K (by omega) hwp hconn hsK hHw hHp hop
    · have hone : ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) ∨
          ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) := by
        rcases hattain with h | h
        · left; exact ⟨h, fun h' => hboth ⟨h, h'⟩⟩
        · right; exact ⟨fun h' => hboth ⟨h', h⟩, h⟩
      have hop : ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
          InKe w ((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) *ᵥ x) := by
        rcases hone with hL | hR
        · have hL' := hL
          obtain ⟨⟨l, hl⟩, -⟩ := hL
          obtain ⟨rfl, hc₁⟩ := hcomp 1 l hl
          rw [one_mul] at hc₁
          exact lem_one_start_plus_paper (F := P₁.cells) (χ := χ) ⟨hχ, hper⟩ hch hwid P₁ P₂ K 0
            (SkewGluing.translate_zero).symm hS hspan.symm hsK hc1 hcp hini hterm hc₁
            (fun x h1 h2 => (hKwin _ hc₁).1 x h1 h2) (fun x hx => (hKwin _ hc₁).2 x hx)
            (hFreeT hL')
        · have hR' := hR
          obtain ⟨-, ⟨a, l', hl', hal⟩⟩ := hR
          obtain ⟨rfl, hc₂⟩ := hcomp a l' hl'
          have ha : a = M - 2 := by omega
          subst ha
          exact lem_one_start_turn_paper (F := P₁.cells) (χ := χ) ⟨hχ, hper⟩ hch hwid P₁ P₂ K 0
            (SkewGluing.translate_zero).symm hS hspan.symm hsK hc1 hcp hini hterm ((M - 2) * p)
            (by have := Nat.mul_le_mul_right p (show 2 ≤ M by omega)
                have e : (M - 2) * p = M * p - 2 * p := Nat.sub_mul _ _ _
                omega)
            hc₂ (fun x h1 h2 => (hKwin _ hc₂).1 x h1 h2) (fun x hx => (hKwin _ hc₂).2 x hx)
            (hFreeP hR')
      exact admitsLegalMark_of_heights K (by omega) hwp hconn hsK hHw hHp hop




theorem prop_admission_cell_turn_split_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w) (hKk : 1 ≤ kK) (hconn : SkewGluing.IsConnectedSkew K.cells)
    (hc1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (hcp : IsCut (Prof.properPaddedInverse K) p)
    (hWA : Windows.WindowsAgree p K.cells P₂.cells)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTotR : HTot P₁.rotate P₂.rotate (rot_hspan hspan) p w)
    -- the plain mate corner at the first head is zero
    (hplain0 : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0)
    -- the unit and stop inputs at the half-turned data
    (hUnitR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hcasesDR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂.rotate (rot_hspan hspan)) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    (hlastColR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries) p p
            (w + 1) -
          Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries)
            (M * p) (M * p) (w + 1)) x (Fin.last w) = 0)
    :
    AdmitsLegalMark p w K.cells := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', kK = r' + 1 := ⟨kK - 1, by omega⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hspR := rot_hspan hspan
  -- the half-turned setting
  have hSR : P₁.rotate.schur = P₂.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  have hchR : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hwidR : χ.rotate.ω.width = w := (MarkedInner.width_rotate χ.ω).trans hwid
  have hMR : span χ.rotate.D = M := by
    show span (SkewGluing.rotate χ.D) = M
    rw [span_rotate]; exact hM
  have hsKR : Prof.span K.rotate = p + w := (span_rotate_eq (P := K)).trans hsK
  obtain ⟨hc1R, hcpR⟩ := rot_cuts K hsK hc1 hcp
  have hWAR := rot_WA K P₂ hWA
  have hcellsR := rot_hcells P₂ hcells
  have hKwinR := rot_hKwin P₂ K hsK hKwin
  have hearlyPR := rot_hearlyP hsp₂ hearlyT
  have hearlyTR := rot_hearlyT hsp₂ hearlyP
  have hattainR := rot_hattain hsp₂ (by omega) hattain
  have hspR' : Prof.span P₂.rotate = M * p + w := (span_rotate_eq (P := P₂)).trans hsp₂
  have hwS : w ≤ Prof.span P₁ := by
    have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  obtain ⟨hiniR, htermR⟩ := words_of_WA P₂.rotate K.rotate (by omega) hsKR (by
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) hWAR
  have hPerR : χ.rotate.period = p := hper
  -- the spanning input at the half-turned data
  have hSpanR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p),
      D.LF = Prof.properPaddedInverse P₁.rotate → D.LH = castBoard P₂.rotate hspR →
      ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) <
        (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH := by
    refine hSpan_of_cell (P₁ := P₁.rotate) (P₂ := P₂.rotate) (k := k) (M := M) K.rotate hSR
      hχ.rotate hchR hPerR hwidR hMR hspR hk2 hkM hsKR hiniR htermR hcellsR hKwinR hearlyPR
      hearlyTR hattainR ?_
    intro D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc0
    have hdl : d = Fin.last w := Fin.ext (by have := d.2; simp only [Fin.val_last]; omega)
    subst hdl
    have hdis := mate_corner_dichotomy hSR hspR D hLF (by simpa using hd0) (by omega)
      (by
        have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
        have := Nat.mul_le_mul_right p (show 2 ≤ M by omega)
        have : Prof.span P₁.rotate = M * p + w := (span_rotate_eq (P := P₁)).trans hsp
        omega) hdiff
    exfalso
    rcases hdis with h | ⟨-, h⟩
    · exact h hc0
    · apply h
      have h3 : Prof.span P₂.rotate.rotate = Prof.span P₁.rotate := by
        rw [Profile.rotate_rotate]; exact hspan.trans (span_rotate_eq (P := P₁)).symm
      have e : Operators.blk (antiT (castBoard P₂.rotate hspR)) (1 * p) (1 * p) (w + 1) =
          Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) := by
        rw [antiT_castBoard_rotate P₂.rotate hspR h3, blk_castBoard, Profile.rotate_rotate,
          blk_castBoard]
      rw [e]; exact hplain0
  have hFreeTR : ((∃ l, LargeComp P₂.rotate p w 1 l) ∧
        ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries) ⬝ᵥ x
          = 0 →
        Operators.blk (projOp (Prof.span P₂.rotate) (antiT (Prof.properPaddedInverse P₂.rotate))
            jtSeries) p p (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂.rotate) (antiT (Prof.properPaddedInverse P₂.rotate))
            jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
    intro h
    exfalso
    obtain ⟨⟨l, hl⟩, -⟩ := h
    have := hearlyPR _ _ hl; omega
  have hFreePR : ((¬ ∃ l, LargeComp P₂.rotate p w 1 l) ∧
        ∃ a l, LargeComp P₂.rotate p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries) ⬝ᵥ x
          = 0 →
        Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
    intro h
    exfalso
    obtain ⟨-, a, l, hl, hal⟩ := h
    have := hearlyTR _ _ hl; omega
  have hres := prop_admission_cell_split_nw (r := r) (kK := r' + 1) (P₁ := P₁.rotate)
    (P₂ := P₂.rotate) (k := k) (M := M) K.rotate hSR hχ.rotate hchR hPerR hwidR hMR hspR
    (by omega) hkM hsKR hKk (Profile.isConnectedSkew_cells K.rotate) hc1R hcpR hWAR hcellsR hKwinR
    hearlyPR hearlyTR hattainR hTotR hUnitR hcasesDR hlastColR hSpanR hFreeTR hFreePR
  exact admitsLegalMark_of_rotate K hres





theorem prop_admission_cell_either_split_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk1 : 1 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w) (hKk : 1 ≤ kK) (hconn : SkewGluing.IsConnectedSkew K.cells)
    (hc1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (hcp : IsCut (Prof.properPaddedInverse K) p)
    (hWA : Windows.WindowsAgree p K.cells P₂.cells)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTot : HTot P₁ P₂ hspan p w)
    (hTotR : HTot P₁.rotate P₂.rotate (rot_hspan hspan) p w)
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    -- the source corners at the windows `j p`, `2 ≤ j < k`
    (hcasesD : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    (hlastCol : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) p p (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) x (Fin.last w) = 0)
    -- the unit and stop inputs at the half-turned data
    (hUnitR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hcasesDR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂.rotate (rot_hspan hspan)) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    (hlastColR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries) p p
            (w + 1) -
          Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries)
            (M * p) (M * p) (w + 1)) x (Fin.last w) = 0)
    (hFreeT : ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x)
    (hFreeP : ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x)
    :
    AdmitsLegalMark p w K.cells := by
  classical
  by_cases hk2 : 2 ≤ k
  · by_cases hplain : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0
    · exact prop_admission_cell_turn_split_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hTotR hplain hUnitR hcasesDR hlastColR
    · obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
          obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
          rw [hwid] at hwp; exact hwp) hsK (by
          obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
          rw [hM, hwid] at hspF; rw [hM] at hM2
          have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
          have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
          omega) hWA
      refine prop_admission_cell_split_nw K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hTot hUnit hcasesD hlastCol ?_ hFreeT hFreeP
      exact hSpan_of_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
        hearlyP hearlyT hattain
        (fun D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc => absurd hc hplain)
  · exact prop_admission_cell_one_free_chain_nw K hS hχ hch hper hwid hM hspan (by omega) hkM hsK hKk hconn hc1
      hcp hWA hcells hKwin hearlyP hearlyT hattain hFreeT hFreeP




end SkewRestorationClock.Cell
