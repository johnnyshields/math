/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellMain.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellStopBranch
import SkewRestorationClock.Cell.FreeStopTied

/-!
# `prop:admission` for two free first heads in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "By the one-start argument and `lem:two-starts`, only the two free first heads
remain. [...] For a top signature occurring once [...] If both top signatures coincide at positive span,
use the shorter pole argument of `lem:tied`. [...] The absent and unit cases use the same inclusion test
directly."

`prop_admission_two_free`: on a chart source and any Schur mate in the cell setting with the earliest start
`k ≥ 2` (heads `1, …, k - 1` free in both reads), `AdmitsLegalMark p w K.cells`, by the cases of the bare
first rows of the two source heads at the first internal window:
* both vanish above `0` and agree at `0` (absent or two unit signatures): `FirstRowZero`, no input
  (`firstRowZero_of_source`);
* both vanish above `0` and differ at `0` (a single unit signature): `FirstRowUnit`, with the
  `0`-diagonal of `lem:unique-end` (`hUnit`) as the input;
* a greatest `d > 0` with distinct entries, nonspanning (`d < w`): `FirstRowStop`
  (`firstRowStop_of_cell`: the stop at the earliest start, `lem_free_stop_chart_final`, the cuts, the
  paired end equality and `eq:free-first` derived from the setting), with the signature at each earlier
  window, the start counts of `lem:unique-end` and the vanishing of the two corners of the first head (the
  nonspanning case) (`hStop`) as the input;
* the same with `d = w` (a spanning first head): the inclusion (`hSpan`);
* a greatest `d > 0` with equal nonzero entries (tied): the inclusion by the pole argument of
  `lem:tied` (`hTied`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- The bare first rows of the two source heads vanish above `d`. -/
def SrcAbove {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) (d : ℕ) : Prop :=
  ∀ y : Fin (w + 1), d < (y : ℕ) →
    (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0 ∧
    (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0

/-- The bare first rows of the two source heads differ at `d`. -/
def SrcDiffer {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (d : Fin (w + 1)) : Prop :=
  (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 d ≠
    (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
      (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d

/-- The start counts of the colors of span `d` (`lem:unique-end`). -/
def StartCounts {m w s : ℕ} (D : EnterBoardData m w s) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ)) (d : ℕ) : Prop :=
  ∀ (e : D.CH ≃ D.IH)
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)),
    ∀ E : PoleExp, (E.b : ℕ) = d →
    (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).start E.s 0 +
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
    ∑ l ∈ Finset.range (w + 1),
        (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
      ∑ l ∈ Finset.range (w + 1), (HeadBoard.ofWindow he hweak D.hH
        (by have := D.hws; omega : 0 + (w + 1) ≤ m + 1)
        (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s l ∧
      (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
        (HeadBoard.ofWindow he hweak D.hH
          (by have := D.hws; omega : 0 + (w + 1) ≤ m + 1)
          (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s 0

theorem words_of_WA {n kk p w : ℕ} (P₂ : Profile n) (K : Profile kk) (hwp : w < p)
    (hsK : Prof.span K = p + w) (hpm : p ≤ Prof.span P₂)
    (hWA : Windows.WindowsAgree p K.cells P₂.cells) :
    (∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j) ∧
    (∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c)) := by
  have hKc := Profile.isConnectedSkew_cells K
  have hPc := Profile.isConnectedSkew_cells P₂
  have hsK' : span K.cells = p + w := (Prof.span_cells (P := K)).trans hsK
  have hsP' : span P₂.cells = Prof.span P₂ := Prof.span_cells (P := P₂)
  obtain ⟨h1, h2⟩ := words_of_windowsAgree hKc hPc (by omega) (by omega) (by omega) hWA
  refine ⟨fun j hj => ?_, fun c hc => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · have := h1 j hj0 hj
      exact ⟨this.1.symm, this.2.symm⟩
  · rcases Nat.eq_zero_or_pos c with rfl | hc0
    · rw [Nat.sub_zero, Nat.sub_zero, ← hsP', ← hsK', wordX_span hPc, wordY_span hPc,
        wordX_span hKc, wordY_span hKc]
      exact ⟨rfl, rfl⟩
    · have := h2 c hc0 hc
      rw [hsK', hsP'] at this
      exact ⟨this.1.symm, this.2.symm⟩

theorem prop_admission_two_free {r kk kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    -- the unit branch: the `0`-diagonal of `lem:unique-end`
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    -- the stop branch: the greatest signature at each earlier window and the start counts
    (hStop : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      (∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
        (antiT (Prof.properPaddedInverse P₁)) (j * p) w d) ∧ StartCounts D heF hwF' d ∧
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    -- the spanning first head: the inclusion
    (hSpan : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH)
    -- the tied branch: the pole argument of `lem:tied`
    (hTied : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)), SourceTied D heF hwF' →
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
        refine Or.inr (Or.inr (Or.inr (Or.inr (hTied D hLF hLH heF hwF' ?_))))
        refine ⟨d, hd0, hd, hdd, ?_⟩
        rcases hne with h | h
        · exact h
        · rw [hdd]; exact h
      · by_cases hdw : (d : ℕ) < χ.ω.width
        · right; right; right; left
          obtain ⟨hlo, hcount, hnsP, hnsM⟩ := hStop D hLF hLH heF hwF' d hd0 hdw (fun y hy => hd y hy) hdd
          exact firstRowStop_of_cell K hS hχ hch hper rfl rfl hspan hk2 hkM hsK hini hterm hcells
            hKwin hearlyP hearlyT hattain hwF hwL
            (c := χ.ω.width - d) (d := d) (by omega) (by omega) hd0 hlo hnsP hnsM D hLF hLH heF
            hwF' (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2) hdd hcount
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (hSpan D hLF hLH heF hwF' d hd0 (by omega) (fun y hy => hd y hy) hdd))))
  exact admission_of_profiles_none' P₁ P₂ K hKk hspan hp2 hwp (b := span χ.D * p)
    (by have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega); omega)
    (by omega) hw0 D hLH hmain (by rw [hLH]; exact cbM)
    (by rw [hLH]; simpa only [one_mul] using hfreeP) hconn hsK hc1 hcp hWA

end SkewRestorationClock.Cell
