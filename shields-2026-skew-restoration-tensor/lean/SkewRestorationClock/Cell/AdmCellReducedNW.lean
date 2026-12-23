/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellReducedNW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.AdmCellMainFirst
import SkewRestorationClock.Cell.AdmCellMainNW
import SkewRestorationClock.Cell.UniqAdmOffFirst
import SkewRestorationClock.Cell.UniqAdmOffNW
import SkewRestorationClock.Cell.UniqAdmFinalFirst
import SkewRestorationClock.Cell.UniqAdmFinalNW
import SkewRestorationClock.Cell.TotalsFor
import SkewRestorationClock.Cell.AdmCellReducedFirst

/-!
# `prop:admission` in the cell setting: the three cases, with the tied branch proved and the one-start case reduced to `eq:free-first`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "By the one-start argument and `lem:two-starts`, only the two free first heads
remain."

`prop_admission_cell_reduced_first`, with `k` the earliest start of a large interval in either read:
* `k ≥ 2`: both first heads free, `prop_admission_two_free_final_first` (start counts derived; the first-window signature and the corners of the stop branch derived by `largestOnceAt_of_src`, `mateCorners_zero_of_src`);
* `k = 1` and both reads start a cell at the first head: `lem_two_starts_paper` gives the operator
  condition `π Δ_+|_{R_0} = 0` for `K`, and `admitsLegalMark_of_heights` the mark;
* `k = 1` and exactly one read starts a cell: `lem_one_start_plus_paper` or `lem_one_start_turn_paper`
  gives the operator condition for `K` from `eq:free-first` of the free first head (`hFreeT`,
  `hFreeP`, inputs on the actual board of the mate), then `admitsLegalMark_of_heights`.

The word hypotheses `hwF`, `hwL` of the original statements are replaced by `hib : HiniBlocks P₁ P₂ hspan w` (the initial blocks of the two reads); each statement is otherwise that of its original.

The totals `hTot`, `hTotU` (`HTot`, `HTotU`: `MateTotals`, `MateTotalsUnit` on the board data of the source and the mate, under the premise of the branch) are inputs of the first-words chain that are not derived here; `hTotR`, `hTotUR` are the same for the half-turned pair.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem prop_admission_cell_reduced_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    -- the source corners at the windows `j p`, `2 ≤ j < k`
    (hcorn : ∀ j, 2 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) = 0)
    -- the stop branch: the last column of the gauged difference of the first head and the terminal head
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
  · obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
      hsK hini hterm hcells hKwin hearlyP hearlyT hattain
    refine prop_admission_two_free_final_nw (kk := 0) K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn
      hc1 hcp hWA hcells hKwin hearlyP hearlyT hattain hTot hcorn hUnit ?_ hSpan ?_
    · intro D hLF hLH eF heF hwF' d hd0 hdw hA hD
      obtain ⟨c1', c2'⟩ := mateCorners_zero_of_src hS hχ hch hper hwid hM hspan D hLF hLH heF hwF' d
        hd0 hdw hA
      refine ⟨?_, hlastCol D hLF hLH heF hwF' d hd0 hdw hA hD, c1', c2'⟩
      have := largestOnceAt_of_src D heF hwF' d hd0 hA hD
      rw [one_mul]
      rwa [hLF] at this
    intro D hLF hLH eF heF hwF' hST
    by_cases hc : Operators.blk D.LF p p (w + 1) 0 (Fin.last w) = 0
    · exact tiedIncl_of_cell hS hχ hch hper hwid hM hspan D hLF hLH heF hwF' hST hc
        (by rw [hLH]; simpa only [one_mul] using hfreeP)
    · exact tiedIncl_spanning_of_cell hS hχ hch hper hwid hM hspan D hLF hLH heF hwF' hST hc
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



end SkewRestorationClock.Cell
