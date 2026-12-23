/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellEitherFinalKNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.AdmCellEitherFinalFirst
import SkewRestorationClock.Cell.AdmCellEitherFinalNW
import SkewRestorationClock.Cell.TotalsFor
import SkewRestorationClock.Cell.AdmCellEitherReducedFirst
import SkewRestorationClock.Cell.AdmCellEitherReducedNW
import SkewRestorationClock.Cell.AdmCellEitherFinalKFirst

/-!
# `prop:admission` in the cell setting, either read: no border-data input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`prop_admission_cell_either_final_hini` is `prop_admission_cell_either_final_base_first` without `hsrcP`, `hsrcM`: for `k ≥ 2`
the free-first statements `hFreeT`, `hFreeP` hold vacuously (`hearlyP`, `hearlyT`), and for `k = 1` they are
`hFreeT_of_border_data_all`, `hFreeP_of_border_data_all`, which take only the cell setting.  The only input
beyond the setting is `hwpos`.

The word hypotheses `hwF`, `hwL` of the original statements are replaced by `hib : HiniBlocks P₁ P₂ hspan w` (the initial blocks of the two reads); each statement is otherwise that of its original.

The totals `hTot`, `hTotU` (`HTot`, `HTotU`: `MateTotals`, `MateTotalsUnit` on the board data of the source and the mate, under the premise of the branch) are inputs of the first-words chain that are not derived here; `hTotR`, `hTotUR` are the same for the half-turned pair.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem prop_admission_cell_either_final_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hTotU : HTotU P₁ P₂ hspan p w)
    (hTotR : HTot P₁.rotate P₂.rotate (rot_hspan hspan) p w)
    (hTotUR : HTotU P₁.rotate P₂.rotate (rot_hspan hspan) p w)
    (hwpos : 0 < w)
    -- the source corners at the windows `j p`, `2 ≤ j < k`
    -- the unit and stop inputs at the half-turned data
    :
    AdmitsLegalMark p w K.cells := by
  classical
  obtain ⟨hiniB, htermB⟩ := words_of_WA P₂ K (by
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hwid] at hwp; exact hwp) hsK (by
      obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hM, hwid] at hspF; rw [hM] at hM2
      have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) hWA
  by_cases hk2 : 2 ≤ k
  · have hFreeT : ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
        ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
              (w + 1) *ᵥ x =
            Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
              (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
      rintro ⟨⟨l, hl⟩, -⟩
      have := hearlyP 1 l hl; omega
    have hFreeP : ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
        ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
              (w + 1) *ᵥ x =
            Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
              (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
      rintro ⟨-, a, l, hl, hal⟩
      have := hearlyT a l hl; omega
    obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
        obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
        rw [hwid] at hwp; exact hwp) hsK (by
        obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
        rw [hM, hwid] at hspF; rw [hM] at hM2
        have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
        have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
        omega) hWA
    obtain ⟨hfc, -⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells
      hKwin hearlyP hearlyT hattain
    obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
    rw [hM, hwid] at hspF
    rw [hM] at hM2
    have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
    have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
    have hED := freeEnterData_of_chart hS hχ hch hper hwid hM hspan hfc hsp₂
    have hdich := stopCases_either hS hspan hwpos hED (free_before_start hearlyP hearlyT) hkM.le
    have hSpanOrig : Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (w + 1) 0
        (Fin.last w) = 0 → (Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0
        (Fin.last w) = 0) → ∀ (D : EnterBoardData (Prof.span P₁) w p),
        D.LF = Prof.properPaddedInverse P₁ →
        D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
        (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
          ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
        (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
          ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
        0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
        Incl w p (by have := D.hws; omega) D.hws D.CH D.IH := by
      intro hturn hplain0
      refine hSpan_of_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
        hearlyP hearlyT hattain ?_
      intro D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc0
      have hdl : d = Fin.last w := Fin.ext (by have := d.2; simp only [Fin.val_last]; omega)
      subst hdl
      have hdis := mate_corner_dichotomy hS hspan D hLF hwpos (by omega)
        (by have := Nat.mul_le_mul_right p (show 2 ≤ M by omega); omega) hdiff
      exfalso
      rcases hdis with h | ⟨-, h⟩
      · exact h hc0
      · exact h hturn
    have hnzR : Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) ≠ 0 →
        Operators.blk (castBoard P₂.rotate (rot_hspan hspan)) (1 * p) (1 * p) (w + 1) 0
          (Fin.last w) ≠ 0 := by
      intro h
      rw [corner_rot_mate_plain P₂ (rot_hspan hspan), ← blk_antiT_castBoard P₂ hspan]
      exact h
    by_cases hplain : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0
    · by_cases hturn : Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (w + 1) 0
          (Fin.last w) = 0
      · rcases hdich with hL | hR
        · exact prop_admission_cell_open_nw K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
            hWA hcells hKwin hearlyP hearlyT hattain hTot hTotU hwpos (Or.inl hL)
            (hSpanOrig hturn hplain) hFreeT hFreeP
        · exact prop_admission_cell_turn_open_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1
            hcp hWA hcells hKwin hearlyP hearlyT hattain hTotR hTotUR hplain hwpos (Or.inl hR)
      · rcases hdich with hL | hR
        · exact prop_admission_cell_turn_open_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1
            hcp hWA hcells hKwin hearlyP hearlyT hattain hTotR hTotUR hplain hwpos (Or.inr (hnzR hturn))
        · exact prop_admission_cell_turn_open_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1
            hcp hWA hcells hKwin hearlyP hearlyT hattain hTotR hTotUR hplain hwpos (Or.inl hR)
    · refine prop_admission_cell_open_nw K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hTot hTotU hwpos ?_ ?_ hFreeT hFreeP
      · rcases hdich with hL | hR
        · exact Or.inl hL
        · exact Or.inr hplain
      · exact hSpan_of_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
          hearlyP hearlyT hattain
          (fun D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc => absurd hc hplain)
  · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hFreeT := hFreeT_of_border_data_all K hS hχ hch hper hwid hM hsK hiniB htermB hcells hKwin
    have hFreeP := hFreeP_of_border_data_all K hS hχ hch hper hwid hM hsK hiniB htermB hcells hKwin
    exact prop_admission_cell_one_free_chain_nw K hS hχ hch hper hwid hM hspan (by omega) hkM hsK hKk hconn hc1
      hcp hWA hcells hKwin hearlyP hearlyT hattain hFreeT hFreeP






end SkewRestorationClock.Cell
