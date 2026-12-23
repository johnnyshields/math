/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/RotNrEitherNW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.RotNrFinalFirst
import SkewRestorationClock.Cell.RotNrFinalNW
import SkewRestorationClock.Cell.AdmCellFinalFirst
import SkewRestorationClock.Cell.AdmCellFinalNW
import SkewRestorationClock.Cell.RotNrEitherFirst
import SkewRestorationClock.Cell.TotalsFor

/-!
# `prop:admission` in the cell setting: either read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "By the one-start argument and `lem:two-starts`, only the two free first heads
remain. [...] It suffices that the first internal head in one read lie between its actual caps."

`prop_admission_cell_one_first`: the case `k = 1` of `prop_admission_cell_final_first` (a cell starts at the first head
in a read), with the operator condition of the one-start argument `hOne` as input.

`prop_admission_cell_either_first`: the conclusion `AdmitsLegalMark p w K.cells` (a statement about `K`, the
same in both reads) in the cell setting, for every earliest start `k ≥ 1`.  For `k = 1` it is
`prop_admission_cell_one_first`.  For `k ≥ 2` it splits on the plain mate corner at the first head: nonzero,
`prop_admission_cell_final_first` with `hSpan` from `hSpan_of_cell` (its turned-read case is excluded by the
nonzero corner); zero, `prop_admission_cell_turn_first` (the half-turned data).  The unit and stop inputs are
given at the original data (`hUnit`, `hStop`) and at the half-turned data (`hUnitR`, `hStopR`).

The word hypotheses `hwF`, `hwL` of the original statements are replaced by `hib : HiniBlocks P₁ P₂ hspan w` (the initial blocks of the two reads); each statement is otherwise that of its original.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem prop_admission_cell_one_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk : k = 1) (hkM : k < M)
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
    -- the one-start case: the conclusion of the one-start argument for `K`
    (hOne : ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) ∨
        ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
        InKe w ((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) *ᵥ x)) :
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
    exact admitsLegalMark_of_heights K (by omega) hwp hconn hsK hHw hHp (hOne hone)




/-- **`prop:admission` in the cell setting, either read.** -/
theorem prop_admission_cell_either_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hStop : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      (∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
        (antiT (Prof.properPaddedInverse P₁)) (j * p) w d) ∧ StartCountsOff D heF hwF' d ∧
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    -- the unit and stop inputs at the half-turned data
    (hUnitR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hStopR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      (∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁.rotate)
        (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) w d) ∧ StartCountsOff D heF hwF' d ∧
      Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (projOp (Prof.span P₁.rotate) (antiT (castBoard P₂.rotate (rot_hspan hspan))) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    -- the one-start case: the conclusion of the one-start argument for `K`
    (hOne : ((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) ∨
        ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
        InKe w ((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) *ᵥ x)) :
    AdmitsLegalMark p w K.cells := by
  classical
  by_cases hk2 : 2 ≤ k
  · by_cases hplain : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0
    · exact prop_admission_cell_turn_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hplain hUnitR hStopR
    · obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
          obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
          rw [hwid] at hwp; exact hwp) hsK (by
          obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
          rw [hM, hwid] at hspF; rw [hM] at hM2
          have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
          have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
          omega) hWA
      refine prop_admission_cell_final_nw K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hUnit hStop ?_ hOne
      exact hSpan_of_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
        hearlyP hearlyT hattain
        (fun D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc => absurd hc hplain)
  · exact prop_admission_cell_one_nw K hS hχ hch hper hwid hM hspan (by omega) hkM hsK hKk hconn hc1
      hcp hWA hcells hKwin hearlyP hearlyT hattain hOne



end SkewRestorationClock.Cell
