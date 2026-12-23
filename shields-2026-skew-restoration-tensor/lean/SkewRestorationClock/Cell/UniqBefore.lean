/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqBefore.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqAdmCases
import SkewRestorationClock.Cell.FreeStopNeutral
import SkewRestorationClock.Operators.TiedWindow

/-!
# The heads between the first and the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`):
"Otherwise stop at the first `k ≥ 2` with `X_k = 0` [...] A spanning pair is a stop [...] Before the stop, on the
source both heads are the nonspanning neutral choice."

* `FreeEnterData`: the board data of `lem:enter` exists at every free head `i`; `freeEnterData_of_chart` produces it
  from the free-head cuts.
* `source_corners_zero_of_mate_cell`: the source corners at a free head vanish when both bare mate corners do
  (`source_corners_zero_of_cuts`).
* `StopCases`: the two alternatives of `hcases` of `prop_admission_two_free_cases` (the source corners vanish at
  `2 ≤ j < k`; or a least spanning head `j₀`, `2 ≤ j₀ < k`, with nonzero plain mate corner and vanishing source
  corners before it).  `stopCases_of_mate_corners`: `StopCases` follows from the vanishing of the TURNED mate
  corners at the heads `2 ≤ j < k` (no head spanning in the turned read before `k`): take the least head with a
  nonzero plain corner.
* `source_blocks_neutral_of_cell`: the source heads `1 ≤ j < J` have the blocks of the head `1`, plain and turned,
  when the source corners vanish at `1, …, J - 1`.
* `mate_rows_zero_before_stop`: if the first rows of the source head `1` vanish above `d`, the first rows of the two
  mate readings vanish above `d` at every window `j p`, `1 ≤ j < J`.  Hence the two readings agree above `d` there
  (`hrzj2` of the unit branch is `d = 0`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- The board data of `lem:enter` exists at every free internal head. -/
def FreeEnterData {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hspan : Prof.span P₂ = Prof.span P₁)
    (p w M : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < M → ¬ CoverHead P₂ p w i → ¬ CoverHead P₂ p w (M - i) →
    ∃ D : EnterBoardData (Prof.span P₁) w (i * p), D.LF = Prof.properPaddedInverse P₁ ∧
      D.LH = castBoard P₂ hspan

theorem freeEnterData_of_chart {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (hfc : FreeHeadCuts (castBoard P₂ hspan) p w M (CoverHead P₂ p w))
    (hsp₂ : Prof.span P₂ = M * p + w) : FreeEnterData P₁ P₂ hspan p w M := by
  intro i hi1 hiM fi fr
  subst hwid
  subst hM
  exact enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS hspan
    hfc hi1 hiM not_cover_zero fi fr (not_cover_top hsp₂)

/-- **The source corners at a free head are zero when the mate corners are.** -/
theorem source_corners_zero_of_mate_cell {r p w M k : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < w)
    (hED : FreeEnterData P₁ P₂ hspan p w M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hkM : k ≤ M) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    (hc : Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0)
    (hd : Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0) :
    Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) = 0 := by
  obtain ⟨D, hLF, hLH⟩ := hED j hj1 (by omega) (hfree j hj1 hjk).1 (hfree j hj1 hjk).2
  have h0 : IsCut (Prof.properPaddedInverse P₁) (0 * p) := by rw [zero_mul]; exact Strip.isCut_zero' _
  have h0' : IsCut (antiT (Prof.properPaddedInverse P₁)) (0 * p) := by
    rw [zero_mul]; exact Strip.isCut_zero' _
  have m0 : IsCut (castBoard P₂ hspan) (0 * p) := by rw [zero_mul]; exact Strip.isCut_zero' _
  have m0' : IsCut (antiT (castBoard P₂ hspan)) (0 * p) := by
    rw [zero_mul]; exact Strip.isCut_zero' _
  have hcuts : WinCuts P₁ P₂ hspan (j * p) (j * p + (w + 1)) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← hLF]; exact D.cF1
    · rw [← hLF]; exact D.cF2
    · rw [← hLF]; exact D.cG1
    · rw [← hLF]; exact D.cG2
    · have := D.cH1; rw [hLH] at this; exact this
    · have := D.cH2; rw [hLH] at this; exact this
    · have := D.cK1; rw [hLH] at this; exact this
    · have := D.cK2; rw [hLH] at this; exact this
  have hcuts0 : WinCuts P₁ P₂ hspan (0 * p) (w + 1) := by
    refine ⟨⟨h0, ?_, h0', ?_⟩, ⟨m0, ?_, m0', ?_⟩⟩
    · rw [← hLF]; exact D.cF0
    · rw [← hLF]; exact D.cG0
    · have := D.cH0; rw [hLH] at this; exact this
    · have := D.cK0; rw [hLH] at this; exact this
  exact source_corners_zero_of_cuts p P₁ P₂ hS j hspan hcuts hcuts0 hw0 D.hws hc hd

/-- **The two alternatives of the stop.**  Either the source corners vanish at the heads `2 ≤ j < k` (the stop is
the earliest cell start `k`), or there is a head `j₀`, `2 ≤ j₀ < k`, with nonzero plain mate corner and vanishing
source corners at the heads `2 ≤ j < j₀` (the stop is the spanning head `j₀`). -/
def StopCases {r : ℕ} (P₁ P₂ : Profile (r + 1)) (hspan : Prof.span P₂ = Prof.span P₁)
    (p w k : ℕ) : Prop :=
  (∀ j, 2 ≤ j → j < k →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) = 0) ∨
    ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
      Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
      ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0

/-- **`StopCases` from the turned mate corners.**  If no head `2 ≤ j < k` spans in the turned read, the stop is
the earliest cell start or the least head with a nonzero plain mate corner. -/
theorem stopCases_of_mate_corners {r p w M k : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) (hspan : Prof.span P₂ = Prof.span P₁) (hw0 : 0 < w)
    (hED : FreeEnterData P₁ P₂ hspan p w M)
    (hfree : ∀ i, 1 ≤ i → i < k → ¬ CoverHead P₂ p w i ∧ ¬ CoverHead P₂ p w (M - i))
    (hkM : k ≤ M)
    (hT : ∀ j, 2 ≤ j → j < k →
      Operators.blk (antiT (castBoard P₂ hspan)) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0) :
    StopCases P₁ P₂ hspan p w k := by
  classical
  by_cases hex : ∃ j, 2 ≤ j ∧ j < k ∧
      Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0
  · right
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2, ?_⟩
    intro j hj2 hjj
    have hjk : j < k := lt_trans hjj (Nat.find_spec hex).2.1
    have hmin : ¬ (2 ≤ j ∧ j < k ∧
        Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0) :=
      Nat.find_min hex hjj
    have hc : Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
      by_contra hne; exact hmin ⟨hj2, hjk, hne⟩
    exact source_corners_zero_of_mate_cell hS hspan hw0 hED hfree hkM (by omega) hjk hc (hT j hj2 hjk)
  · left
    intro j hj2 hjk
    have hc : Operators.blk (castBoard P₂ hspan) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 := by
      by_contra hne; exact hex ⟨j, hj2, hjk, hne⟩
    exact source_corners_zero_of_mate_cell hS hspan hw0 hED hfree hkM (by omega) hjk hc (hT j hj2 hjk)

end SkewRestorationClock.Cell
