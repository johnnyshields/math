/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/RotNrFinal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.RotNrSetting
import SkewRestorationClock.Cell.FreeStopTurn

/-!
# `prop:admission` for a first head that spans only in the turned read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "It suffices that the first internal head in one read lie between its actual caps."
The conclusion `AdmitsLegalMark p w K.cells` concerns `K` alone, not a read.

`prop_admission_cell_turn`: with the earliest start `k ≥ 2` and the plain mate corner at the first head zero,
`prop_admission_cell_final` applied to the half-turned data `P₁.rotate`, `P₂.rotate`, `K.rotate`, `χ.rotate`
gives a legal mark for `K.rotate`, hence for `K` (`admitsLegalMark_of_rotate`).  Every hypothesis of the
half-turned setting is a consequence of the original ones (`Cell/RotNrSetting`); the spanning input
`hSpan` of the half-turned data is `hSpan_of_cell`, its turned-read case being excluded by the zero
plain mate corner (the pair of mate corners is the pair of source corners).  The inputs `hUnitR`,
`hStopR` are the unit and stop inputs at the half-turned data.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- The spans of the half-turned profiles agree when those of the profiles do. -/
theorem rot_hspan {n : ℕ} {P₁ P₂ : Profile n} (hspan : Prof.span P₂ = Prof.span P₁) :
    Prof.span P₂.rotate = Prof.span P₁.rotate :=
  (span_rotate_eq (P := P₂)).trans (hspan.trans (span_rotate_eq (P := P₁)).symm)

theorem prop_admission_cell_turn {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
  have hwFR := rot_hwF hspan hwS hwL
  have hwLR := rot_hwL hspan hwS hwF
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
  have hOneR : ((∃ l, LargeComp P₂.rotate p w 1 l) ∧
        ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a + l = M - 1) ∨
      ((¬ ∃ l, LargeComp P₂.rotate p w 1 l) ∧ ∃ a l, LargeComp P₂.rotate p w a l ∧ a + l = M - 1) →
      ∀ x, rhoRow w (boardW (Prof.span K.rotate) (Prof.properPaddedInverse K.rotate) jtSeries) ⬝ᵥ x
          = 0 →
        InKe w ((headA (Prof.span K.rotate) w (Prof.properPaddedInverse K.rotate) jtSeries -
          headT (Prof.span K.rotate) w p (Prof.properPaddedInverse K.rotate) jtSeries) *ᵥ x) := by
    intro h
    exfalso
    rcases h with ⟨⟨l, hl⟩, -⟩ | ⟨-, a, l, hl, hal⟩
    · have := hearlyPR _ _ hl; omega
    · have := hearlyTR _ _ hl; omega
  have hres := prop_admission_cell_final (r := r) (kK := r' + 1) (P₁ := P₁.rotate)
    (P₂ := P₂.rotate) (k := k) (M := M) K.rotate hSR hχ.rotate hchR hPerR hwidR hMR hspR
    (by omega) hkM hsKR hKk (Profile.isConnectedSkew_cells K.rotate) hc1R hcpR hWAR hcellsR hKwinR
    hearlyPR hearlyTR hattainR hwFR hwLR hUnitR hStopR hSpanR hOneR
  exact admitsLegalMark_of_rotate K hres

end SkewRestorationClock.Cell
