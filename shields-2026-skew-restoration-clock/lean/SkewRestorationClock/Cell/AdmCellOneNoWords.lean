/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmCellEitherReduced

/-!
# The one-start case of `prop:admission` with no comparison of the words of the source and the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`,
`lem:two-starts`, the one-start case): when the first or the last head of the mate starts a cell (the
earliest start is `k = 1`), the argument uses the windows of `K` of the mate (`words_of_WA`) and the chart
source through the paired sums (`lem_two_starts_paper`, `lem_one_start_plus_paper`,
`lem_one_start_turn_paper`); the first and last `w + 1` words of the source and of the mate do not enter.

`prop_admission_cell_one_free_nw` is `prop_admission_cell_one_free` without the binders `hwF`, `hwL`, which
the proof never used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem prop_admission_cell_one_free_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
