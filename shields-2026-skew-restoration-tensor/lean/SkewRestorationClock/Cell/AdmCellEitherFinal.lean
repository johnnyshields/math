/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellEitherFinal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellEitherClosed
import SkewRestorationClock.Cell.UniqStopRot

/-!
# `prop:admission` in the cell setting, either read, the stop cases from the dichotomy

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Otherwise stop at the first `k ≥ 2` with `X_k = 0` [...] A spanning pair is a stop".

`bareCorners_zero_of_src`: a nonspanning first head (`SrcAbove` at `d < w`) has both mate corners zero at
the first head.  `prop_admission_cell_open`, `prop_admission_cell_turn_open` are the original and
half-turned statements of `prop_admission_cell_closed`, `prop_admission_cell_turn_closed` whose
`StopCases` input is replaced by `StopCases` or a nonzero plain mate corner at the first head (then the
unit and stop branches are void).  `prop_admission_cell_either_final` takes neither `StopCases`:
`stopCases_either` gives `StopCases` for the original or for the half-turned data, and each of the
routes needs only its own.  `hED` and `hfree` are derived from the setting.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem bareCorners_zero_of_src {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan) {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (d : ℕ) (hdw : d < w) (hA : SrcAbove D heF hwF' d) :
    Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
  classical
  subst hwid
  subst hM
  have hchart : IsProperLegalOfPitch χ p := ⟨hχ, hper⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := hchart.span_data hch
  have hsp : Prof.span P₁ = span χ.D * p + χ.ω.width := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hp1 : 1 ≤ p := by omega
  have hMp2 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM2
  have cF1 : IsCut (Prof.properPaddedInverse P₁) p := hLF ▸ D.cF1
  have cF2 : IsCut (Prof.properPaddedInverse P₁) (p + (χ.ω.width + 1)) := hLF ▸ D.cF2
  have cG1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p := hLF ▸ D.cG1
  have cG2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (χ.ω.width + 1)) := hLF ▸ D.cG2
  have hcp := heights_of_cut4 P₁ (q := p) hp1 (by omega) cF1 cG1
  have hcpw := heights_of_cut4 P₁ (q := p + (χ.ω.width + 1)) (by omega) (by omega) cF2 cG2
  have wc1 : WinCuts P₁ P₂ hspan (1 * p) (1 * p + (χ.ω.width + 1)) := by
    refine winCuts_of_heights P₁ P₂ hS hspan (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hcp.1
    · rw [one_mul]; exact hcp.2
    · rw [show 1 * p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega]
      have := hcpw.1
      rwa [show p + (χ.ω.width + 1) - 1 = p + χ.ω.width by omega] at this
    · rw [show 1 * p + (χ.ω.width + 1) = p + (χ.ω.width + 1) by omega]; exact hcpw.2
  have hpair := source_mate_corner_pair p P₁ P₂ hS 1 hspan wc1 (by omega) (by omega)
  obtain ⟨a1, a2⟩ := hA (Fin.last χ.ω.width) (by simp; omega)
  have sP : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    rw [one_mul, ← hLF]; exact a1
  have sM : Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 := by
    rw [one_mul, ← hLF]; exact a2
  have mP : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (χ.ω.width + 1) 0
      (Fin.last χ.ω.width) = 0 ∧
      Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1.symm.trans sP, e2.symm.trans sM⟩
    · exact ⟨e2.symm.trans sM, e1.symm.trans sP⟩
  exact mP


theorem prop_admission_cell_open {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    -- the unit branch: the `0`-diagonal of `lem:unique-end`
    (hwpos : 0 < w)
    (hcases : StopCases P₁ P₂ hspan p w k ∨
      Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) ≠ 0)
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
  · obtain ⟨hiniU, htermU⟩ := words_of_WA P₂ K (by
        obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
        rw [hwid] at hwp; exact hwp) hsK (by
        obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
        rw [hM, hwid] at hspF; rw [hM] at hM2
        have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
        have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
        omega) hWA
    have hlastAll : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
        D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
        (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
          ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
        (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
        (d : Fin (w + 1)), (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
        ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
          (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) p p (w + 1) -
            Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
              (w + 1)) x (Fin.last w) = 0 := by
      intro D hLF hLH eF heF hwF' d hdw hA hD x hx0 hxd
      have := hlastCol_of_cell (d := d) (P₁ := P₁) (P₂ := P₂) (k := k) (M := M) K hS hχ hch hper hwid hM hspan hk2 hkM hsK hiniU htermU hcells hKwin hearlyP hearlyT hattain hwF hwL hdw D hLF hLH heF hwF'
        (fun y hy => (hA y hy).1) (fun y hy => (hA y hy).2) x hxd
      rw [hLH] at this
      exact this
    have hUnit' : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
        D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
        (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
          ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
        (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
          ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
        SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0 := by
      intro D hLF hLH eF heF hwF' hA hD
      rcases hcases with hcs | hnz
      · exact uniqueEndDiag_unit_closed (P₁ := P₁) (P₂ := P₂) (k := k) (M := M) K hS hχ hch hper hwid hM hspan hk2 hkM hsK hiniU htermU hcells hKwin hearlyP hearlyT hattain hwF hwL hwpos D hLF hLH heF hwF' hA hD hcs
      · exact absurd (bareCorners_zero_of_src hS hχ hch hper hwid hM hspan D hLF hLH heF hwF' 0 hwpos hA).1 hnz
    exact prop_admission_two_free_split (kk := 0) K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn
      hc1 hcp hWA hcells hKwin hearlyP hearlyT hattain hwF hwL (fun D hLF hLH eF heF hwF' d hd0 hdw hA hD => Or.elim hcases id
        (fun hnz => absurd (bareCorners_zero_of_src hS hχ hch hper hwid hM hspan D hLF hLH heF hwF' d hdw hA).1 hnz)) hUnit' 
      (fun D hLF hLH eF heF hwF' d hd0 hdw hA hD => hlastAll D hLF hLH heF hwF' d hdw hA hD) hSpan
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




theorem prop_admission_cell_turn_open {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hwpos : 0 < w)
    (hcasesR : StopCases P₁.rotate P₂.rotate (rot_hspan hspan) p w k ∨
      Operators.blk (castBoard P₂.rotate (rot_hspan hspan)) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) ≠ 0)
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
  have hlastAllR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate hspR → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (d : Fin (w + 1)), (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate hspR) jtSeries) p p (w + 1) -
          Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate hspR) jtSeries) (M * p) (M * p)
            (w + 1)) x (Fin.last w) = 0 := by
    intro D hLF hLH eF heF hwF' d hdw hA hD x hx0 hxd
    have := hlastCol_of_cell (d := d) (P₁ := P₁.rotate) (P₂ := P₂.rotate) (k := k) (M := M) K.rotate hSR hχ.rotate hchR hPerR hwidR hMR hspR hk2 hkM hsKR hiniR htermR hcellsR hKwinR hearlyPR hearlyTR hattainR hwFR hwLR hdw D hLF hLH heF hwF'
      (fun y hy => (hA y hy).1) (fun y hy => (hA y hy).2) x hxd
    rw [hLH] at this
    exact this
  have hUnitR' : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate hspR → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0 := by
    intro D hLF hLH eF heF hwF' hA hD
    rcases hcasesR with hcs | hnz
    · exact uniqueEndDiag_unit_closed (P₁ := P₁.rotate) (P₂ := P₂.rotate) (k := k) (M := M) K.rotate hSR hχ.rotate hchR hPerR hwidR hMR hspR hk2 hkM hsKR hiniR htermR hcellsR hKwinR hearlyPR hearlyTR hattainR hwFR hwLR hwpos D hLF hLH heF hwF' hA hD hcs
    · exact absurd (bareCorners_zero_of_src hSR hχ.rotate hchR hPerR hwidR hMR hspR D hLF hLH heF hwF' 0 hwpos hA).1 hnz
  have hres := prop_admission_cell_split (r := r) (kK := r' + 1) (P₁ := P₁.rotate)
    (P₂ := P₂.rotate) (k := k) (M := M) K.rotate hSR hχ.rotate hchR hPerR hwidR hMR hspR
    (by omega) hkM hsKR hKk (Profile.isConnectedSkew_cells K.rotate) hc1R hcpR hWAR hcellsR hKwinR
    hearlyPR hearlyTR hattainR hwFR hwLR hUnitR' (fun D hLF hLH eF heF hwF' d hd0 hdw hA hD => Or.elim hcasesR id
      (fun hnz => absurd (bareCorners_zero_of_src hSR hχ.rotate hchR hPerR hwidR hMR hspR D hLF hLH heF hwF' d hdw hA).1 hnz)) (fun D hLF hLH eF heF hwF' d hd0 hdw hA hD => hlastAllR D hLF hLH heF hwF' d hdw hA hD) hSpanR hFreeTR hFreePR
  exact admitsLegalMark_of_rotate K hres





theorem prop_admission_cell_either_final {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    (hwpos : 0 < w)
    -- the source corners at the windows `j p`, `2 ≤ j < k`
    -- the unit and stop inputs at the half-turned data
    (hsrcP : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁ P₂), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)))
    (hsrcM : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁.rotate P₂.rotate), s = p + w →
      SourceHeadSums St
        (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
        (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
            jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂.rotate)
            (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1)))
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
  have hFreeT := hFreeT_of_border_data K hS hχ hch hper hwid hM hsK hiniB htermB hcells hKwin hsrcM
  have hFreeP := hFreeP_of_border_data K hS hχ hch hper hwid hM hsK hiniB htermB hcells hKwin hsrcP
  by_cases hk2 : 2 ≤ k
  · obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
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
        · exact prop_admission_cell_open K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
            hWA hcells hKwin hearlyP hearlyT hattain hwF hwL hwpos (Or.inl hL)
            (hSpanOrig hturn hplain) hFreeT hFreeP
        · exact prop_admission_cell_turn_open K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1
            hcp hWA hcells hKwin hearlyP hearlyT hattain hwF hwL hplain hwpos (Or.inl hR)
      · rcases hdich with hL | hR
        · exact prop_admission_cell_turn_open K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1
            hcp hWA hcells hKwin hearlyP hearlyT hattain hwF hwL hplain hwpos (Or.inr (hnzR hturn))
        · exact prop_admission_cell_turn_open K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1
            hcp hWA hcells hKwin hearlyP hearlyT hattain hwF hwL hplain hwpos (Or.inl hR)
    · refine prop_admission_cell_open K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hwF hwL hwpos ?_ ?_ hFreeT hFreeP
      · rcases hdich with hL | hR
        · exact Or.inl hL
        · exact Or.inr hplain
      · exact hSpan_of_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
          hearlyP hearlyT hattain
          (fun D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc => absurd hc hplain)
  · exact prop_admission_cell_one_free K hS hχ hch hper hwid hM hspan (by omega) hkM hsK hKk hconn hc1
      hcp hWA hcells hKwin hearlyP hearlyT hattain hwF hwL hFreeT hFreeP



end SkewRestorationClock.Cell
