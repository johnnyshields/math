/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SpanNrCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.TiedNrCell
import SkewRestorationClock.Cell.AdmCellSpan
import SkewRestorationClock.Cell.AdmCellMain

/-!
# The spanning first head with distinct source corners, in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads, `lem:span-head`): "A spanning pair is a stop by the residue proof
of `lem:span-head`."

`mate_corner_dichotomy`: if the source corners `(0, w)` of the first head differ in the two reads, then
the plain mate corner at the first head is nonzero, or it is zero and the turned mate corner is nonzero
(the pair of source corners is the pair of mate corners).  In particular the plain mate corner is nonzero
whenever both source corners are nonzero.

`span_incl_of_cell`: the spanning input `hSpan` of `prop_admission_cell_final` holds whenever the plain
mate corner at the first head is nonzero (`incl_of_corner_cell`), and this is the case unless the plain
mate corner is zero, which leaves exactly the turned-read spanning case.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The mate corners at the first head from the source corners.** -/
theorem mate_corner_dichotomy {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} (hS : P₁.schur = P₂.schur)
    (hspan : Prof.span P₂ = Prof.span P₁) (D : EnterBoardData (Prof.span P₁) w p)
    (hLF : D.LF = Prof.properPaddedInverse P₁) (hw0 : 0 < w) (hp1 : 1 ≤ p)
    (hlt : p + (w + 1) ≤ Prof.span P₁)
    (hdiff : Operators.blk D.LF p p (w + 1) 0 (Fin.last w) ≠
      Operators.blk (antiT D.LF) p p (w + 1) 0 (Fin.last w)) :
    Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      (Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (castBoard P₂ hspan)) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) ≠ 0) := by
  rw [hLF] at hdiff
  have cF1 : IsCut (Prof.properPaddedInverse P₁) p := hLF ▸ D.cF1
  have cF2 : IsCut (Prof.properPaddedInverse P₁) (p + (w + 1)) := hLF ▸ D.cF2
  have cG1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p := hLF ▸ D.cG1
  have cG2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)) := hLF ▸ D.cG2
  have hcp := heights_of_cut4 P₁ (q := p) hp1 (by omega) cF1 cG1
  have hcpw := heights_of_cut4 P₁ (q := p + (w + 1)) (by omega) hlt cF2 cG2
  have wc1 : WinCuts P₁ P₂ hspan (1 * p) (1 * p + (w + 1)) := by
    refine winCuts_of_heights P₁ P₂ hS hspan (Or.inr ⟨by omega, by omega, ?_, ?_⟩)
      ⟨by omega, by omega, ?_, ?_⟩
    · simpa using hcp.1
    · rw [one_mul]; exact hcp.2
    · rw [show 1 * p + (w + 1) - 1 = p + w by omega]
      have := hcpw.1
      rwa [show p + (w + 1) - 1 = p + w by omega] at this
    · rw [show 1 * p + (w + 1) = p + (w + 1) by omega]; exact hcpw.2
  have hpair := source_mate_corner_pair p P₁ P₂ hS 1 hspan wc1 hw0 (by omega)
  simp only [one_mul] at hpair
  by_cases hc : Operators.blk (castBoard P₂ hspan) p p (w + 1) 0 (Fin.last w) = 0
  · right
    refine ⟨by simpa using hc, ?_⟩
    intro hd
    have hd' : Operators.blk (antiT (hspan ▸ Prof.properPaddedInverse P₂)) p p (w + 1) 0
        (Fin.last w) = 0 := by rw [one_mul] at hd; exact hd
    have hc' : Operators.blk (hspan ▸ Prof.properPaddedInverse P₂) p p (w + 1) 0
        (Fin.last w) = 0 := hc
    rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hdiff (by rw [e1, e2, hc', hd'])
    · exact hdiff (by rw [e1, e2, hc', hd'])
  · left; simpa using hc

/-- **The spanning input `hSpan` of `prop_admission_cell_final`, except for the turned-read case.**  In the
cell setting with the earliest start `k ≥ 2`, a first head whose source corners `(0, w)` differ has the
initial inclusion if the plain mate corner is nonzero (`incl_of_corner_cell`); by `mate_corner_dichotomy`
the remaining case is a zero plain mate corner (with a nonzero turned mate corner), the input `hTurn`. -/
theorem hSpan_of_cell {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTurn : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH) :
    ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH := by
  intro D hLF hLH eF heF hwF' d hd0 hdw hab hdiff
  by_cases hc : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0
  · exact hTurn D hLF hLH heF hwF' d hd0 hdw hab hdiff hc
  · have hdl : d = Fin.last w := Fin.ext (by have := d.2; simp only [Fin.val_last]; omega)
    subst hdl
    exact incl_of_corner_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
      hearlyP hearlyT hattain (by simpa using hd0) hc D hLH (by have := D.hws; omega)

end SkewRestorationClock.Cell
