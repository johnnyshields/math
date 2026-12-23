/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ZeroRowChart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2ThinBoardData
import SkewRestorationClock.Compensation.Comp2ThinBranch
import SkewRestorationClock.Compensation.Comp2InclDiff
import SkewRestorationClock.Cell.FreeStopTurn
import SkewRestorationClock.Probes.ParentCutsRows

/-!
# `ThinBranchBAt` from the source's zero first rows

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:unique-end`) at the thin heads with both source corners zero.

`SrcZeroRow L s w`: the bare first rows of the window blocks of a source board `L` and of its turn
at `s` vanish above `0` and agree at `0` (absent or two unit signatures).

* `thinBranchBAt_of_zeroRow`: if every profile `PF` of the source has `SrcZeroRow` at the windows
  `j p` and `(M' + 1 - j) p` of every thin head with both source corners zero, then
  `ThinBranchBAt F χ p`, hence `NonribbonThinInclAt` at every Schur mate of the chart
  (`thinInclAt_of_branchBAt`).

The mate enters only through the board data (`exists_enterBoardData_thin`) and
`firstRowZero_of_source`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- **The source's first rows are absent or two unit signatures at the window `s`.** -/
def SrcZeroRow {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (s w : ℕ) : Prop :=
  (∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk L s s (w + 1) 0 y = 0) ∧
    (∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk (antiT L) s s (w + 1) 0 y = 0) ∧
    Operators.blk L s s (w + 1) 0 0 = Operators.blk (antiT L) s s (w + 1) 0 0

theorem srcZeroRow_cast {a b : ℕ} (h : a = b) (X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField)
    (s w : ℕ) : SrcZeroRow (h ▸ X) s w ↔ SrcZeroRow X s w := by
  subst h; exact Iff.rfl

section Incl

variable {m w s : ℕ}

/-- `Incl` at the window from `SrcZeroRow` of the source board. -/
theorem incl_of_srcZeroRow (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (h : SrcZeroRow D.LF s w) : Incl w s hw0 D.hws D.CH D.IH := by
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq D.hH)
  have hweak := padded_col_le_row D.hH e he
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq D.hF)
  have hwF := padded_col_le_row D.hF eF heF
  exact incl_of_source_zero_row D hw0 he hweak heF hwF h.1 h.2.1 h.2.2

/-- `Incl` of the turned heads at the window from `SrcZeroRow`. -/
theorem incl_turn_of_srcZeroRow (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (h : SrcZeroRow D.LF s w) : Incl w s hw0 D.hws D.turn.CH D.turn.IH := by
  refine incl_of_srcZeroRow D.turn hw0 ?_
  obtain ⟨h1, h2, h3⟩ := h
  have hAA : antiT D.turn.LF = D.LF := Operators.antiT_antiT _
  refine ⟨h2, ?_, ?_⟩
  · intro y hy
    rw [hAA]; exact h1 y hy
  · rw [hAA]; exact h3.symm

end Incl

/-- **`ThinBranchBAt` from `SrcZeroRow` at every profile of the source.** -/
theorem thinBranchBAt_of_zeroRow {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hsrc : ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
        0 < χ.ω.width →
        Operators.blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 →
        Operators.blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 →
        SrcZeroRow (Prof.properPaddedInverse PF) (j * p) χ.ω.width ∧
          SrcZeroRow (Prof.properPaddedInverse PF) ((M' + 1 - j) * p) χ.ω.width) :
    ThinBranchBAt F χ p := by
  intro n r' PF u hFeq PH hSch M' hM' j hj1 hjM hth hw0 hc1 hc2
  have hidx : n + 1 = r' + 1 := Probes.profile_index_eq PF PH hSch
  obtain rfl : n = r' := by omega
  obtain ⟨hs1, hs2⟩ := hsrc PF u hFeq hM' j hj1 hjM hth hw0 hc1 hc2
  obtain ⟨hm, D1, hLH1, hLF1⟩ := exists_enterBoardData_thin hχ hF PF PH u hFeq hSch hM' hj1 hjM hth
    (s := j * p) (Or.inl rfl)
  obtain ⟨hm2, D2, hLH2, hLF2⟩ := exists_enterBoardData_thin hχ hF PF PH u hFeq hSch hM' hj1 hjM
    hth (s := (M' + 1 - j) * p) (Or.inr rfl)
  have hw0' : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have := D1.hws; omega
  have e1 : SrcZeroRow D1.LF (j * p) χ.ω.width := by
    rw [hLF1]; exact (srcZeroRow_cast hm _ _ _).mpr hs1
  have e2 : SrcZeroRow D2.LF ((M' + 1 - j) * p) χ.ω.width := by
    rw [hLF2]; exact (srcZeroRow_cast hm2 _ _ _).mpr hs2
  have i1 := incl_of_srcZeroRow D1 hw0' e1
  have i2 := incl_turn_of_srcZeroRow D2 hw0' e2
  refine ⟨?_, ?_⟩
  · have := headDev_zero_of_incl (L := D1.LH) (j := j) (p := p) D1.hH D1.h0H hw0' D1.hws D1.cH0
      D1.cH1 D1.cH2 i1
    rwa [hLH1] at this
  · have := headDev_zero_of_incl (L := D2.turn.LH) (j := M' + 1 - j) (p := p) D2.turn.hH
      D2.turn.h0H hw0' D2.turn.hws D2.turn.cH0 D2.turn.cH1 D2.turn.cH2 i2
    have e : D2.turn.LH = antiT D2.LH := rfl
    rwa [e, hLH2] at this

end SkewRestorationClock.Compensation
