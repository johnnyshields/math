/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2UnitRow.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2ZeroRowChart

/-!
# A single unit signature: `ThinBranchBAt` from the source and `UniqueEndDiag D 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end` for `d = 0`: "For a single unit signature, `lem:unique-end` leaves a strictly
lower triangular error, so `lem:include` applies directly").

`SrcUnit L s w`: the bare first rows of the window blocks of a source board `L` and of its turn at
`s` vanish above `0` (the unit entries may differ).  Then the first rows of the two mate heads agree
above `0` (`mate_row0_vanish`), and `incl_mate_unit` gives `Incl` from `UniqueEndDiag D 0`
(`incl_of_srcUnit`, `incl_turn_of_srcUnit`).

* `thinBranchBAt_of_unit`: `ThinBranchBAt F χ p` from `SrcUnit` at the thin windows of every profile
  of the source and the mate hypothesis `UniqueEndDiag D 0` and `UniqueEndDiag D.turn 0` for the
  board data at those windows.  The mate-dependent content is exactly that diagonal.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

/-- The bare first rows of the source window blocks vanish above `0` in both readings. -/
def SrcUnit {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (s w : ℕ) : Prop :=
  (∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk L s s (w + 1) 0 y = 0) ∧
    (∀ y : Fin (w + 1), 0 < (y : ℕ) → Operators.blk (antiT L) s s (w + 1) 0 y = 0)

theorem srcUnit_cast {a b : ℕ} (h : a = b) (X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField)
    (s w : ℕ) : SrcUnit (h ▸ X) s w ↔ SrcUnit X s w := by
  subst h; exact Iff.rfl

section Incl

variable {m w s : ℕ}

/-- **`Incl` at the window from `SrcUnit` and the `0`-diagonal.** -/
theorem incl_of_srcUnit (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (h : SrcUnit D.LF s w) (hUE : UniqueEndDiag D 0) : Incl w s hw0 D.hws D.CH D.IH := by
  classical
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq D.hH)
  have hweak := padded_col_le_row D.hH e he
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq D.hF)
  have hwF := padded_col_le_row D.hF eF heF
  have hvar : ∀ k, 1 ≤ k → k ≤ m →
      ∃ Dk : DerL, IsVariation Dk m jtSeries ((X : LambdaField⟦X⟧) ^ k) := fun k hk1 hkm => by
    obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
    exact ⟨Dk, hD⟩
  obtain ⟨hvP, hvM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF D.hF D.h0F
    D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0 D.cF0
    D.cG0 hvar h.1 h.2
  have hrz := firstRowSigAt_agree_of_bare D.LH (d := 0) D.hws D.cH1 D.cH2 D.cK1 D.cK2 hvP hvM
  exact incl_mate_unit D hw0 hrz hUE

/-- **`Incl` of the turned heads from `SrcUnit` and the `0`-diagonal of the turned data.** -/
theorem incl_turn_of_srcUnit (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (h : SrcUnit D.LF s w) (hUE : UniqueEndDiag D.turn 0) :
    Incl w s hw0 D.hws D.turn.CH D.turn.IH := by
  refine incl_of_srcUnit D.turn hw0 ?_ hUE
  have hAA : antiT D.turn.LF = D.LF := Operators.antiT_antiT _
  refine ⟨h.2, fun y hy => ?_⟩
  rw [hAA]; exact h.1 y hy

end Incl

/-- **`ThinBranchBAt` from `SrcUnit` and the `0`-diagonal at every thin head with zero corners.** -/
theorem thinBranchBAt_of_unit {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F)
    (hsrc : ∀ {n : ℕ} (PF : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
        0 < χ.ω.width →
        Operators.blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 →
        Operators.blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 →
        SrcUnit (Prof.properPaddedInverse PF) (j * p) χ.ω.width ∧
          SrcUnit (Prof.properPaddedInverse PF) ((M' + 1 - j) * p) χ.ω.width)
    (hUE : ∀ {n : ℕ} (PF PH : Profile (n + 1)) (u : ℤ × ℤ), F = translate u PF.cells →
      PF.schur = PH.schur → ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
        ThinAt χ.D j → ∀ {s : ℕ}, (s = j * p ∨ s = (M' + 1 - j) * p) →
        ∀ (hm : Prof.span PF = Prof.span PH) (D : EnterBoardData (Prof.span PH) χ.ω.width s),
          D.LH = Prof.properPaddedInverse PH → D.LF = hm ▸ Prof.properPaddedInverse PF →
          UniqueEndDiag D 0 ∧ UniqueEndDiag D.turn 0) :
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
  have e1 : SrcUnit D1.LF (j * p) χ.ω.width := by
    rw [hLF1]; exact (srcUnit_cast hm _ _ _).mpr hs1
  have e2 : SrcUnit D2.LF ((M' + 1 - j) * p) χ.ω.width := by
    rw [hLF2]; exact (srcUnit_cast hm2 _ _ _).mpr hs2
  have u1 := hUE PF PH u hFeq hSch hM' j hj1 hjM hth (Or.inl rfl) hm D1 hLH1 hLF1
  have u2 := hUE PF PH u hFeq hSch hM' j hj1 hjM hth (Or.inr rfl) hm2 D2 hLH2 hLF2
  have i1 := incl_of_srcUnit D1 hw0' e1 u1.1
  have i2 := incl_turn_of_srcUnit D2 hw0' e2 u2.2
  refine ⟨?_, ?_⟩
  · have := headDev_zero_of_incl (L := D1.LH) (j := j) (p := p) D1.hH D1.h0H hw0' D1.hws D1.cH0
      D1.cH1 D1.cH2 i1
    rwa [hLH1] at this
  · have := headDev_zero_of_incl (L := D2.turn.LH) (j := M' + 1 - j) (p := p) D2.turn.hH
      D2.turn.h0H hw0' D2.turn.hws D2.turn.cH0 D2.turn.cH1 D2.turn.cH2 i2
    have e : D2.turn.LH = antiT D2.LH := rfl
    rwa [e, hLH2] at this

end SkewRestorationClock.Compensation
