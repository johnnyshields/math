/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ThinBoardData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2ThinCutsGiven
import SkewRestorationClock.Compensation.Comp2ZeroRow
import SkewRestorationClock.Grid.ThinInclChart

/-!
# The board data of `lem:enter` at a thin head, for a given profile of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`) at a thin head: `exists_enterBoardData_thin` builds `EnterBoardData` for the proper
boards of a given profile `PF` of the source and of a Schur-equal profile `PH` of the mate, at the
window `j p` or at its mirror `(M' + 1 - j) p`, from the cuts (`thin_cuts_of_profile`), the source
inclusions (`chart_source_incl`) and `board_of_profile`.  The mate board is `properPaddedInverse PH`
itself; the source board is its transport along the equality of spans.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

theorem exists_enterBoardData_thin {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (u : ℤ × ℤ) (hFeq : F = translate u PF.cells) (hSch : PF.schur = PH.schur) {M' : ℕ}
    (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j)
    {s : ℕ} (hs : s = j * p ∨ s = (M' + 1 - j) * p) :
    ∃ (hm : Prof.span PF = Prof.span PH) (D : EnterBoardData (Prof.span PH) χ.ω.width s),
      D.LH = Prof.properPaddedInverse PH ∧ D.LF = hm ▸ Prof.properPaddedInverse PF := by
  classical
  have hH : IsConnectedSkew PH.cells := PH.isConnectedSkew_cells
  have hS' : cellSchur PH.cells = cellSchur F := by
    rw [hFeq, cellSchur_translate, cellSchur_cells, cellSchur_cells]; exact hSch.symm
  obtain ⟨hm, -, hcuts⟩ := thin_cuts_of_profile hχ hF hH hS' PH 0 (translate_zero).symm hM' hj1 hjM
    hth PF u hFeq
  obtain ⟨hspan, -⟩ := thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hSch)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFpad, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PH) hm
  obtain ⟨CH, IH, hHpad, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PH) rfl
  have hχ' : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
        jtSeries) := by
    rw [hχF, hχH, hSch]
  have hspH : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [← hm]; exact hspan
  have hmul : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hmul' : (M' + 1 - j) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hws : s + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by rcases hs with rfl | rfl <;> omega
  have hs1 : 1 ≤ s := by
    rcases hs with rfl | rfl
    · exact Nat.mul_pos (by omega) (by omega)
    · exact Nat.mul_pos (by omega) (by omega)
  have c1 := hcuts s (by rcases hs with h | h; exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))])
  have c2 := hcuts (s + (χ.ω.width + 1))
    (by rcases hs with h | h; exacts [Or.inr (Or.inl (by rw [h])),
      Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))])
  have c0 := hcuts (χ.ω.width + 1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hsrc := chart_source_incl hχ hF PF u hFeq
  have hI : InclAt CF IF s χ.ω.width hws := by
    refine inclAt_transport hm (Prof.properPaddedInverse PF) s χ.ω.width (by omega) hws
      (fun C I hC => hsrc C I hC s ?_ (by omega)) CF IF hFpad
    rcases hs with h | h
    · exact ⟨j, hj1, by omega, h⟩
    · exact ⟨M' + 1 - j, by omega, by omega, h⟩
  obtain ⟨i1, i2, i3, i4⟩ := hI
  exact ⟨hm, ⟨hm ▸ Prof.properPaddedInverse PF, Prof.properPaddedInverse PH, CF, IF, CH, IH,
    hFpad, hHpad, h0F, h0H, hlF, hlH, hχ', hws, c1.1, c2.1, c0.1, c1.2.1, c2.2.1, c0.2.1,
    c1.2.2.1, c2.2.2.1, c0.2.2.1, c1.2.2.2, c2.2.2.2, c0.2.2.2, i1, i2, i3, i4, hs1⟩, rfl, rfl⟩

end SkewRestorationClock.Compensation
